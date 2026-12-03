/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G021.Coordinates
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
def q11EdgeS004G021082E2U : Rat := ((85764032187168142289 : Rat) / 1446370555210134805000)
def q11EdgeS004G021082E2LogArgument : Rat := ((1294589004938836526749965611983915350159521 : Rat) / 2091987782978873614109490186272388025000000)
def q11EdgeS004G021082E2AtanArgument : Rat := ((85764032187168142289 : Rat) / 1134563147525000000000)
theorem q11EdgeS004G021082E2U_exact : q11EdgeS004G021082X - 2 = q11EdgeS004G021082E2U := by
  have hBridge1 : q11EdgeS004G021082X = N3.frac (2978505142607437752289) (1446370555210134805000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2978505142607437752289 : Int) * 1 - (2 : Int) * 1446370555210134805000) * (1446370555210134805000 : Int) = (85764032187168142289 : Int) * 1446370555210134805000 * 1 := rfl
  have hBridge7 : (q11EdgeS004G021082X - (2 : Rat)) = N3.frac (85764032187168142289) (1446370555210134805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G021082E2U = N3.frac (85764032187168142289) (1446370555210134805000) := rfl
  have hInt9 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (85764032187168142289 : Int) * 1446370555210134805000 = (85764032187168142289 : Int) * 1446370555210134805000 := rfl
  have hBridge12 : (q11EdgeS004G021082X - (2 : Rat)) = q11EdgeS004G021082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G021082E2LogArgument_exact : q11EdgeS004G021082E2U ^ 2 + q11EdgeS004G021082Y ^ 2 = q11EdgeS004G021082E2LogArgument := by
  have hBridge1 : q11EdgeS004G021082E2U = N3.frac (85764032187168142289) (1446370555210134805000) := rfl
  have hInt2 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85764032187168142289 : Int) * (85764032187168142289 : Int) * (2091987782978873614109490186272388025000000 : Int) = (7355469217001613124340611983915350159521 : Int) * 1446370555210134805000 * 1446370555210134805000 := rfl
  have hBridge6 : (q11EdgeS004G021082E2U * q11EdgeS004G021082E2U) = N3.frac (7355469217001613124340611983915350159521) (2091987782978873614109490186272388025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082E2U ^ 2) = (q11EdgeS004G021082E2U * q11EdgeS004G021082E2U) := pow_two q11EdgeS004G021082E2U
  have hBridge8 : (q11EdgeS004G021082E2U ^ 2) = N3.frac (7355469217001613124340611983915350159521) (2091987782978873614109490186272388025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082Y = N3.frac (226912629505000000) (289274111042026961) := rfl
  have hInt10 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (83679511319154944564379607450895521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (226912629505000000 : Int) * (226912629505000000 : Int) * (83679511319154944564379607450895521 : Int) = (51489341428873396545025000000000000 : Int) * 289274111042026961 * 289274111042026961 := rfl
  have hBridge14 : (q11EdgeS004G021082Y * q11EdgeS004G021082Y) = N3.frac (51489341428873396545025000000000000) (83679511319154944564379607450895521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G021082Y ^ 2) = (q11EdgeS004G021082Y * q11EdgeS004G021082Y) := pow_two q11EdgeS004G021082Y
  have hBridge16 : (q11EdgeS004G021082Y ^ 2) = N3.frac (51489341428873396545025000000000000) (83679511319154944564379607450895521) := hBridge15.trans hBridge14
  have hInt17 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83679511319154944564379607450895521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((7355469217001613124340611983915350159521 : Int) * 83679511319154944564379607450895521 + (51489341428873396545025000000000000 : Int) * 2091987782978873614109490186272388025000000) * (2091987782978873614109490186272388025000000 : Int) = (1294589004938836526749965611983915350159521 : Int) * 2091987782978873614109490186272388025000000 * 83679511319154944564379607450895521 := rfl
  have hBridge21 : ((q11EdgeS004G021082E2U ^ 2) + (q11EdgeS004G021082Y ^ 2)) = N3.frac (1294589004938836526749965611983915350159521) (2091987782978873614109490186272388025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G021082E2LogArgument = N3.frac (1294589004938836526749965611983915350159521) (2091987782978873614109490186272388025000000) := rfl
  have hInt23 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1294589004938836526749965611983915350159521 : Int) * 2091987782978873614109490186272388025000000 = (1294589004938836526749965611983915350159521 : Int) * 2091987782978873614109490186272388025000000 := rfl
  have hBridge26 : ((q11EdgeS004G021082E2U ^ 2) + (q11EdgeS004G021082Y ^ 2)) = q11EdgeS004G021082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G021082E2AtanArgument_exact : q11EdgeS004G021082E2U / q11EdgeS004G021082Y = q11EdgeS004G021082E2AtanArgument := by
  have hBridge1 : q11EdgeS004G021082E2U = N3.frac (85764032187168142289) (1446370555210134805000) := rfl
  have hBridge2 : q11EdgeS004G021082Y = N3.frac (226912629505000000) (289274111042026961) := rfl
  have hInt3 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (226912629505000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (85764032187168142289 : Int) * 289274111042026961 * (1134563147525000000000 : Int) = (85764032187168142289 : Int) * 1446370555210134805000 * (226912629505000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G021082E2U / q11EdgeS004G021082Y) = N3.frac (85764032187168142289) (1134563147525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G021082E2AtanArgument = N3.frac (85764032187168142289) (1134563147525000000000) := rfl
  have hInt10 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (85764032187168142289 : Int) * 1134563147525000000000 = (85764032187168142289 : Int) * 1134563147525000000000 := rfl
  have hBridge13 : (q11EdgeS004G021082E2U / q11EdgeS004G021082Y) = q11EdgeS004G021082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G021082E2LogK : Int := -1
def q11EdgeS004G021082E2LogDown : Rat := ((340206495397 : Rat) / 274877906944)
def q11EdgeS004G021082E2LogUp : Rat := ((1360825981589 : Rat) / 1099511627776)
def q11EdgeS004G021082E2LogY : Rat := ((65328588453 : Rat) / 615084402341)
theorem q11EdgeS004G021082E2LogK_exact : logRed q11EdgeS004G021082E2LogArgument = q11EdgeS004G021082E2LogK := by
  have hBridge1 : q11EdgeS004G021082E2LogArgument = N3.frac (1294589004938836526749965611983915350159521) (2091987782978873614109490186272388025000000) := rfl
  have hInt2 : (2091987782978873614109490186272388025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-903451703533071286805133036056780499977119 : Int) * 1294589004938836526749965611983915350159521 + (559084833765966089115088839244558821115740 : Int) * 2091987782978873614109490186272388025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G021082E2LogArgument.num = (1294589004938836526749965611983915350159521 : Int) ∧ q11EdgeS004G021082E2LogArgument.den = (2091987782978873614109490186272388025000000 : Nat) := N3.canonical hInt2 (-903451703533071286805133036056780499977119) (559084833765966089115088839244558821115740) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 1294589004938836526749965611983915350159521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1294589004938836526749965611983915350159521 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1294589004938836526749965611983915350159521 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 2091987782978873614109490186272388025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2091987782978873614109490186272388025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2091987782978873614109490186272388025000000 = 140 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt12 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1045993891489436807054745093136194012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1294589004938836526749965611983915350159521 : Int) * 2 * (1045993891489436807054745093136194012500000 : Int) = (1294589004938836526749965611983915350159521 : Int) * 2091987782978873614109490186272388025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G021082E2LogArgument / pow2z (-1 : Int)) = N3.frac (1294589004938836526749965611983915350159521) (1045993891489436807054745093136194012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (1045993891489436807054745093136194012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1045993891489436807054745093136194012499999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (1294589004938836526749965611983915350159521 : Int) * 3 ≤ (4 : Int) * 1045993891489436807054745093136194012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 300208551141237647969083536593029999521437 rfl
  have hBridge43 : (q11EdgeS004G021082E2LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (1045993891489436807054745093136194012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1045993891489436807054745093136194012499999 rfl
  have hInt46 : (2 : Int) * 1045993891489436807054745093136194012500000 ≤ (1294589004938836526749965611983915350159521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1791779231837635966140406649679358025478563 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G021082E2LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (139 : Int) - 140 = -1 := rfl
  have he : (Nat.log2 q11EdgeS004G021082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G021082E2LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1294589004938836526749965611983915350159521 : Int) - (Nat.log2 2091987782978873614109490186272388025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS004G021082E2LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS004G021082E2LogDown_exact : rdn (q11EdgeS004G021082E2LogArgument / pow2z q11EdgeS004G021082E2LogK) = q11EdgeS004G021082E2LogDown := by
  have hInt1 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt2 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS004G021082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G021082E2LogK]
  have hBridge9 : pow2z q11EdgeS004G021082E2LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G021082E2LogArgument = N3.frac (1294589004938836526749965611983915350159521) (2091987782978873614109490186272388025000000) := rfl
  have hInt11 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1045993891489436807054745093136194012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1294589004938836526749965611983915350159521 : Int) * 2 * (1045993891489436807054745093136194012500000 : Int) = (1294589004938836526749965611983915350159521 : Int) * 2091987782978873614109490186272388025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS004G021082E2LogArgument / pow2z q11EdgeS004G021082E2LogK) = N3.frac (1294589004938836526749965611983915350159521) (1045993891489436807054745093136194012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (1045993891489436807054745093136194012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1360825981588 : Int) * 1045993891489436807054745093136194012500000 ≤ (1294589004938836526749965611983915350159521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47450552850802364271080952967114124455296 rfl
  have hInt19 : (1294589004938836526749965611983915350159521 : Int) * 1099511627776 < ((1360825981588 : Int)+1) * 1045993891489436807054745093136194012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 998543338638634442783664140169079888044703 rfl
  have hBridge20 : (rdn (q11EdgeS004G021082E2LogArgument / pow2z q11EdgeS004G021082E2LogK)) = N3.frac (1360825981588) 1099511627776 := root129_rdn_cert (1360825981588 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS004G021082E2LogDown = N3.frac (340206495397) (274877906944) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1360825981588 : Int) * 274877906944 = (340206495397 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS004G021082E2LogArgument / pow2z q11EdgeS004G021082E2LogK)) = q11EdgeS004G021082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS004G021082E2LogUp_exact : rup (q11EdgeS004G021082E2LogArgument / pow2z q11EdgeS004G021082E2LogK) = q11EdgeS004G021082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-(-1 : Int)).toNat = 1 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 1 = 2 := rfl
  have hBridge12 : (2 : Rat) ^ 1 = 2 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-1 : Int) = ((1 : Rat) / (2 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS004G021082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G021082E2LogK]
  have hBridge16 : pow2z q11EdgeS004G021082E2LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS004G021082E2LogArgument = N3.frac (1294589004938836526749965611983915350159521) (2091987782978873614109490186272388025000000) := rfl
  have hInt18 : (2091987782978873614109490186272388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1045993891489436807054745093136194012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1294589004938836526749965611983915350159521 : Int) * 2 * (1045993891489436807054745093136194012500000 : Int) = (1294589004938836526749965611983915350159521 : Int) * 2091987782978873614109490186272388025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G021082E2LogArgument / pow2z q11EdgeS004G021082E2LogK) = N3.frac (1294589004938836526749965611983915350159521) (1045993891489436807054745093136194012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (1045993891489436807054745093136194012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1360825981589 : Int)-1) * 1045993891489436807054745093136194012500000 < (1294589004938836526749965611983915350159521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47450552850802364271080952967114124455295 rfl
  have hInt26 : (1294589004938836526749965611983915350159521 : Int) * 1099511627776 ≤ (1360825981589 : Int) * 1045993891489436807054745093136194012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 998543338638634442783664140169079888044704 rfl
  have hBridge27 : (rup (q11EdgeS004G021082E2LogArgument / pow2z q11EdgeS004G021082E2LogK)) = N3.frac (1360825981589) 1099511627776 := root129_rup_cert (1360825981589 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS004G021082E2LogUp = N3.frac (1360825981589) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1360825981589 : Int) * 1099511627776 = (1360825981589 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS004G021082E2LogArgument / pow2z q11EdgeS004G021082E2LogK)) = q11EdgeS004G021082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS004G021082E2LogY_exact : logCoordinate q11EdgeS004G021082E2LogDown = q11EdgeS004G021082E2LogY := by
  have hBridge1 : q11EdgeS004G021082E2LogDown = N3.frac (340206495397) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((340206495397 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (65328588453 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G021082E2LogDown - (1 : Rat)) = N3.frac (65328588453) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((340206495397 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (615084402341 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G021082E2LogDown + (1 : Rat)) = N3.frac (615084402341) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (615084402341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (615084402341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (65328588453 : Int) * 274877906944 * (615084402341 : Int) = (65328588453 : Int) * 274877906944 * (615084402341 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G021082E2LogDown - (1 : Rat)) / (q11EdgeS004G021082E2LogDown + (1 : Rat))) = N3.frac (65328588453) (615084402341) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G021082E2LogDown = ((q11EdgeS004G021082E2LogDown - (1 : Rat)) / (q11EdgeS004G021082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G021082E2LogDown = N3.frac (65328588453) (615084402341) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G021082E2LogY = N3.frac (65328588453) (615084402341) := rfl
  have hInt23 : (615084402341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (615084402341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (65328588453 : Int) * 615084402341 = (65328588453 : Int) * 615084402341 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G021082E2LogDown = q11EdgeS004G021082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G021082E2LogH0 : Rat := ((2995359555058607450418760270625586095167403177981303764390689818181621671550245441934301757348665833253854851515676885932 : Rat) / 2984062192620483962392116233238832352218532773631919249884881793143342842307125035410727996309624964999874244518482579385)
def q11EdgeS004G021082E2LogH1 : Rat := ((7941303012453919796917652145305662625509605634190316811927266179500320449682438353759755149963649 : Rat) / 23662449322420598057120048375663867810217785265481869826233012937218304951848929256744386797246755)
def q11EdgeS004G021082E2LogH2 : Rat := ((4203539404210841188233152108289665838904482786360943479939028223529480032 : Rat) / 20848221570089966958313858578569584074730703417228909897012199324059795785)
def q11EdgeS004G021082E2LogH3 : Rat := ((1588401324233159279904970485812168777632579301575 : Rat) / 11021217711990467859831477400969172010842406799997)
def q11EdgeS004G021082E2LogH4 : Rat := ((4200027462258389833481972 : Rat) / 37454553378315331461747819)
def q11EdgeS004G021082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G021082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G021082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G021082E2LogP1 : Rat := ((4267824469261444933209 : Rat) / 378328822003185166280281)
def q11EdgeS004G021082E2LogP2 : Rat := ((18214325700426734127559235235142658471037681 : Rat) / 143132697558317764413395810402197039101849438961)
def q11EdgeS004G021082E2LogP3 : Rat := ((77735544915378822817549711030246531670647734546363533569967248329 : Rat) / 54151224857376537554061970333946971622677151733062103628603115127428041)
def q11EdgeS004G021082E2LogP4 : Rat := ((331761660721225838773520615247232676359713905627823303683450321895138878868692921857761 : Rat) / 20486969110320864118718656602306379056465614948469151364703907304950913378224181174670464759521)
def q11EdgeS004G021082E2LogP5 : Rat := ((1415900533588861227621248039214822200435442186370928817983861906973573552475578824439261895790142380843285049 : Rat) / 7750810889923334967252249956464499616152033178264725324376316345826864525473052040027864925479545363636036998749305401)
def q11EdgeS004G021082E2LogP6 : Rat := ((6042814943290878353522068330801096674064544020824362912780901508615903037935116140635163685511635305179001279504236881731953292241 : Rat) / 2932355153554154609963370879061670652539510959670016459949848401155780164547299063546281299770034075764263505251283781166998038133335633097681)
theorem q11EdgeS004G021082E2LogH6_exact : hsum (q11EdgeS004G021082E2LogY ^ 2) 6 0 = q11EdgeS004G021082E2LogH6 := by
  have hBridge1 : q11EdgeS004G021082E2LogY = N3.frac (65328588453) (615084402341) := rfl
  have hInt2 : (615084402341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (615084402341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (378328822003185166280281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (65328588453 : Int) * (65328588453 : Int) * (378328822003185166280281 : Int) = (4267824469261444933209 : Int) * 615084402341 * 615084402341 := rfl
  have hBridge6 : (q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogY) = N3.frac (4267824469261444933209) (378328822003185166280281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082E2LogY ^ 2) = (q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogY) := pow_two q11EdgeS004G021082E2LogY
  have hBridge8 : (q11EdgeS004G021082E2LogY ^ 2) = N3.frac (4267824469261444933209) (378328822003185166280281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G021082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G021082E2LogH5_exact : hsum (q11EdgeS004G021082E2LogY ^ 2) 5 1 = q11EdgeS004G021082E2LogH5 := by
  have hBridge1 : q11EdgeS004G021082E2LogY = N3.frac (65328588453) (615084402341) := rfl
  have hInt2 : (615084402341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (615084402341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (378328822003185166280281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (65328588453 : Int) * (65328588453 : Int) * (378328822003185166280281 : Int) = (4267824469261444933209 : Int) * 615084402341 * 615084402341 := rfl
  have hBridge6 : (q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogY) = N3.frac (4267824469261444933209) (378328822003185166280281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082E2LogY ^ 2) = (q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogY) := pow_two q11EdgeS004G021082E2LogY
  have hBridge8 : (q11EdgeS004G021082E2LogY ^ 2) = N3.frac (4267824469261444933209) (378328822003185166280281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (378328822003185166280281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4267824469261444933209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 378328822003185166280281 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G021082E2LogY ^ 2) * q11EdgeS004G021082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G021082E2LogY ^ 2) * q11EdgeS004G021082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G021082E2LogY ^ 2) * q11EdgeS004G021082E2LogH6)) = q11EdgeS004G021082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082E2LogY ^ 2) 5 0 q11EdgeS004G021082E2LogH6 q11EdgeS004G021082E2LogH5 q11EdgeS004G021082E2LogH6_exact hBridge32
theorem q11EdgeS004G021082E2LogH4_exact : hsum (q11EdgeS004G021082E2LogY ^ 2) 4 2 = q11EdgeS004G021082E2LogH4 := by
  have hBridge1 : q11EdgeS004G021082E2LogY = N3.frac (65328588453) (615084402341) := rfl
  have hInt2 : (615084402341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (615084402341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (378328822003185166280281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (65328588453 : Int) * (65328588453 : Int) * (378328822003185166280281 : Int) = (4267824469261444933209 : Int) * 615084402341 * 615084402341 := rfl
  have hBridge6 : (q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogY) = N3.frac (4267824469261444933209) (378328822003185166280281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082E2LogY ^ 2) = (q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogY) := pow_two q11EdgeS004G021082E2LogY
  have hBridge8 : (q11EdgeS004G021082E2LogY ^ 2) = N3.frac (4267824469261444933209) (378328822003185166280281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082E2LogH4 = N3.frac (4200027462258389833481972) (37454553378315331461747819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (378328822003185166280281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4161617042035036829083091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4267824469261444933209 : Int) * (1 : Int) * (4161617042035036829083091 : Int) = (4267824469261444933209 : Int) * 378328822003185166280281 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G021082E2LogY ^ 2) * q11EdgeS004G021082E2LogH5) = N3.frac (4267824469261444933209) (4161617042035036829083091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4161617042035036829083091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37454553378315331461747819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4161617042035036829083091 + (4267824469261444933209 : Int) * 9) * (37454553378315331461747819 : Int) = (4200027462258389833481972 : Int) * 9 * 4161617042035036829083091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G021082E2LogY ^ 2) * q11EdgeS004G021082E2LogH5)) = N3.frac (4200027462258389833481972) (37454553378315331461747819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37454553378315331461747819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37454553378315331461747819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4200027462258389833481972 : Int) * 37454553378315331461747819 = (4200027462258389833481972 : Int) * 37454553378315331461747819 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G021082E2LogY ^ 2) * q11EdgeS004G021082E2LogH5)) = q11EdgeS004G021082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082E2LogY ^ 2) 4 1 q11EdgeS004G021082E2LogH5 q11EdgeS004G021082E2LogH4 q11EdgeS004G021082E2LogH5_exact hBridge32
theorem q11EdgeS004G021082E2LogH3_exact : hsum (q11EdgeS004G021082E2LogY ^ 2) 3 3 = q11EdgeS004G021082E2LogH3 := by
  have hBridge1 : q11EdgeS004G021082E2LogY = N3.frac (65328588453) (615084402341) := rfl
  have hInt2 : (615084402341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (615084402341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (378328822003185166280281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (65328588453 : Int) * (65328588453 : Int) * (378328822003185166280281 : Int) = (4267824469261444933209 : Int) * 615084402341 * 615084402341 := rfl
  have hBridge6 : (q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogY) = N3.frac (4267824469261444933209) (378328822003185166280281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082E2LogY ^ 2) = (q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogY) := pow_two q11EdgeS004G021082E2LogY
  have hBridge8 : (q11EdgeS004G021082E2LogY ^ 2) = N3.frac (4267824469261444933209) (378328822003185166280281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082E2LogH3 = N3.frac (1588401324233159279904970485812168777632579301575) (11021217711990467859831477400969172010842406799997) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082E2LogH4 = N3.frac (4200027462258389833481972) (37454553378315331461747819) := rfl
  have hInt19 : (378328822003185166280281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37454553378315331461747819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1574459673141495408547353914424167430120343828571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4267824469261444933209 : Int) * (4200027462258389833481972 : Int) * (1574459673141495408547353914424167430120343828571 : Int) = (1991664441666267336802367341143049644605067572 : Int) * 378328822003185166280281 * 37454553378315331461747819 := rfl
  have hBridge23 : ((q11EdgeS004G021082E2LogY ^ 2) * q11EdgeS004G021082E2LogH4) = N3.frac (1991664441666267336802367341143049644605067572) (1574459673141495408547353914424167430120343828571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1574459673141495408547353914424167430120343828571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11021217711990467859831477400969172010842406799997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1574459673141495408547353914424167430120343828571 + (1991664441666267336802367341143049644605067572 : Int) * 7) * (11021217711990467859831477400969172010842406799997 : Int) = (1588401324233159279904970485812168777632579301575 : Int) * 7 * 1574459673141495408547353914424167430120343828571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G021082E2LogY ^ 2) * q11EdgeS004G021082E2LogH4)) = N3.frac (1588401324233159279904970485812168777632579301575) (11021217711990467859831477400969172010842406799997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11021217711990467859831477400969172010842406799997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11021217711990467859831477400969172010842406799997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1588401324233159279904970485812168777632579301575 : Int) * 11021217711990467859831477400969172010842406799997 = (1588401324233159279904970485812168777632579301575 : Int) * 11021217711990467859831477400969172010842406799997 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G021082E2LogY ^ 2) * q11EdgeS004G021082E2LogH4)) = q11EdgeS004G021082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082E2LogY ^ 2) 3 2 q11EdgeS004G021082E2LogH4 q11EdgeS004G021082E2LogH3 q11EdgeS004G021082E2LogH4_exact hBridge32
theorem q11EdgeS004G021082E2LogH2_exact : hsum (q11EdgeS004G021082E2LogY ^ 2) 2 4 = q11EdgeS004G021082E2LogH2 := by
  have hBridge1 : q11EdgeS004G021082E2LogY = N3.frac (65328588453) (615084402341) := rfl
  have hInt2 : (615084402341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (615084402341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (378328822003185166280281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (65328588453 : Int) * (65328588453 : Int) * (378328822003185166280281 : Int) = (4267824469261444933209 : Int) * 615084402341 * 615084402341 := rfl
  have hBridge6 : (q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogY) = N3.frac (4267824469261444933209) (378328822003185166280281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082E2LogY ^ 2) = (q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogY) := pow_two q11EdgeS004G021082E2LogY
  have hBridge8 : (q11EdgeS004G021082E2LogY ^ 2) = N3.frac (4267824469261444933209) (378328822003185166280281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082E2LogH2 = N3.frac (4203539404210841188233152108289665838904482786360943479939028223529480032) (20848221570089966958313858578569584074730703417228909897012199324059795785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082E2LogH3 = N3.frac (1588401324233159279904970485812168777632579301575) (11021217711990467859831477400969172010842406799997) := rfl
  have hInt19 : (378328822003185166280281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11021217711990467859831477400969172010842406799997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4169644314017993391662771715713916814946140683445781979402439864811959157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4267824469261444933209 : Int) * (1588401324233159279904970485812168777632579301575 : Int) * (4169644314017993391662771715713916814946140683445781979402439864811959157 : Int) = (6779018038569559314076078515149804791668420583032300107317671743504175 : Int) * 378328822003185166280281 * 11021217711990467859831477400969172010842406799997 := rfl
  have hBridge23 : ((q11EdgeS004G021082E2LogY ^ 2) * q11EdgeS004G021082E2LogH3) = N3.frac (6779018038569559314076078515149804791668420583032300107317671743504175) (4169644314017993391662771715713916814946140683445781979402439864811959157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4169644314017993391662771715713916814946140683445781979402439864811959157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20848221570089966958313858578569584074730703417228909897012199324059795785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4169644314017993391662771715713916814946140683445781979402439864811959157 + (6779018038569559314076078515149804791668420583032300107317671743504175 : Int) * 5) * (20848221570089966958313858578569584074730703417228909897012199324059795785 : Int) = (4203539404210841188233152108289665838904482786360943479939028223529480032 : Int) * 5 * 4169644314017993391662771715713916814946140683445781979402439864811959157 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G021082E2LogY ^ 2) * q11EdgeS004G021082E2LogH3)) = N3.frac (4203539404210841188233152108289665838904482786360943479939028223529480032) (20848221570089966958313858578569584074730703417228909897012199324059795785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20848221570089966958313858578569584074730703417228909897012199324059795785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20848221570089966958313858578569584074730703417228909897012199324059795785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4203539404210841188233152108289665838904482786360943479939028223529480032 : Int) * 20848221570089966958313858578569584074730703417228909897012199324059795785 = (4203539404210841188233152108289665838904482786360943479939028223529480032 : Int) * 20848221570089966958313858578569584074730703417228909897012199324059795785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G021082E2LogY ^ 2) * q11EdgeS004G021082E2LogH3)) = q11EdgeS004G021082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082E2LogY ^ 2) 2 3 q11EdgeS004G021082E2LogH3 q11EdgeS004G021082E2LogH2 q11EdgeS004G021082E2LogH3_exact hBridge32
theorem q11EdgeS004G021082E2LogH1_exact : hsum (q11EdgeS004G021082E2LogY ^ 2) 1 5 = q11EdgeS004G021082E2LogH1 := by
  have hBridge1 : q11EdgeS004G021082E2LogY = N3.frac (65328588453) (615084402341) := rfl
  have hInt2 : (615084402341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (615084402341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (378328822003185166280281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (65328588453 : Int) * (65328588453 : Int) * (378328822003185166280281 : Int) = (4267824469261444933209 : Int) * 615084402341 * 615084402341 := rfl
  have hBridge6 : (q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogY) = N3.frac (4267824469261444933209) (378328822003185166280281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082E2LogY ^ 2) = (q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogY) := pow_two q11EdgeS004G021082E2LogY
  have hBridge8 : (q11EdgeS004G021082E2LogY ^ 2) = N3.frac (4267824469261444933209) (378328822003185166280281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082E2LogH1 = N3.frac (7941303012453919796917652145305662625509605634190316811927266179500320449682438353759755149963649) (23662449322420598057120048375663867810217785265481869826233012937218304951848929256744386797246755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082E2LogH2 = N3.frac (4203539404210841188233152108289665838904482786360943479939028223529480032) (20848221570089966958313858578569584074730703417228909897012199324059795785) := rfl
  have hInt19 : (378328822003185166280281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20848221570089966958313858578569584074730703417228909897012199324059795785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7887483107473532685706682791887955936739261755160623275411004312406101650616309752248128932415585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4267824469261444933209 : Int) * (4203539404210841188233152108289665838904482786360943479939028223529480032 : Int) * (7887483107473532685706682791887955936739261755160623275411004312406101650616309752248128932415585 : Int) = (17939968326795703736989784472568896256781293009897845505420622364739599688709533837208739182688 : Int) * 378328822003185166280281 * 20848221570089966958313858578569584074730703417228909897012199324059795785 := rfl
  have hBridge23 : ((q11EdgeS004G021082E2LogY ^ 2) * q11EdgeS004G021082E2LogH2) = N3.frac (17939968326795703736989784472568896256781293009897845505420622364739599688709533837208739182688) (7887483107473532685706682791887955936739261755160623275411004312406101650616309752248128932415585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7887483107473532685706682791887955936739261755160623275411004312406101650616309752248128932415585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23662449322420598057120048375663867810217785265481869826233012937218304951848929256744386797246755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7887483107473532685706682791887955936739261755160623275411004312406101650616309752248128932415585 + (17939968326795703736989784472568896256781293009897845505420622364739599688709533837208739182688 : Int) * 3) * (23662449322420598057120048375663867810217785265481869826233012937218304951848929256744386797246755 : Int) = (7941303012453919796917652145305662625509605634190316811927266179500320449682438353759755149963649 : Int) * 3 * 7887483107473532685706682791887955936739261755160623275411004312406101650616309752248128932415585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G021082E2LogY ^ 2) * q11EdgeS004G021082E2LogH2)) = N3.frac (7941303012453919796917652145305662625509605634190316811927266179500320449682438353759755149963649) (23662449322420598057120048375663867810217785265481869826233012937218304951848929256744386797246755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23662449322420598057120048375663867810217785265481869826233012937218304951848929256744386797246755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23662449322420598057120048375663867810217785265481869826233012937218304951848929256744386797246755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7941303012453919796917652145305662625509605634190316811927266179500320449682438353759755149963649 : Int) * 23662449322420598057120048375663867810217785265481869826233012937218304951848929256744386797246755 = (7941303012453919796917652145305662625509605634190316811927266179500320449682438353759755149963649 : Int) * 23662449322420598057120048375663867810217785265481869826233012937218304951848929256744386797246755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G021082E2LogY ^ 2) * q11EdgeS004G021082E2LogH2)) = q11EdgeS004G021082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082E2LogY ^ 2) 1 4 q11EdgeS004G021082E2LogH2 q11EdgeS004G021082E2LogH1 q11EdgeS004G021082E2LogH2_exact hBridge32
theorem q11EdgeS004G021082E2LogH0_exact : hsum (q11EdgeS004G021082E2LogY ^ 2) 0 6 = q11EdgeS004G021082E2LogH0 := by
  have hBridge1 : q11EdgeS004G021082E2LogY = N3.frac (65328588453) (615084402341) := rfl
  have hInt2 : (615084402341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (615084402341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (378328822003185166280281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (65328588453 : Int) * (65328588453 : Int) * (378328822003185166280281 : Int) = (4267824469261444933209 : Int) * 615084402341 * 615084402341 := rfl
  have hBridge6 : (q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogY) = N3.frac (4267824469261444933209) (378328822003185166280281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082E2LogY ^ 2) = (q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogY) := pow_two q11EdgeS004G021082E2LogY
  have hBridge8 : (q11EdgeS004G021082E2LogY ^ 2) = N3.frac (4267824469261444933209) (378328822003185166280281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G021082E2LogH0 = N3.frac (2995359555058607450418760270625586095167403177981303764390689818181621671550245441934301757348665833253854851515676885932) (2984062192620483962392116233238832352218532773631919249884881793143342842307125035410727996309624964999874244518482579385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G021082E2LogH1 = N3.frac (7941303012453919796917652145305662625509605634190316811927266179500320449682438353759755149963649) (23662449322420598057120048375663867810217785265481869826233012937218304951848929256744386797246755) := rfl
  have hInt19 : (378328822003185166280281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23662449322420598057120048375663867810217785265481869826233012937218304951848929256744386797246755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2984062192620483962392116233238832352218532773631919249884881793143342842307125035410727996309624964999874244518482579385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4267824469261444933209 : Int) * (7941303012453919796917652145305662625509605634190316811927266179500320449682438353759755149963649 : Int) * (2984062192620483962392116233238832352218532773631919249884881793143342842307125035410727996309624964999874244518482579385 : Int) = (11297362438123488026644037386753742948870404349384514505808025038278829243120406523573761039040868253980606997194306547 : Int) * 378328822003185166280281 * 23662449322420598057120048375663867810217785265481869826233012937218304951848929256744386797246755 := rfl
  have hBridge23 : ((q11EdgeS004G021082E2LogY ^ 2) * q11EdgeS004G021082E2LogH1) = N3.frac (11297362438123488026644037386753742948870404349384514505808025038278829243120406523573761039040868253980606997194306547) (2984062192620483962392116233238832352218532773631919249884881793143342842307125035410727996309624964999874244518482579385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2984062192620483962392116233238832352218532773631919249884881793143342842307125035410727996309624964999874244518482579385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2984062192620483962392116233238832352218532773631919249884881793143342842307125035410727996309624964999874244518482579385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2984062192620483962392116233238832352218532773631919249884881793143342842307125035410727996309624964999874244518482579385 + (11297362438123488026644037386753742948870404349384514505808025038278829243120406523573761039040868253980606997194306547 : Int) * 1) * (2984062192620483962392116233238832352218532773631919249884881793143342842307125035410727996309624964999874244518482579385 : Int) = (2995359555058607450418760270625586095167403177981303764390689818181621671550245441934301757348665833253854851515676885932 : Int) * 1 * 2984062192620483962392116233238832352218532773631919249884881793143342842307125035410727996309624964999874244518482579385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G021082E2LogY ^ 2) * q11EdgeS004G021082E2LogH1)) = N3.frac (2995359555058607450418760270625586095167403177981303764390689818181621671550245441934301757348665833253854851515676885932) (2984062192620483962392116233238832352218532773631919249884881793143342842307125035410727996309624964999874244518482579385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2984062192620483962392116233238832352218532773631919249884881793143342842307125035410727996309624964999874244518482579385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2984062192620483962392116233238832352218532773631919249884881793143342842307125035410727996309624964999874244518482579385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2995359555058607450418760270625586095167403177981303764390689818181621671550245441934301757348665833253854851515676885932 : Int) * 2984062192620483962392116233238832352218532773631919249884881793143342842307125035410727996309624964999874244518482579385 = (2995359555058607450418760270625586095167403177981303764390689818181621671550245441934301757348665833253854851515676885932 : Int) * 2984062192620483962392116233238832352218532773631919249884881793143342842307125035410727996309624964999874244518482579385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G021082E2LogY ^ 2) * q11EdgeS004G021082E2LogH1)) = q11EdgeS004G021082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G021082E2LogY ^ 2) 0 5 q11EdgeS004G021082E2LogH1 q11EdgeS004G021082E2LogH0 q11EdgeS004G021082E2LogH1_exact hBridge32
theorem q11EdgeS004G021082E2LogP0_exact : (q11EdgeS004G021082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G021082E2LogP0 := by
  have hBridge1 : q11EdgeS004G021082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G021082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G021082E2LogP1_exact : (q11EdgeS004G021082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G021082E2LogP1 := by
  have hBridge1 : q11EdgeS004G021082E2LogP1 = N3.frac (4267824469261444933209) (378328822003185166280281) := rfl
  have hBridge2 : q11EdgeS004G021082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G021082E2LogY = N3.frac (65328588453) (615084402341) := rfl
  have hInt4 : (615084402341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (615084402341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (378328822003185166280281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (65328588453 : Int) * (65328588453 : Int) * (378328822003185166280281 : Int) = (4267824469261444933209 : Int) * 615084402341 * 615084402341 := rfl
  have hBridge8 : (q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogY) = N3.frac (4267824469261444933209) (378328822003185166280281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082E2LogY ^ 2) = (q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogY) := pow_two q11EdgeS004G021082E2LogY
  have hBridge10 : (q11EdgeS004G021082E2LogY ^ 2) = N3.frac (4267824469261444933209) (378328822003185166280281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (378328822003185166280281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (378328822003185166280281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4267824469261444933209 : Int) * (378328822003185166280281 : Int) = (4267824469261444933209 : Int) * 1 * 378328822003185166280281 := rfl
  have hBridge15 : (q11EdgeS004G021082E2LogP0 * (q11EdgeS004G021082E2LogY ^ 2)) = N3.frac (4267824469261444933209) (378328822003185166280281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (378328822003185166280281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (378328822003185166280281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4267824469261444933209 : Int) * 378328822003185166280281 = (4267824469261444933209 : Int) * 378328822003185166280281 := rfl
  have hBridge19 : (q11EdgeS004G021082E2LogP0 * (q11EdgeS004G021082E2LogY ^ 2)) = q11EdgeS004G021082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082E2LogY ^ 2) 0 q11EdgeS004G021082E2LogP0 q11EdgeS004G021082E2LogP1 q11EdgeS004G021082E2LogP0_exact hBridge19
theorem q11EdgeS004G021082E2LogP2_exact : (q11EdgeS004G021082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G021082E2LogP2 := by
  have hBridge1 : q11EdgeS004G021082E2LogP2 = N3.frac (18214325700426734127559235235142658471037681) (143132697558317764413395810402197039101849438961) := rfl
  have hBridge2 : q11EdgeS004G021082E2LogP1 = N3.frac (4267824469261444933209) (378328822003185166280281) := rfl
  have hBridge3 : q11EdgeS004G021082E2LogY = N3.frac (65328588453) (615084402341) := rfl
  have hInt4 : (615084402341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (615084402341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (378328822003185166280281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (65328588453 : Int) * (65328588453 : Int) * (378328822003185166280281 : Int) = (4267824469261444933209 : Int) * 615084402341 * 615084402341 := rfl
  have hBridge8 : (q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogY) = N3.frac (4267824469261444933209) (378328822003185166280281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082E2LogY ^ 2) = (q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogY) := pow_two q11EdgeS004G021082E2LogY
  have hBridge10 : (q11EdgeS004G021082E2LogY ^ 2) = N3.frac (4267824469261444933209) (378328822003185166280281) := hBridge9.trans hBridge8
  have hInt11 : (378328822003185166280281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (378328822003185166280281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (143132697558317764413395810402197039101849438961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4267824469261444933209 : Int) * (4267824469261444933209 : Int) * (143132697558317764413395810402197039101849438961 : Int) = (18214325700426734127559235235142658471037681 : Int) * 378328822003185166280281 * 378328822003185166280281 := rfl
  have hBridge15 : (q11EdgeS004G021082E2LogP1 * (q11EdgeS004G021082E2LogY ^ 2)) = N3.frac (18214325700426734127559235235142658471037681) (143132697558317764413395810402197039101849438961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (143132697558317764413395810402197039101849438961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (143132697558317764413395810402197039101849438961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18214325700426734127559235235142658471037681 : Int) * 143132697558317764413395810402197039101849438961 = (18214325700426734127559235235142658471037681 : Int) * 143132697558317764413395810402197039101849438961 := rfl
  have hBridge19 : (q11EdgeS004G021082E2LogP1 * (q11EdgeS004G021082E2LogY ^ 2)) = q11EdgeS004G021082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082E2LogY ^ 2) 1 q11EdgeS004G021082E2LogP1 q11EdgeS004G021082E2LogP2 q11EdgeS004G021082E2LogP1_exact hBridge19
theorem q11EdgeS004G021082E2LogP3_exact : (q11EdgeS004G021082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G021082E2LogP3 := by
  have hBridge1 : q11EdgeS004G021082E2LogP3 = N3.frac (77735544915378822817549711030246531670647734546363533569967248329) (54151224857376537554061970333946971622677151733062103628603115127428041) := rfl
  have hBridge2 : q11EdgeS004G021082E2LogP2 = N3.frac (18214325700426734127559235235142658471037681) (143132697558317764413395810402197039101849438961) := rfl
  have hBridge3 : q11EdgeS004G021082E2LogY = N3.frac (65328588453) (615084402341) := rfl
  have hInt4 : (615084402341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (615084402341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (378328822003185166280281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (65328588453 : Int) * (65328588453 : Int) * (378328822003185166280281 : Int) = (4267824469261444933209 : Int) * 615084402341 * 615084402341 := rfl
  have hBridge8 : (q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogY) = N3.frac (4267824469261444933209) (378328822003185166280281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082E2LogY ^ 2) = (q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogY) := pow_two q11EdgeS004G021082E2LogY
  have hBridge10 : (q11EdgeS004G021082E2LogY ^ 2) = N3.frac (4267824469261444933209) (378328822003185166280281) := hBridge9.trans hBridge8
  have hInt11 : (143132697558317764413395810402197039101849438961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (378328822003185166280281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (54151224857376537554061970333946971622677151733062103628603115127428041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18214325700426734127559235235142658471037681 : Int) * (4267824469261444933209 : Int) * (54151224857376537554061970333946971622677151733062103628603115127428041 : Int) = (77735544915378822817549711030246531670647734546363533569967248329 : Int) * 143132697558317764413395810402197039101849438961 * 378328822003185166280281 := rfl
  have hBridge15 : (q11EdgeS004G021082E2LogP2 * (q11EdgeS004G021082E2LogY ^ 2)) = N3.frac (77735544915378822817549711030246531670647734546363533569967248329) (54151224857376537554061970333946971622677151733062103628603115127428041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (54151224857376537554061970333946971622677151733062103628603115127428041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (54151224857376537554061970333946971622677151733062103628603115127428041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77735544915378822817549711030246531670647734546363533569967248329 : Int) * 54151224857376537554061970333946971622677151733062103628603115127428041 = (77735544915378822817549711030246531670647734546363533569967248329 : Int) * 54151224857376537554061970333946971622677151733062103628603115127428041 := rfl
  have hBridge19 : (q11EdgeS004G021082E2LogP2 * (q11EdgeS004G021082E2LogY ^ 2)) = q11EdgeS004G021082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082E2LogY ^ 2) 2 q11EdgeS004G021082E2LogP2 q11EdgeS004G021082E2LogP3 q11EdgeS004G021082E2LogP2_exact hBridge19
theorem q11EdgeS004G021082E2LogP4_exact : (q11EdgeS004G021082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G021082E2LogP4 := by
  have hBridge1 : q11EdgeS004G021082E2LogP4 = N3.frac (331761660721225838773520615247232676359713905627823303683450321895138878868692921857761) (20486969110320864118718656602306379056465614948469151364703907304950913378224181174670464759521) := rfl
  have hBridge2 : q11EdgeS004G021082E2LogP3 = N3.frac (77735544915378822817549711030246531670647734546363533569967248329) (54151224857376537554061970333946971622677151733062103628603115127428041) := rfl
  have hBridge3 : q11EdgeS004G021082E2LogY = N3.frac (65328588453) (615084402341) := rfl
  have hInt4 : (615084402341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (615084402341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (378328822003185166280281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (65328588453 : Int) * (65328588453 : Int) * (378328822003185166280281 : Int) = (4267824469261444933209 : Int) * 615084402341 * 615084402341 := rfl
  have hBridge8 : (q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogY) = N3.frac (4267824469261444933209) (378328822003185166280281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082E2LogY ^ 2) = (q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogY) := pow_two q11EdgeS004G021082E2LogY
  have hBridge10 : (q11EdgeS004G021082E2LogY ^ 2) = N3.frac (4267824469261444933209) (378328822003185166280281) := hBridge9.trans hBridge8
  have hInt11 : (54151224857376537554061970333946971622677151733062103628603115127428041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (378328822003185166280281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20486969110320864118718656602306379056465614948469151364703907304950913378224181174670464759521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (77735544915378822817549711030246531670647734546363533569967248329 : Int) * (4267824469261444933209 : Int) * (20486969110320864118718656602306379056465614948469151364703907304950913378224181174670464759521 : Int) = (331761660721225838773520615247232676359713905627823303683450321895138878868692921857761 : Int) * 54151224857376537554061970333946971622677151733062103628603115127428041 * 378328822003185166280281 := rfl
  have hBridge15 : (q11EdgeS004G021082E2LogP3 * (q11EdgeS004G021082E2LogY ^ 2)) = N3.frac (331761660721225838773520615247232676359713905627823303683450321895138878868692921857761) (20486969110320864118718656602306379056465614948469151364703907304950913378224181174670464759521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20486969110320864118718656602306379056465614948469151364703907304950913378224181174670464759521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20486969110320864118718656602306379056465614948469151364703907304950913378224181174670464759521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (331761660721225838773520615247232676359713905627823303683450321895138878868692921857761 : Int) * 20486969110320864118718656602306379056465614948469151364703907304950913378224181174670464759521 = (331761660721225838773520615247232676359713905627823303683450321895138878868692921857761 : Int) * 20486969110320864118718656602306379056465614948469151364703907304950913378224181174670464759521 := rfl
  have hBridge19 : (q11EdgeS004G021082E2LogP3 * (q11EdgeS004G021082E2LogY ^ 2)) = q11EdgeS004G021082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082E2LogY ^ 2) 3 q11EdgeS004G021082E2LogP3 q11EdgeS004G021082E2LogP4 q11EdgeS004G021082E2LogP3_exact hBridge19
theorem q11EdgeS004G021082E2LogP5_exact : (q11EdgeS004G021082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G021082E2LogP5 := by
  have hBridge1 : q11EdgeS004G021082E2LogP5 = N3.frac (1415900533588861227621248039214822200435442186370928817983861906973573552475578824439261895790142380843285049) (7750810889923334967252249956464499616152033178264725324376316345826864525473052040027864925479545363636036998749305401) := rfl
  have hBridge2 : q11EdgeS004G021082E2LogP4 = N3.frac (331761660721225838773520615247232676359713905627823303683450321895138878868692921857761) (20486969110320864118718656602306379056465614948469151364703907304950913378224181174670464759521) := rfl
  have hBridge3 : q11EdgeS004G021082E2LogY = N3.frac (65328588453) (615084402341) := rfl
  have hInt4 : (615084402341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (615084402341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (378328822003185166280281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (65328588453 : Int) * (65328588453 : Int) * (378328822003185166280281 : Int) = (4267824469261444933209 : Int) * 615084402341 * 615084402341 := rfl
  have hBridge8 : (q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogY) = N3.frac (4267824469261444933209) (378328822003185166280281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082E2LogY ^ 2) = (q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogY) := pow_two q11EdgeS004G021082E2LogY
  have hBridge10 : (q11EdgeS004G021082E2LogY ^ 2) = N3.frac (4267824469261444933209) (378328822003185166280281) := hBridge9.trans hBridge8
  have hInt11 : (20486969110320864118718656602306379056465614948469151364703907304950913378224181174670464759521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (378328822003185166280281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7750810889923334967252249956464499616152033178264725324376316345826864525473052040027864925479545363636036998749305401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (331761660721225838773520615247232676359713905627823303683450321895138878868692921857761 : Int) * (4267824469261444933209 : Int) * (7750810889923334967252249956464499616152033178264725324376316345826864525473052040027864925479545363636036998749305401 : Int) = (1415900533588861227621248039214822200435442186370928817983861906973573552475578824439261895790142380843285049 : Int) * 20486969110320864118718656602306379056465614948469151364703907304950913378224181174670464759521 * 378328822003185166280281 := rfl
  have hBridge15 : (q11EdgeS004G021082E2LogP4 * (q11EdgeS004G021082E2LogY ^ 2)) = N3.frac (1415900533588861227621248039214822200435442186370928817983861906973573552475578824439261895790142380843285049) (7750810889923334967252249956464499616152033178264725324376316345826864525473052040027864925479545363636036998749305401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7750810889923334967252249956464499616152033178264725324376316345826864525473052040027864925479545363636036998749305401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7750810889923334967252249956464499616152033178264725324376316345826864525473052040027864925479545363636036998749305401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1415900533588861227621248039214822200435442186370928817983861906973573552475578824439261895790142380843285049 : Int) * 7750810889923334967252249956464499616152033178264725324376316345826864525473052040027864925479545363636036998749305401 = (1415900533588861227621248039214822200435442186370928817983861906973573552475578824439261895790142380843285049 : Int) * 7750810889923334967252249956464499616152033178264725324376316345826864525473052040027864925479545363636036998749305401 := rfl
  have hBridge19 : (q11EdgeS004G021082E2LogP4 * (q11EdgeS004G021082E2LogY ^ 2)) = q11EdgeS004G021082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082E2LogY ^ 2) 4 q11EdgeS004G021082E2LogP4 q11EdgeS004G021082E2LogP5 q11EdgeS004G021082E2LogP4_exact hBridge19
theorem q11EdgeS004G021082E2LogP6_exact : (q11EdgeS004G021082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G021082E2LogP6 := by
  have hBridge1 : q11EdgeS004G021082E2LogP6 = N3.frac (6042814943290878353522068330801096674064544020824362912780901508615903037935116140635163685511635305179001279504236881731953292241) (2932355153554154609963370879061670652539510959670016459949848401155780164547299063546281299770034075764263505251283781166998038133335633097681) := rfl
  have hBridge2 : q11EdgeS004G021082E2LogP5 = N3.frac (1415900533588861227621248039214822200435442186370928817983861906973573552475578824439261895790142380843285049) (7750810889923334967252249956464499616152033178264725324376316345826864525473052040027864925479545363636036998749305401) := rfl
  have hBridge3 : q11EdgeS004G021082E2LogY = N3.frac (65328588453) (615084402341) := rfl
  have hInt4 : (615084402341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (615084402341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (378328822003185166280281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (65328588453 : Int) * (65328588453 : Int) * (378328822003185166280281 : Int) = (4267824469261444933209 : Int) * 615084402341 * 615084402341 := rfl
  have hBridge8 : (q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogY) = N3.frac (4267824469261444933209) (378328822003185166280281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082E2LogY ^ 2) = (q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogY) := pow_two q11EdgeS004G021082E2LogY
  have hBridge10 : (q11EdgeS004G021082E2LogY ^ 2) = N3.frac (4267824469261444933209) (378328822003185166280281) := hBridge9.trans hBridge8
  have hInt11 : (7750810889923334967252249956464499616152033178264725324376316345826864525473052040027864925479545363636036998749305401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (378328822003185166280281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2932355153554154609963370879061670652539510959670016459949848401155780164547299063546281299770034075764263505251283781166998038133335633097681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1415900533588861227621248039214822200435442186370928817983861906973573552475578824439261895790142380843285049 : Int) * (4267824469261444933209 : Int) * (2932355153554154609963370879061670652539510959670016459949848401155780164547299063546281299770034075764263505251283781166998038133335633097681 : Int) = (6042814943290878353522068330801096674064544020824362912780901508615903037935116140635163685511635305179001279504236881731953292241 : Int) * 7750810889923334967252249956464499616152033178264725324376316345826864525473052040027864925479545363636036998749305401 * 378328822003185166280281 := rfl
  have hBridge15 : (q11EdgeS004G021082E2LogP5 * (q11EdgeS004G021082E2LogY ^ 2)) = N3.frac (6042814943290878353522068330801096674064544020824362912780901508615903037935116140635163685511635305179001279504236881731953292241) (2932355153554154609963370879061670652539510959670016459949848401155780164547299063546281299770034075764263505251283781166998038133335633097681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2932355153554154609963370879061670652539510959670016459949848401155780164547299063546281299770034075764263505251283781166998038133335633097681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2932355153554154609963370879061670652539510959670016459949848401155780164547299063546281299770034075764263505251283781166998038133335633097681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6042814943290878353522068330801096674064544020824362912780901508615903037935116140635163685511635305179001279504236881731953292241 : Int) * 2932355153554154609963370879061670652539510959670016459949848401155780164547299063546281299770034075764263505251283781166998038133335633097681 = (6042814943290878353522068330801096674064544020824362912780901508615903037935116140635163685511635305179001279504236881731953292241 : Int) * 2932355153554154609963370879061670652539510959670016459949848401155780164547299063546281299770034075764263505251283781166998038133335633097681 := rfl
  have hBridge19 : (q11EdgeS004G021082E2LogP5 * (q11EdgeS004G021082E2LogY ^ 2)) = q11EdgeS004G021082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082E2LogY ^ 2) 5 q11EdgeS004G021082E2LogP5 q11EdgeS004G021082E2LogP6 q11EdgeS004G021082E2LogP5_exact hBridge19
def q11EdgeS004G021082E2LogPositive : QI := ⟨((-527679195161 : Rat) / 1099511627776), ((-527679195159 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G021082E2LogPositive_exact : logPos q11EdgeS004G021082E2LogArgument q11EdgeS004G021082E2LogK = q11EdgeS004G021082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G021082E2LogArgument q11EdgeS004G021082E2LogK q11EdgeS004G021082E2LogDown q11EdgeS004G021082E2LogUp q11EdgeS004G021082E2LogY q11EdgeS004G021082E2LogH0 q11EdgeS004G021082E2LogP6 q11EdgeS004G021082E2LogPositive
    q11EdgeS004G021082E2LogDown_exact q11EdgeS004G021082E2LogUp_exact q11EdgeS004G021082E2LogY_exact q11EdgeS004G021082E2LogH0_exact q11EdgeS004G021082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082E2LogDown = N3.frac (340206495397) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G021082E2LogUp = N3.frac (1360825981589) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G021082E2LogY = N3.frac (65328588453) (615084402341) := rfl
  have hBridge7 : q11EdgeS004G021082E2LogH0 = N3.frac (2995359555058607450418760270625586095167403177981303764390689818181621671550245441934301757348665833253854851515676885932) (2984062192620483962392116233238832352218532773631919249884881793143342842307125035410727996309624964999874244518482579385) := rfl
  have hBridge8 : q11EdgeS004G021082E2LogP6 = N3.frac (6042814943290878353522068330801096674064544020824362912780901508615903037935116140635163685511635305179001279504236881731953292241) (2932355153554154609963370879061670652539510959670016459949848401155780164547299063546281299770034075764263505251283781166998038133335633097681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (340206495397 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 340206495396 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G021082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (615084402341 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615084402340 rfl
  have hInt15 : (0 : Int) * 615084402341 ≤ (65328588453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65328588453 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G021082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (615084402341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2984062192620483962392116233238832352218532773631919249884881793143342842307125035410727996309624964999874244518482579385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1835450110296344398642130334011911356077031436493310095736215550787005423903338211971566091069822125182800692829809752669242812340285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (65328588453 : Int) * (2995359555058607450418760270625586095167403177981303764390689818181621671550245441934301757348665833253854851515676885932 : Int) * (1835450110296344398642130334011911356077031436493310095736215550787005423903338211971566091069822125182800692829809752669242812340285 : Int) = (195682611641184960423686792230165818863110574355064904952259051436764558988851922987265107769745658649263405470465078558776253343196 : Int) * 615084402341 * 2984062192620483962392116233238832352218532773631919249884881793143342842307125035410727996309624964999874244518482579385 := rfl
  have hBridge21 : (q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogH0) = N3.frac (195682611641184960423686792230165818863110574355064904952259051436764558988851922987265107769745658649263405470465078558776253343196) (1835450110296344398642130334011911356077031436493310095736215550787005423903338211971566091069822125182800692829809752669242812340285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1835450110296344398642130334011911356077031436493310095736215550787005423903338211971566091069822125182800692829809752669242812340285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1835450110296344398642130334011911356077031436493310095736215550787005423903338211971566091069822125182800692829809752669242812340285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (195682611641184960423686792230165818863110574355064904952259051436764558988851922987265107769745658649263405470465078558776253343196 : Int) * (1835450110296344398642130334011911356077031436493310095736215550787005423903338211971566091069822125182800692829809752669242812340285 : Int) = (391365223282369920847373584460331637726221148710129809904518102873529117977703845974530215539491317298526810940930157117552506686392 : Int) * 1 * 1835450110296344398642130334011911356077031436493310095736215550787005423903338211971566091069822125182800692829809752669242812340285 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogH0)) = N3.frac (391365223282369920847373584460331637726221148710129809904518102873529117977703845974530215539491317298526810940930157117552506686392) (1835450110296344398642130334011911356077031436493310095736215550787005423903338211971566091069822125182800692829809752669242812340285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (615084402341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2932355153554154609963370879061670652539510959670016459949848401155780164547299063546281299770034075764263505251283781166998038133335633097681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1803645917075408470246829941049371484198244572517051428845885066658457456148158081327153413262116070232666330933523599562089619798362275152645976358071221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (65328588453 : Int) * (6042814943290878353522068330801096674064544020824362912780901508615903037935116140635163685511635305179001279504236881731953292241 : Int) * (1803645917075408470246829941049371484198244572517051428845885066658457456148158081327153413262116070232666330933523599562089619798362275152645976358071221 : Int) = (394768570527888325426129445036249508421029675095536666524979848414695163216215649268312278431080341595064034086292715116490810488630727093173 : Int) * 615084402341 * 2932355153554154609963370879061670652539510959670016459949848401155780164547299063546281299770034075764263505251283781166998038133335633097681 := rfl
  have hBridge31 : (q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogP6) = N3.frac (394768570527888325426129445036249508421029675095536666524979848414695163216215649268312278431080341595064034086292715116490810488630727093173) (1803645917075408470246829941049371484198244572517051428845885066658457456148158081327153413262116070232666330933523599562089619798362275152645976358071221) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (615084402341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (615084402341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (378328822003185166280281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (65328588453 : Int) * (65328588453 : Int) * (378328822003185166280281 : Int) = (4267824469261444933209 : Int) * 615084402341 * 615084402341 := rfl
  have hBridge36 : (q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogY) = N3.frac (4267824469261444933209) (378328822003185166280281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G021082E2LogY ^ 2) = (q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogY) := pow_two q11EdgeS004G021082E2LogY
  have hBridge38 : (q11EdgeS004G021082E2LogY ^ 2) = N3.frac (4267824469261444933209) (378328822003185166280281) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (378328822003185166280281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (378328822003185166280281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 378328822003185166280281 - (4267824469261444933209 : Int) * 1) * (378328822003185166280281 : Int) = (374060997533923721347072 : Int) * 1 * 378328822003185166280281 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G021082E2LogY ^ 2)) = N3.frac (374060997533923721347072) (378328822003185166280281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1803645917075408470246829941049371484198244572517051428845885066658457456148158081327153413262116070232666330933523599562089619798362275152645976358071221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (378328822003185166280281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1783299478392729621942230321157727247163455628000042710711961066449984276341071535632939160050117335598329664046034917278689409216027131064400329259876352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (374060997533923721347072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (394768570527888325426129445036249508421029675095536666524979848414695163216215649268312278431080341595064034086292715116490810488630727093173 : Int) * 378328822003185166280281 * (1783299478392729621942230321157727247163455628000042710711961066449984276341071535632939160050117335598329664046034917278689409216027131064400329259876352 : Int) = (394768570527888325426129445036249508421029675095536666524979848414695163216215649268312278431080341595064034086292715116490810488630727093173 : Int) * 1803645917075408470246829941049371484198244572517051428845885066658457456148158081327153413262116070232666330933523599562089619798362275152645976358071221 * (374060997533923721347072 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogP6) / ((1 : Rat) - (q11EdgeS004G021082E2LogY ^ 2))) = N3.frac (394768570527888325426129445036249508421029675095536666524979848414695163216215649268312278431080341595064034086292715116490810488630727093173) (1783299478392729621942230321157727247163455628000042710711961066449984276341071535632939160050117335598329664046034917278689409216027131064400329259876352) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1783299478392729621942230321157727247163455628000042710711961066449984276341071535632939160050117335598329664046034917278689409216027131064400329259876352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (891649739196364810971115160578863623581727814000021355355980533224992138170535767816469580025058667799164832023017458639344704608013565532200164629938176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (394768570527888325426129445036249508421029675095536666524979848414695163216215649268312278431080341595064034086292715116490810488630727093173 : Int) * (891649739196364810971115160578863623581727814000021355355980533224992138170535767816469580025058667799164832023017458639344704608013565532200164629938176 : Int) = (394768570527888325426129445036249508421029675095536666524979848414695163216215649268312278431080341595064034086292715116490810488630727093173 : Int) * 1 * 1783299478392729621942230321157727247163455628000042710711961066449984276341071535632939160050117335598329664046034917278689409216027131064400329259876352 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogP6) / ((1 : Rat) - (q11EdgeS004G021082E2LogY ^ 2)))) = N3.frac (394768570527888325426129445036249508421029675095536666524979848414695163216215649268312278431080341595064034086292715116490810488630727093173) (891649739196364810971115160578863623581727814000021355355980533224992138170535767816469580025058667799164832023017458639344704608013565532200164629938176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge60 : (q11EdgeS004G021082E2LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS004G021082E2LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge61 : (q11EdgeS004G021082E2LogK : Rat) = N3.frac (-1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-1 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hBridge65 : (q11EdgeS004G021082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1360825981589 : Int) * 274877906944 - (340206495397 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS004G021082E2LogUp - q11EdgeS004G021082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1360825981588 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (340206495397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1360825981588 : Int) = (1 : Int) * 1099511627776 * (340206495397 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G021082E2LogUp - q11EdgeS004G021082E2LogDown) / q11EdgeS004G021082E2LogDown) = N3.frac (1) (1360825981588) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1835450110296344398642130334011911356077031436493310095736215550787005423903338211971566091069822125182800692829809752669242812340285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (891649739196364810971115160578863623581727814000021355355980533224992138170535767816469580025058667799164832023017458639344704608013565532200164629938176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (343285149590600452223879336822862495078965208390008221812052505291621973195656270609340788309647587102678460328861721576147711274085222729897063382526197760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((391365223282369920847373584460331637726221148710129809904518102873529117977703845974530215539491317298526810940930157117552506686392 : Int) * 891649739196364810971115160578863623581727814000021355355980533224992138170535767816469580025058667799164832023017458639344704608013565532200164629938176 - (394768570527888325426129445036249508421029675095536666524979848414695163216215649268312278431080341595064034086292715116490810488630727093173 : Int) * 1835450110296344398642130334011911356077031436493310095736215550787005423903338211971566091069822125182800692829809752669242812340285) * (343285149590600452223879336822862495078965208390008221812052505291621973195656270609340788309647587102678460328861721576147711274085222729897063382526197760 : Int) = (73197232910393054868211933218240555073171436711068212499801419077280882938633787596657926747440043852493865607855038282895564738265020101363367322714850507 : Int) * 1835450110296344398642130334011911356077031436493310095736215550787005423903338211971566091069822125182800692829809752669242812340285 * 891649739196364810971115160578863623581727814000021355355980533224992138170535767816469580025058667799164832023017458639344704608013565532200164629938176 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogP6) / ((1 : Rat) - (q11EdgeS004G021082E2LogY ^ 2))))) = N3.frac (73197232910393054868211933218240555073171436711068212499801419077280882938633787596657926747440043852493865607855038282895564738265020101363367322714850507) (343285149590600452223879336822862495078965208390008221812052505291621973195656270609340788309647587102678460328861721576147711274085222729897063382526197760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G021082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (343285149590600452223879336822862495078965208390008221812052505291621973195656270609340788309647587102678460328861721576147711274085222729897063382526197760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (32738223036823315832508023912702798374077339972496816807942629365122029609265925465520933943714865408199163468252346189131518485458872101773935640576000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((73197232910393054868211933218240555073171436711068212499801419077280882938633787596657926747440043852493865607855038282895564738265020101363367322714850507 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 343285149590600452223879336822862495078965208390008221812052505291621973195656270609340788309647587102678460328861721576147711274085222729897063382526197760) * (32738223036823315832508023912702798374077339972496816807942629365122029609265925465520933943714865408199163468252346189131518485458872101773935640576000000000000000000000 : Int) = (-15711774888651915779457849884577520788588672224620533235667921863523071491732625267949388029888955598124097344454167675301045543528895945680318917995271925114107732697893 : Int) * 343285149590600452223879336822862495078965208390008221812052505291621973195656270609340788309647587102678460328861721576147711274085222729897063382526197760 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogP6) / ((1 : Rat) - (q11EdgeS004G021082E2LogY ^ 2))))) + ((q11EdgeS004G021082E2LogK : Rat) * L2.hi)) = N3.frac (-15711774888651915779457849884577520788588672224620533235667921863523071491732625267949388029888955598124097344454167675301045543528895945680318917995271925114107732697893) (32738223036823315832508023912702798374077339972496816807942629365122029609265925465520933943714865408199163468252346189131518485458872101773935640576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1835450110296344398642130334011911356077031436493310095736215550787005423903338211971566091069822125182800692829809752669242812340285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (891649739196364810971115160578863623581727814000021355355980533224992138170535767816469580025058667799164832023017458639344704608013565532200164629938176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (343285149590600452223879336822862495078965208390008221812052505291621973195656270609340788309647587102678460328861721576147711274085222729897063382526197760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((391365223282369920847373584460331637726221148710129809904518102873529117977703845974530215539491317298526810940930157117552506686392 : Int) * 891649739196364810971115160578863623581727814000021355355980533224992138170535767816469580025058667799164832023017458639344704608013565532200164629938176 + (394768570527888325426129445036249508421029675095536666524979848414695163216215649268312278431080341595064034086292715116490810488630727093173 : Int) * 1835450110296344398642130334011911356077031436493310095736215550787005423903338211971566091069822125182800692829809752669242812340285) * (343285149590600452223879336822862495078965208390008221812052505291621973195656270609340788309647587102678460328861721576147711274085222729897063382526197760 : Int) = (73197232910697026667518407228818674745849348832552405349624982310505117421913102872334412797376644306885797470883237589142010128904718025439612982576593717 : Int) * 1835450110296344398642130334011911356077031436493310095736215550787005423903338211971566091069822125182800692829809752669242812340285 * 891649739196364810971115160578863623581727814000021355355980533224992138170535767816469580025058667799164832023017458639344704608013565532200164629938176 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogP6) / ((1 : Rat) - (q11EdgeS004G021082E2LogY ^ 2))))) = N3.frac (73197232910697026667518407228818674745849348832552405349624982310505117421913102872334412797376644306885797470883237589142010128904718025439612982576593717) (343285149590600452223879336822862495078965208390008221812052505291621973195656270609340788309647587102678460328861721576147711274085222729897063382526197760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (343285149590600452223879336822862495078965208390008221812052505291621973195656270609340788309647587102678460328861721576147711274085222729897063382526197760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1360825981588 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (343285149590600452223879336822862495078965208390008221812052505291621973195656270609340788309647587102678460328861721576147711274085222729897063382526197760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((73197232910697026667518407228818674745849348832552405349624982310505117421913102872334412797376644306885797470883237589142010128904718025439612982576593717 : Int) * 1360825981588 + (1 : Int) * 343285149590600452223879336822862495078965208390008221812052505291621973195656270609340788309647587102678460328861721576147711274085222729897063382526197760) * (343285149590600452223879336822862495078965208390008221812052505291621973195656270609340788309647587102678460328861721576147711274085222729897063382526197760 : Int) = (73197232910949289009827603774755338316804571736514064897673067679592275016583080963772475334517284052263315668649552693058495715516437916130319840122813237 : Int) * 343285149590600452223879336822862495078965208390008221812052505291621973195656270609340788309647587102678460328861721576147711274085222729897063382526197760 * 1360825981588 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogP6) / ((1 : Rat) - (q11EdgeS004G021082E2LogY ^ 2))))) + ((q11EdgeS004G021082E2LogUp - q11EdgeS004G021082E2LogDown) / q11EdgeS004G021082E2LogDown)) = N3.frac (73197232910949289009827603774755338316804571736514064897673067679592275016583080963772475334517284052263315668649552693058495715516437916130319840122813237) (343285149590600452223879336822862495078965208390008221812052505291621973195656270609340788309647587102678460328861721576147711274085222729897063382526197760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G021082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (343285149590600452223879336822862495078965208390008221812052505291621973195656270609340788309647587102678460328861721576147711274085222729897063382526197760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (32738223036823315832508023912702798374077339972496816807942629365122029609265925465520933943714865408199163468252346189131518485458872101773935640576000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((73197232910949289009827603774755338316804571736514064897673067679592275016583080963772475334517284052263315668649552693058495715516437916130319840122813237 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 343285149590600452223879336822862495078965208390008221812052505291621973195656270609340788309647587102678460328861721576147711274085222729897063382526197760) * (32738223036823315832508023912702798374077339972496816807942629365122029609265925465520933943714865408199163468252346189131518485458872101773935640576000000000000000000000 : Int) = (-15711774888598869157948397474251003331021741991402462738827386336226871664561171231960945555497695787640280162952382206506641567319228784087539736640553912044011043151067 : Int) * 343285149590600452223879336822862495078965208390008221812052505291621973195656270609340788309647587102678460328861721576147711274085222729897063382526197760 * 1000000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogP6) / ((1 : Rat) - (q11EdgeS004G021082E2LogY ^ 2))))) + ((q11EdgeS004G021082E2LogUp - q11EdgeS004G021082E2LogDown) / q11EdgeS004G021082E2LogDown)) + ((q11EdgeS004G021082E2LogK : Rat) * L2.lo)) = N3.frac (-15711774888598869157948397474251003331021741991402462738827386336226871664561171231960945555497695787640280162952382206506641567319228784087539736640553912044011043151067) (32738223036823315832508023912702798374077339972496816807942629365122029609265925465520933943714865408199163468252346189131518485458872101773935640576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (32738223036823315832508023912702798374077339972496816807942629365122029609265925465520933943714865408199163468252346189131518485458872101773935640576000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-527679195161 : Int) * 32738223036823315832508023912702798374077339972496816807942629365122029609265925465520933943714865408199163468252346189131518485458872101773935640576000000000000000000000 ≤ (-15711774888651915779457849884577520788588672224620533235667921863523071491732625267949388029888955598124097344454167675301045543528895945680318917995271925114107732697893 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 487495724582388956671169905979999247852566987278784900285334762095522739040884690250542851960346069390545433370743584564267903812509934768161398770232279510967524524032 rfl
  have hInt114 : (-15711774888651915779457849884577520788588672224620533235667921863523071491732625267949388029888955598124097344454167675301045543528895945680318917995271925114107732697893 : Int) * 1099511627776 < ((-527679195161 : Int)+1) * 32738223036823315832508023912702798374077339972496816807942629365122029609265925465520933943714865408199163468252346189131518485458872101773935640576000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32250727312240926875836854006722799126224772985218031907657294603026506870225040775270391091754519338808618034881602604567250581646362167005774241805767720489032475475967 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogP6) / ((1 : Rat) - (q11EdgeS004G021082E2LogY ^ 2))))) + ((q11EdgeS004G021082E2LogK : Rat) * L2.hi))) = N3.frac (-527679195161) 1099511627776 := root129_rdn_cert (-527679195161 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (32738223036823315832508023912702798374077339972496816807942629365122029609265925465520933943714865408199163468252346189131518485458872101773935640576000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-527679195159 : Int)-1) * 32738223036823315832508023912702798374077339972496816807942629365122029609265925465520933943714865408199163468252346189131518485458872101773935640576000000000000000000000 < (-15711774888598869157948397474251003331021741991402462738827386336226871664561171231960945555497695787640280162952382206506641567319228784087539736640553912044011043151067 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26074649851634466972679027419973670066803225773840250809345857469228794080192229365600877840636580000215959009596765557450668928403904372044937166364686592850546558763007 rfl
  have hInt118 : (-15711774888598869157948397474251003331021741991402462738827386336226871664561171231960945555497695787640280162952382206506641567319228784087539736640553912044011043151067 : Int) * 1099511627776 ≤ (-527679195159 : Int) * 32738223036823315832508023912702798374077339972496816807942629365122029609265925465520933943714865408199163468252346189131518485458872101773935640576000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6663573185188848859828996492729128307274114198656565998596771895893235529073696099920056103078285407983204458655580631680849557054967729728998474211313407149453441236992 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogP6) / ((1 : Rat) - (q11EdgeS004G021082E2LogY ^ 2))))) + ((q11EdgeS004G021082E2LogUp - q11EdgeS004G021082E2LogDown) / q11EdgeS004G021082E2LogDown)) + ((q11EdgeS004G021082E2LogK : Rat) * L2.lo))) = N3.frac (-527679195159) 1099511627776 := root129_rup_cert (-527679195159 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G021082E2LogPositive.lo = N3.frac (-527679195161) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G021082E2LogPositive.hi = N3.frac (-527679195159) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-527679195161 : Int) * 1099511627776 = (-527679195161 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogP6) / ((1 : Rat) - (q11EdgeS004G021082E2LogY ^ 2))))) + ((q11EdgeS004G021082E2LogK : Rat) * L2.hi))) = q11EdgeS004G021082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-527679195159 : Int) * 1099511627776 = (-527679195159 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G021082E2LogY * q11EdgeS004G021082E2LogP6) / ((1 : Rat) - (q11EdgeS004G021082E2LogY ^ 2))))) + ((q11EdgeS004G021082E2LogUp - q11EdgeS004G021082E2LogDown) / q11EdgeS004G021082E2LogDown)) + ((q11EdgeS004G021082E2LogK : Rat) * L2.lo))) = q11EdgeS004G021082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G021082E2LogValue : QI := ⟨((-527679195161 : Rat) / 1099511627776), ((-527679195159 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G021082E2LogValue_exact : logI q11EdgeS004G021082E2LogArgument = q11EdgeS004G021082E2LogValue := by
  refine q11LogI082_exact q11EdgeS004G021082E2LogArgument q11EdgeS004G021082E2LogK q11EdgeS004G021082E2LogPositive q11EdgeS004G021082E2LogValue q11EdgeS004G021082E2LogK_exact q11EdgeS004G021082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082E2LogArgument = N3.frac (1294589004938836526749965611983915350159521) (2091987782978873614109490186272388025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2091987782978873614109490186272388025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2091987782978873614109490186272388024999999 rfl
  have hInt7 : (0 : Int) * 2091987782978873614109490186272388025000000 < (1294589004938836526749965611983915350159521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1294589004938836526749965611983915350159520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G021082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G021082E2LogPositive.lo = N3.frac (-527679195161) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G021082E2LogPositive.hi = N3.frac (-527679195159) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G021082E2LogValue.lo = N3.frac (-527679195161) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G021082E2LogValue.hi = N3.frac (-527679195159) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-527679195161 : Int) * 1099511627776 = (-527679195161 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G021082E2LogPositive.lo = q11EdgeS004G021082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-527679195159 : Int) * 1099511627776 = (-527679195159 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G021082E2LogPositive.hi = q11EdgeS004G021082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G021082E2AtanMagnitude : Rat := ((85764032187168142289 : Rat) / 1134563147525000000000)
def q11EdgeS004G021082E2AtanReduced : Rat := ((85764032187168142289 : Rat) / 1134563147525000000000)
def q11EdgeS004G021082E2AtanRatio : Rat := ((85764032187168142289 : Rat) / 1134563147525000000000)
def q11EdgeS004G021082E2AtanDown : Rat := ((83114413543 : Rat) / 1099511627776)
def q11EdgeS004G021082E2AtanUp : Rat := ((10389301693 : Rat) / 137438953472)
def q11EdgeS004G021082E2AtanIndex : Nat := 0
theorem q11EdgeS004G021082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G021082E2AtanArgument = q11EdgeS004G021082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS004G021082E2AtanArgument = N3.frac (85764032187168142289) (1134563147525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt5 : (0 : Int) * 1134563147525000000000 ≤ (85764032187168142289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85764032187168142289 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G021082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G021082E2AtanMagnitude = N3.frac (85764032187168142289) (1134563147525000000000) := rfl
  have hInt8 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (85764032187168142289 : Int) * 1134563147525000000000 = (85764032187168142289 : Int) * 1134563147525000000000 := rfl
  have hBridge11 : q11EdgeS004G021082E2AtanArgument = q11EdgeS004G021082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G021082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS004G021082E2AtanMagnitude = q11EdgeS004G021082E2AtanReduced := by
  have hBridge1 : q11EdgeS004G021082E2AtanMagnitude = N3.frac (85764032187168142289) (1134563147525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (85764032187168142289 : Int) * 1 ≤ (1 : Int) * 1134563147525000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1048799115337831857711 rfl
  have hBridge6 : q11EdgeS004G021082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G021082E2AtanReduced = N3.frac (85764032187168142289) (1134563147525000000000) := rfl
  have hInt8 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (85764032187168142289 : Int) * 1134563147525000000000 = (85764032187168142289 : Int) * 1134563147525000000000 := rfl
  have hBridge11 : q11EdgeS004G021082E2AtanMagnitude = q11EdgeS004G021082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G021082E2AtanIndex_exact : atIdx q11EdgeS004G021082E2AtanReduced = q11EdgeS004G021082E2AtanIndex := by
  have hBridge1 : q11EdgeS004G021082E2AtanReduced = N3.frac (85764032187168142289) (1134563147525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (85764032187168142289 : Int) * 8 < (1 : Int) * 1134563147525000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 448450890027654861687 rfl
  have hBridge13 : q11EdgeS004G021082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G021082E2AtanIndex]
theorem q11EdgeS004G021082E2AtanRatio_exact : (q11EdgeS004G021082E2AtanReduced - (q11EdgeS004G021082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS004G021082E2AtanReduced * ((q11EdgeS004G021082E2AtanIndex : Rat) / 4)) = q11EdgeS004G021082E2AtanRatio := by
  have hBridge1 : q11EdgeS004G021082E2AtanReduced = N3.frac (85764032187168142289) (1134563147525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G021082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G021082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G021082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G021082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((85764032187168142289 : Int) * 1 - (0 : Int) * 1134563147525000000000) * (1134563147525000000000 : Int) = (85764032187168142289 : Int) * 1134563147525000000000 * 1 := rfl
  have hBridge16 : (q11EdgeS004G021082E2AtanReduced - ((q11EdgeS004G021082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (85764032187168142289) (1134563147525000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (85764032187168142289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1134563147525000000000 * 1 := rfl
  have hBridge22 : (q11EdgeS004G021082E2AtanReduced * ((q11EdgeS004G021082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G021082E2AtanReduced * ((q11EdgeS004G021082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (85764032187168142289 : Int) * 1 * (1134563147525000000000 : Int) = (85764032187168142289 : Int) * 1134563147525000000000 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G021082E2AtanReduced - ((q11EdgeS004G021082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G021082E2AtanReduced * ((q11EdgeS004G021082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (85764032187168142289) (1134563147525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G021082E2AtanRatio = N3.frac (85764032187168142289) (1134563147525000000000) := rfl
  have hInt35 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1134563147525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (85764032187168142289 : Int) * 1134563147525000000000 = (85764032187168142289 : Int) * 1134563147525000000000 := rfl
  have hBridge38 : ((q11EdgeS004G021082E2AtanReduced - ((q11EdgeS004G021082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G021082E2AtanReduced * ((q11EdgeS004G021082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G021082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G021082E2AtanDown_exact : rdn q11EdgeS004G021082E2AtanRatio = q11EdgeS004G021082E2AtanDown := by
  have hBridge1 : q11EdgeS004G021082E2AtanRatio = N3.frac (85764032187168142289) (1134563147525000000000) := rfl
  have hInt2 : 0 < (1134563147525000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (83114413543 : Int) * 1134563147525000000000 ≤ (85764032187168142289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 705934696913372619264 rfl
  have hInt4 : (85764032187168142289 : Int) * 1099511627776 < ((83114413543 : Int)+1) * 1134563147525000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428628450611627380735 rfl
  have hBridge5 : (rdn q11EdgeS004G021082E2AtanRatio) = N3.frac (83114413543) 1099511627776 := root129_rdn_cert (83114413543 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G021082E2AtanDown = N3.frac (83114413543) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (83114413543 : Int) * 1099511627776 = (83114413543 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G021082E2AtanRatio) = q11EdgeS004G021082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G021082E2AtanUp_exact : rup q11EdgeS004G021082E2AtanRatio = q11EdgeS004G021082E2AtanUp := by
  have hBridge1 : q11EdgeS004G021082E2AtanRatio = N3.frac (85764032187168142289) (1134563147525000000000) := rfl
  have hInt2 : 0 < (1134563147525000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((83114413544 : Int)-1) * 1134563147525000000000 < (85764032187168142289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 705934696913372619263 rfl
  have hInt4 : (85764032187168142289 : Int) * 1099511627776 ≤ (83114413544 : Int) * 1134563147525000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 428628450611627380736 rfl
  have hBridge5 : (rup q11EdgeS004G021082E2AtanRatio) = N3.frac (83114413544) 1099511627776 := root129_rup_cert (83114413544 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G021082E2AtanUp = N3.frac (10389301693) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (83114413544 : Int) * 137438953472 = (10389301693 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G021082E2AtanRatio) = q11EdgeS004G021082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G021082E2AtanH0 : Rat := ((1275787360143823660578358097262899063054129485403097167525907071888242513670001810970636585825466878601088869994508620862819 : Rat) / (495 * 2 ^ 400))
def q11EdgeS004G021082E2AtanH1 : Rat := ((351234437406378849138995784101676290823595055696430456680244994029838260778849850781865355998426349 : Rat) / (495 * 2 ^ 320))
def q11EdgeS004G021082E2AtanH2 : Rat := ((174207081769992570007575241394309693698675065372546046450871483603052139459 : Rat) / (495 * 2 ^ 240))
def q11EdgeS004G021082E2AtanH3 : Rat := ((144048620969529760766140003910261685899357348985439 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G021082E2AtanH4 : Rat := ((13236011964113549525452295 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G021082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G021082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G021082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G021082E2AtanP1 : Rat := ((6908005738596821812849 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G021082E2AtanP2 : Rat := ((47720543284486621659805104531416366781496801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G021082E2AtanP3 : Rat := ((329653786858191609963355224342006534836156354232806162242514196049 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G021082E2AtanP4 : Rat := ((2277250251366561204615559628230990012532016418208505063137481002190944666827581973233601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G021082E2AtanP5 : Rat := ((15731257804661259766143909993658597319425337263895931923924402770652942945532331464670963909382968343380339249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G021082E2AtanP6 : Rat := ((108671619189946023412203581345939248052258060827752239674068757425206482290334695006634534898094945433233933176179643161292807210401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G021082E2AtanH6_exact : hsum (-q11EdgeS004G021082E2AtanDown ^ 2) 6 0 = q11EdgeS004G021082E2AtanH6 := by
  have hBridge1 : q11EdgeS004G021082E2AtanDown = N3.frac (83114413543) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (83114413543 : Int) * (83114413543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6908005738596821812849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082E2AtanDown * q11EdgeS004G021082E2AtanDown) = N3.frac (6908005738596821812849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082E2AtanDown ^ 2) = (q11EdgeS004G021082E2AtanDown * q11EdgeS004G021082E2AtanDown) := pow_two q11EdgeS004G021082E2AtanDown
  have hBridge8 : (q11EdgeS004G021082E2AtanDown ^ 2) = N3.frac (6908005738596821812849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082E2AtanDown ^ 2)) = N3.frac (-6908005738596821812849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6908005738596821812849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G021082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G021082E2AtanH5_exact : hsum (-q11EdgeS004G021082E2AtanDown ^ 2) 5 1 = q11EdgeS004G021082E2AtanH5 := by
  have hBridge1 : q11EdgeS004G021082E2AtanDown = N3.frac (83114413543) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (83114413543 : Int) * (83114413543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6908005738596821812849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082E2AtanDown * q11EdgeS004G021082E2AtanDown) = N3.frac (6908005738596821812849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082E2AtanDown ^ 2) = (q11EdgeS004G021082E2AtanDown * q11EdgeS004G021082E2AtanDown) := pow_two q11EdgeS004G021082E2AtanDown
  have hBridge8 : (q11EdgeS004G021082E2AtanDown ^ 2) = N3.frac (6908005738596821812849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082E2AtanDown ^ 2)) = N3.frac (-6908005738596821812849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6908005738596821812849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6908005738596821812849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G021082E2AtanDown ^ 2)) * q11EdgeS004G021082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G021082E2AtanDown ^ 2)) * q11EdgeS004G021082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G021082E2AtanDown ^ 2)) * q11EdgeS004G021082E2AtanH6)) = q11EdgeS004G021082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082E2AtanDown ^ 2) 5 0 q11EdgeS004G021082E2AtanH6 q11EdgeS004G021082E2AtanH5 q11EdgeS004G021082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d800527a439cff03 : q11EdgeS004G021082E2AtanH4 = N3.frac (13236011964113549525452295) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G021082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082E2AtanH4_exact : hsum (-q11EdgeS004G021082E2AtanDown ^ 2) 4 2 = q11EdgeS004G021082E2AtanH4 := by
  have hBridge1 : q11EdgeS004G021082E2AtanDown = N3.frac (83114413543) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (83114413543 : Int) * (83114413543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6908005738596821812849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082E2AtanDown * q11EdgeS004G021082E2AtanDown) = N3.frac (6908005738596821812849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082E2AtanDown ^ 2) = (q11EdgeS004G021082E2AtanDown * q11EdgeS004G021082E2AtanDown) := pow_two q11EdgeS004G021082E2AtanDown
  have hBridge8 : (q11EdgeS004G021082E2AtanDown ^ 2) = N3.frac (6908005738596821812849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082E2AtanDown ^ 2)) = N3.frac (-6908005738596821812849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6908005738596821812849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082E2AtanH4 = N3.frac (13236011964113549525452295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d800527a439cff03
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6908005738596821812849 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6908005738596821812849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G021082E2AtanDown ^ 2)) * q11EdgeS004G021082E2AtanH5) = N3.frac (-6908005738596821812849) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6908005738596821812849 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13236011964113549525452295 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G021082E2AtanDown ^ 2)) * q11EdgeS004G021082E2AtanH5)) = N3.frac (13236011964113549525452295) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13236011964113549525452295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13236011964113549525452295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G021082E2AtanDown ^ 2)) * q11EdgeS004G021082E2AtanH5)) = q11EdgeS004G021082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082E2AtanDown ^ 2) 4 1 q11EdgeS004G021082E2AtanH5 q11EdgeS004G021082E2AtanH4 q11EdgeS004G021082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6d96785dbc4091ce : q11EdgeS004G021082E2AtanH3 = N3.frac (144048620969529760766140003910261685899357348985439) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G021082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082E2AtanH3_exact : hsum (-q11EdgeS004G021082E2AtanDown ^ 2) 3 3 = q11EdgeS004G021082E2AtanH3 := by
  have hBridge1 : q11EdgeS004G021082E2AtanDown = N3.frac (83114413543) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (83114413543 : Int) * (83114413543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6908005738596821812849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082E2AtanDown * q11EdgeS004G021082E2AtanDown) = N3.frac (6908005738596821812849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082E2AtanDown ^ 2) = (q11EdgeS004G021082E2AtanDown * q11EdgeS004G021082E2AtanDown) := pow_two q11EdgeS004G021082E2AtanDown
  have hBridge8 : (q11EdgeS004G021082E2AtanDown ^ 2) = N3.frac (6908005738596821812849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082E2AtanDown ^ 2)) = N3.frac (-6908005738596821812849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6908005738596821812849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082E2AtanH3 = N3.frac (144048620969529760766140003910261685899357348985439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6d96785dbc4091ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082E2AtanH4 = N3.frac (13236011964113549525452295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d800527a439cff03
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6908005738596821812849 : Int) * (13236011964113549525452295 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-91434446604232590860684932664333292368567538455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082E2AtanDown ^ 2)) * q11EdgeS004G021082E2AtanH4) = N3.frac (-91434446604232590860684932664333292368567538455) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-91434446604232590860684932664333292368567538455 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144048620969529760766140003910261685899357348985439 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G021082E2AtanDown ^ 2)) * q11EdgeS004G021082E2AtanH4)) = N3.frac (144048620969529760766140003910261685899357348985439) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144048620969529760766140003910261685899357348985439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144048620969529760766140003910261685899357348985439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G021082E2AtanDown ^ 2)) * q11EdgeS004G021082E2AtanH4)) = q11EdgeS004G021082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082E2AtanDown ^ 2) 3 2 q11EdgeS004G021082E2AtanH4 q11EdgeS004G021082E2AtanH3 q11EdgeS004G021082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ef159acb2c7fa463 : q11EdgeS004G021082E2AtanH2 = N3.frac (174207081769992570007575241394309693698675065372546046450871483603052139459) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G021082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082E2AtanH2_exact : hsum (-q11EdgeS004G021082E2AtanDown ^ 2) 2 4 = q11EdgeS004G021082E2AtanH2 := by
  have hBridge1 : q11EdgeS004G021082E2AtanDown = N3.frac (83114413543) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (83114413543 : Int) * (83114413543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6908005738596821812849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082E2AtanDown * q11EdgeS004G021082E2AtanDown) = N3.frac (6908005738596821812849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082E2AtanDown ^ 2) = (q11EdgeS004G021082E2AtanDown * q11EdgeS004G021082E2AtanDown) := pow_two q11EdgeS004G021082E2AtanDown
  have hBridge8 : (q11EdgeS004G021082E2AtanDown ^ 2) = N3.frac (6908005738596821812849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082E2AtanDown ^ 2)) = N3.frac (-6908005738596821812849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6908005738596821812849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082E2AtanH2 = N3.frac (174207081769992570007575241394309693698675065372546046450871483603052139459) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ef159acb2c7fa463
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082E2AtanH3 = N3.frac (144048620969529760766140003910261685899357348985439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6d96785dbc4091ce
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6908005738596821812849 : Int) * (144048620969529760766140003910261685899357348985439 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-142155528613495724234242235847847873649168083628046080633506064983443673 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082E2AtanDown ^ 2)) * q11EdgeS004G021082E2AtanH3) = N3.frac (-142155528613495724234242235847847873649168083628046080633506064983443673) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-142155528613495724234242235847847873649168083628046080633506064983443673 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174207081769992570007575241394309693698675065372546046450871483603052139459 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G021082E2AtanDown ^ 2)) * q11EdgeS004G021082E2AtanH3)) = N3.frac (174207081769992570007575241394309693698675065372546046450871483603052139459) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174207081769992570007575241394309693698675065372546046450871483603052139459 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174207081769992570007575241394309693698675065372546046450871483603052139459 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G021082E2AtanDown ^ 2)) * q11EdgeS004G021082E2AtanH3)) = q11EdgeS004G021082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082E2AtanDown ^ 2) 2 3 q11EdgeS004G021082E2AtanH3 q11EdgeS004G021082E2AtanH2 q11EdgeS004G021082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_64f269b078acdce6 : q11EdgeS004G021082E2AtanH1 = N3.frac (351234437406378849138995784101676290823595055696430456680244994029838260778849850781865355998426349) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G021082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082E2AtanH1_exact : hsum (-q11EdgeS004G021082E2AtanDown ^ 2) 1 5 = q11EdgeS004G021082E2AtanH1 := by
  have hBridge1 : q11EdgeS004G021082E2AtanDown = N3.frac (83114413543) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (83114413543 : Int) * (83114413543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6908005738596821812849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082E2AtanDown * q11EdgeS004G021082E2AtanDown) = N3.frac (6908005738596821812849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082E2AtanDown ^ 2) = (q11EdgeS004G021082E2AtanDown * q11EdgeS004G021082E2AtanDown) := pow_two q11EdgeS004G021082E2AtanDown
  have hBridge8 : (q11EdgeS004G021082E2AtanDown ^ 2) = N3.frac (6908005738596821812849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082E2AtanDown ^ 2)) = N3.frac (-6908005738596821812849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6908005738596821812849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082E2AtanH1 = N3.frac (351234437406378849138995784101676290823595055696430456680244994029838260778849850781865355998426349) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_64f269b078acdce6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082E2AtanH2 = N3.frac (174207081769992570007575241394309693698675065372546046450871483603052139459) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ef159acb2c7fa463
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-6908005738596821812849 : Int) * (174207081769992570007575241394309693698675065372546046450871483603052139459 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-1203423520571314456182797416299808085851190492417250361016871260827993974955839971923388346108691 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082E2AtanDown ^ 2)) * q11EdgeS004G021082E2AtanH2) = N3.frac (-1203423520571314456182797416299808085851190492417250361016871260827993974955839971923388346108691) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-1203423520571314456182797416299808085851190492417250361016871260827993974955839971923388346108691 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351234437406378849138995784101676290823595055696430456680244994029838260778849850781865355998426349 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G021082E2AtanDown ^ 2)) * q11EdgeS004G021082E2AtanH2)) = N3.frac (351234437406378849138995784101676290823595055696430456680244994029838260778849850781865355998426349) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351234437406378849138995784101676290823595055696430456680244994029838260778849850781865355998426349 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351234437406378849138995784101676290823595055696430456680244994029838260778849850781865355998426349 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G021082E2AtanDown ^ 2)) * q11EdgeS004G021082E2AtanH2)) = q11EdgeS004G021082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082E2AtanDown ^ 2) 1 4 q11EdgeS004G021082E2AtanH2 q11EdgeS004G021082E2AtanH1 q11EdgeS004G021082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_378cecd27ed14674 : q11EdgeS004G021082E2AtanH0 = N3.frac (1275787360143823660578358097262899063054129485403097167525907071888242513670001810970636585825466878601088869994508620862819) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G021082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082E2AtanH0_exact : hsum (-q11EdgeS004G021082E2AtanDown ^ 2) 0 6 = q11EdgeS004G021082E2AtanH0 := by
  have hBridge1 : q11EdgeS004G021082E2AtanDown = N3.frac (83114413543) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (83114413543 : Int) * (83114413543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6908005738596821812849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G021082E2AtanDown * q11EdgeS004G021082E2AtanDown) = N3.frac (6908005738596821812849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G021082E2AtanDown ^ 2) = (q11EdgeS004G021082E2AtanDown * q11EdgeS004G021082E2AtanDown) := pow_two q11EdgeS004G021082E2AtanDown
  have hBridge8 : (q11EdgeS004G021082E2AtanDown ^ 2) = N3.frac (6908005738596821812849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G021082E2AtanDown ^ 2)) = N3.frac (-6908005738596821812849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6908005738596821812849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G021082E2AtanH0 = N3.frac (1275787360143823660578358097262899063054129485403097167525907071888242513670001810970636585825466878601088869994508620862819) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_378cecd27ed14674
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G021082E2AtanH1 = N3.frac (351234437406378849138995784101676290823595055696430456680244994029838260778849850781865355998426349) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_64f269b078acdce6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-6908005738596821812849 : Int) * (351234437406378849138995784101676290823595055696430456680244994029838260778849850781865355998426349 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-2426329509196091301321892878591814739074882047368471325269309599378059228334580371037864048201347959683200132001388358301 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G021082E2AtanDown ^ 2)) * q11EdgeS004G021082E2AtanH1) = N3.frac (-2426329509196091301321892878591814739074882047368471325269309599378059228334580371037864048201347959683200132001388358301) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-2426329509196091301321892878591814739074882047368471325269309599378059228334580371037864048201347959683200132001388358301 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1275787360143823660578358097262899063054129485403097167525907071888242513670001810970636585825466878601088869994508620862819 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G021082E2AtanDown ^ 2)) * q11EdgeS004G021082E2AtanH1)) = N3.frac (1275787360143823660578358097262899063054129485403097167525907071888242513670001810970636585825466878601088869994508620862819) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1275787360143823660578358097262899063054129485403097167525907071888242513670001810970636585825466878601088869994508620862819 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1275787360143823660578358097262899063054129485403097167525907071888242513670001810970636585825466878601088869994508620862819 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G021082E2AtanDown ^ 2)) * q11EdgeS004G021082E2AtanH1)) = q11EdgeS004G021082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G021082E2AtanDown ^ 2) 0 5 q11EdgeS004G021082E2AtanH1 q11EdgeS004G021082E2AtanH0 q11EdgeS004G021082E2AtanH1_exact hBridge33
theorem q11EdgeS004G021082E2AtanP0_exact : (q11EdgeS004G021082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G021082E2AtanP0 := by
  have hBridge1 : q11EdgeS004G021082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G021082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3d49fa6dda7b3b66 : q11EdgeS004G021082E2AtanP1 = N3.frac (6908005738596821812849) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G021082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082E2AtanP1_exact : (q11EdgeS004G021082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G021082E2AtanP1 := by
  have hBridge1 : q11EdgeS004G021082E2AtanP1 = N3.frac (6908005738596821812849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3d49fa6dda7b3b66
  have hBridge2 : q11EdgeS004G021082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G021082E2AtanDown = N3.frac (83114413543) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (83114413543 : Int) * (83114413543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6908005738596821812849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082E2AtanDown * q11EdgeS004G021082E2AtanDown) = N3.frac (6908005738596821812849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082E2AtanDown ^ 2) = (q11EdgeS004G021082E2AtanDown * q11EdgeS004G021082E2AtanDown) := pow_two q11EdgeS004G021082E2AtanDown
  have hBridge10 : (q11EdgeS004G021082E2AtanDown ^ 2) = N3.frac (6908005738596821812849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6908005738596821812849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6908005738596821812849 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082E2AtanP0 * (q11EdgeS004G021082E2AtanDown ^ 2)) = N3.frac (6908005738596821812849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6908005738596821812849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6908005738596821812849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082E2AtanP0 * (q11EdgeS004G021082E2AtanDown ^ 2)) = q11EdgeS004G021082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082E2AtanDown ^ 2) 0 q11EdgeS004G021082E2AtanP0 q11EdgeS004G021082E2AtanP1 q11EdgeS004G021082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4dba7d4a37fd56c7 : q11EdgeS004G021082E2AtanP2 = N3.frac (47720543284486621659805104531416366781496801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G021082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082E2AtanP2_exact : (q11EdgeS004G021082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G021082E2AtanP2 := by
  have hBridge1 : q11EdgeS004G021082E2AtanP2 = N3.frac (47720543284486621659805104531416366781496801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4dba7d4a37fd56c7
  have hBridge2 : q11EdgeS004G021082E2AtanP1 = N3.frac (6908005738596821812849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3d49fa6dda7b3b66
  have hBridge3 : q11EdgeS004G021082E2AtanDown = N3.frac (83114413543) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (83114413543 : Int) * (83114413543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6908005738596821812849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082E2AtanDown * q11EdgeS004G021082E2AtanDown) = N3.frac (6908005738596821812849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082E2AtanDown ^ 2) = (q11EdgeS004G021082E2AtanDown * q11EdgeS004G021082E2AtanDown) := pow_two q11EdgeS004G021082E2AtanDown
  have hBridge10 : (q11EdgeS004G021082E2AtanDown ^ 2) = N3.frac (6908005738596821812849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6908005738596821812849 : Int) * (6908005738596821812849 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (47720543284486621659805104531416366781496801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082E2AtanP1 * (q11EdgeS004G021082E2AtanDown ^ 2)) = N3.frac (47720543284486621659805104531416366781496801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47720543284486621659805104531416366781496801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (47720543284486621659805104531416366781496801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082E2AtanP1 * (q11EdgeS004G021082E2AtanDown ^ 2)) = q11EdgeS004G021082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082E2AtanDown ^ 2) 1 q11EdgeS004G021082E2AtanP1 q11EdgeS004G021082E2AtanP2 q11EdgeS004G021082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e298f24606e7e683 : q11EdgeS004G021082E2AtanP3 = N3.frac (329653786858191609963355224342006534836156354232806162242514196049) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G021082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082E2AtanP3_exact : (q11EdgeS004G021082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G021082E2AtanP3 := by
  have hBridge1 : q11EdgeS004G021082E2AtanP3 = N3.frac (329653786858191609963355224342006534836156354232806162242514196049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e298f24606e7e683
  have hBridge2 : q11EdgeS004G021082E2AtanP2 = N3.frac (47720543284486621659805104531416366781496801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4dba7d4a37fd56c7
  have hBridge3 : q11EdgeS004G021082E2AtanDown = N3.frac (83114413543) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (83114413543 : Int) * (83114413543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6908005738596821812849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082E2AtanDown * q11EdgeS004G021082E2AtanDown) = N3.frac (6908005738596821812849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082E2AtanDown ^ 2) = (q11EdgeS004G021082E2AtanDown * q11EdgeS004G021082E2AtanDown) := pow_two q11EdgeS004G021082E2AtanDown
  have hBridge10 : (q11EdgeS004G021082E2AtanDown ^ 2) = N3.frac (6908005738596821812849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47720543284486621659805104531416366781496801 : Int) * (6908005738596821812849 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (329653786858191609963355224342006534836156354232806162242514196049 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082E2AtanP2 * (q11EdgeS004G021082E2AtanDown ^ 2)) = N3.frac (329653786858191609963355224342006534836156354232806162242514196049) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (329653786858191609963355224342006534836156354232806162242514196049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (329653786858191609963355224342006534836156354232806162242514196049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082E2AtanP2 * (q11EdgeS004G021082E2AtanDown ^ 2)) = q11EdgeS004G021082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082E2AtanDown ^ 2) 2 q11EdgeS004G021082E2AtanP2 q11EdgeS004G021082E2AtanP3 q11EdgeS004G021082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1255dfaa57fdca2c : q11EdgeS004G021082E2AtanP4 = N3.frac (2277250251366561204615559628230990012532016418208505063137481002190944666827581973233601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G021082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082E2AtanP4_exact : (q11EdgeS004G021082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G021082E2AtanP4 := by
  have hBridge1 : q11EdgeS004G021082E2AtanP4 = N3.frac (2277250251366561204615559628230990012532016418208505063137481002190944666827581973233601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1255dfaa57fdca2c
  have hBridge2 : q11EdgeS004G021082E2AtanP3 = N3.frac (329653786858191609963355224342006534836156354232806162242514196049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e298f24606e7e683
  have hBridge3 : q11EdgeS004G021082E2AtanDown = N3.frac (83114413543) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (83114413543 : Int) * (83114413543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6908005738596821812849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082E2AtanDown * q11EdgeS004G021082E2AtanDown) = N3.frac (6908005738596821812849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082E2AtanDown ^ 2) = (q11EdgeS004G021082E2AtanDown * q11EdgeS004G021082E2AtanDown) := pow_two q11EdgeS004G021082E2AtanDown
  have hBridge10 : (q11EdgeS004G021082E2AtanDown ^ 2) = N3.frac (6908005738596821812849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (329653786858191609963355224342006534836156354232806162242514196049 : Int) * (6908005738596821812849 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2277250251366561204615559628230990012532016418208505063137481002190944666827581973233601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082E2AtanP3 * (q11EdgeS004G021082E2AtanDown ^ 2)) = N3.frac (2277250251366561204615559628230990012532016418208505063137481002190944666827581973233601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2277250251366561204615559628230990012532016418208505063137481002190944666827581973233601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2277250251366561204615559628230990012532016418208505063137481002190944666827581973233601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082E2AtanP3 * (q11EdgeS004G021082E2AtanDown ^ 2)) = q11EdgeS004G021082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082E2AtanDown ^ 2) 3 q11EdgeS004G021082E2AtanP3 q11EdgeS004G021082E2AtanP4 q11EdgeS004G021082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7212325088db84cd : q11EdgeS004G021082E2AtanP5 = N3.frac (15731257804661259766143909993658597319425337263895931923924402770652942945532331464670963909382968343380339249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G021082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082E2AtanP5_exact : (q11EdgeS004G021082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G021082E2AtanP5 := by
  have hBridge1 : q11EdgeS004G021082E2AtanP5 = N3.frac (15731257804661259766143909993658597319425337263895931923924402770652942945532331464670963909382968343380339249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7212325088db84cd
  have hBridge2 : q11EdgeS004G021082E2AtanP4 = N3.frac (2277250251366561204615559628230990012532016418208505063137481002190944666827581973233601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1255dfaa57fdca2c
  have hBridge3 : q11EdgeS004G021082E2AtanDown = N3.frac (83114413543) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (83114413543 : Int) * (83114413543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6908005738596821812849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082E2AtanDown * q11EdgeS004G021082E2AtanDown) = N3.frac (6908005738596821812849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082E2AtanDown ^ 2) = (q11EdgeS004G021082E2AtanDown * q11EdgeS004G021082E2AtanDown) := pow_two q11EdgeS004G021082E2AtanDown
  have hBridge10 : (q11EdgeS004G021082E2AtanDown ^ 2) = N3.frac (6908005738596821812849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2277250251366561204615559628230990012532016418208505063137481002190944666827581973233601 : Int) * (6908005738596821812849 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (15731257804661259766143909993658597319425337263895931923924402770652942945532331464670963909382968343380339249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082E2AtanP4 * (q11EdgeS004G021082E2AtanDown ^ 2)) = N3.frac (15731257804661259766143909993658597319425337263895931923924402770652942945532331464670963909382968343380339249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15731257804661259766143909993658597319425337263895931923924402770652942945532331464670963909382968343380339249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (15731257804661259766143909993658597319425337263895931923924402770652942945532331464670963909382968343380339249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082E2AtanP4 * (q11EdgeS004G021082E2AtanDown ^ 2)) = q11EdgeS004G021082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082E2AtanDown ^ 2) 4 q11EdgeS004G021082E2AtanP4 q11EdgeS004G021082E2AtanP5 q11EdgeS004G021082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6ccbe0305edad57a : q11EdgeS004G021082E2AtanP6 = N3.frac (108671619189946023412203581345939248052258060827752239674068757425206482290334695006634534898094945433233933176179643161292807210401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G021082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082E2AtanP6_exact : (q11EdgeS004G021082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G021082E2AtanP6 := by
  have hBridge1 : q11EdgeS004G021082E2AtanP6 = N3.frac (108671619189946023412203581345939248052258060827752239674068757425206482290334695006634534898094945433233933176179643161292807210401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6ccbe0305edad57a
  have hBridge2 : q11EdgeS004G021082E2AtanP5 = N3.frac (15731257804661259766143909993658597319425337263895931923924402770652942945532331464670963909382968343380339249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7212325088db84cd
  have hBridge3 : q11EdgeS004G021082E2AtanDown = N3.frac (83114413543) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (83114413543 : Int) * (83114413543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6908005738596821812849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G021082E2AtanDown * q11EdgeS004G021082E2AtanDown) = N3.frac (6908005738596821812849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G021082E2AtanDown ^ 2) = (q11EdgeS004G021082E2AtanDown * q11EdgeS004G021082E2AtanDown) := pow_two q11EdgeS004G021082E2AtanDown
  have hBridge10 : (q11EdgeS004G021082E2AtanDown ^ 2) = N3.frac (6908005738596821812849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15731257804661259766143909993658597319425337263895931923924402770652942945532331464670963909382968343380339249 : Int) * (6908005738596821812849 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (108671619189946023412203581345939248052258060827752239674068757425206482290334695006634534898094945433233933176179643161292807210401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G021082E2AtanP5 * (q11EdgeS004G021082E2AtanDown ^ 2)) = N3.frac (108671619189946023412203581345939248052258060827752239674068757425206482290334695006634534898094945433233933176179643161292807210401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (108671619189946023412203581345939248052258060827752239674068757425206482290334695006634534898094945433233933176179643161292807210401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (108671619189946023412203581345939248052258060827752239674068757425206482290334695006634534898094945433233933176179643161292807210401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G021082E2AtanP5 * (q11EdgeS004G021082E2AtanDown ^ 2)) = q11EdgeS004G021082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G021082E2AtanDown ^ 2) 5 q11EdgeS004G021082E2AtanP5 q11EdgeS004G021082E2AtanP6 q11EdgeS004G021082E2AtanP5_exact hBridge19
def q11EdgeS004G021082E2AtanSeries : QI := ⟨((1666470558245422739115620073305743403073751102240732229187421800984904096950066933849992887667036548876740475151999145793995793329481386492224422507924452214711 : Rat) / (6435 * 2 ^ 520)), ((1666470558265520132893022246497257134193398890533078764370876057458736792837471875205124710184307054227817609857783671761935731715928774419327349298386041632841 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS004G021082E2AtanShifted : QI := ⟨((1666470558245422739115620073305743403073751102240732229187421800984904096950066933849992887667036548876740475151999145793995793329481386492224422507924452214711 : Rat) / (6435 * 2 ^ 520)), ((1666470558265520132893022246497257134193398890533078764370876057458736792837471875205124710184307054227817609857783671761935731715928774419327349298386041632841 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS004G021082E2AtanPositive : QI := ⟨((1666470558245422739115620073305743403073751102240732229187421800984904096950066933849992887667036548876740475151999145793995793329481386492224422507924452214711 : Rat) / (6435 * 2 ^ 520)), ((1666470558265520132893022246497257134193398890533078764370876057458736792837471875205124710184307054227817609857783671761935731715928774419327349298386041632841 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS004G021082E2AtanValue : QI := ⟨((10369580523 : Rat) / 137438953472), ((41478322093 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_2a60dd1c70640769 : q11EdgeS004G021082E2AtanSeries.lo = N3.frac (1666470558245422739115620073305743403073751102240732229187421800984904096950066933849992887667036548876740475151999145793995793329481386492224422507924452214711) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c72eec19d739d2e1 : q11EdgeS004G021082E2AtanSeries.hi = N3.frac (1666470558265520132893022246497257134193398890533078764370876057458736792837471875205124710184307054227817609857783671761935731715928774419327349298386041632841) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082E2AtanSeries_exact : atser q11EdgeS004G021082E2AtanRatio = q11EdgeS004G021082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G021082E2AtanRatio q11EdgeS004G021082E2AtanDown q11EdgeS004G021082E2AtanUp q11EdgeS004G021082E2AtanH0 q11EdgeS004G021082E2AtanP6 q11EdgeS004G021082E2AtanSeries
    q11EdgeS004G021082E2AtanDown_exact q11EdgeS004G021082E2AtanUp_exact q11EdgeS004G021082E2AtanH0_exact q11EdgeS004G021082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082E2AtanDown = N3.frac (83114413543) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G021082E2AtanUp = N3.frac (10389301693) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G021082E2AtanH0 = N3.frac (1275787360143823660578358097262899063054129485403097167525907071888242513670001810970636585825466878601088869994508620862819) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_378cecd27ed14674
  have hBridge7 : q11EdgeS004G021082E2AtanP6 = N3.frac (108671619189946023412203581345939248052258060827752239674068757425206482290334695006634534898094945433233933176179643161292807210401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6ccbe0305edad57a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (83114413543 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83114413543 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G021082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (83114413543 : Int) * (1275787360143823660578358097262899063054129485403097167525907071888242513670001810970636585825466878601088869994508620862819 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (106036318243926035682577721451851209117748150643662800034760190539107618160642361150572403424263466169100277670818153653470935838757717 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G021082E2AtanDown * q11EdgeS004G021082E2AtanH0) = N3.frac (106036318243926035682577721451851209117748150643662800034760190539107618160642361150572403424263466169100277670818153653470935838757717) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (83114413543 : Int) * (108671619189946023412203581345939248052258060827752239674068757425206482290334695006634534898094945433233933176179643161292807210401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (9032177897740588457730248412892035206369833742593048539415002238054763461243183632662199862185728657615824417865422338565862228996640924860743 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G021082E2AtanDown * q11EdgeS004G021082E2AtanP6) = N3.frac (9032177897740588457730248412892035206369833742593048539415002238054763461243183632662199862185728657615824417865422338565862228996640924860743) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (9032177897740588457730248412892035206369833742593048539415002238054763461243183632662199862185728657615824417865422338565862228996640924860743 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (9032177897740588457730248412892035206369833742593048539415002238054763461243183632662199862185728657615824417865422338565862228996640924860743 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G021082E2AtanDown * q11EdgeS004G021082E2AtanP6) / (13 : Rat)) = N3.frac (9032177897740588457730248412892035206369833742593048539415002238054763461243183632662199862185728657615824417865422338565862228996640924860743) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((106036318243926035682577721451851209117748150643662800034760190539107618160642361150572403424263466169100277670818153653470935838757717 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (9032177897740588457730248412892035206369833742593048539415002238054763461243183632662199862185728657615824417865422338565862228996640924860743 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1666470558245422739115620073305743403073751102240732229187421800984904096950066933849992887667036548876740475151999145793995793329481386492224422507924452214711 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G021082E2AtanDown * q11EdgeS004G021082E2AtanH0) - ((q11EdgeS004G021082E2AtanDown * q11EdgeS004G021082E2AtanP6) / (13 : Rat))) = N3.frac (1666470558245422739115620073305743403073751102240732229187421800984904096950066933849992887667036548876740475151999145793995793329481386492224422507924452214711) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((106036318243926035682577721451851209117748150643662800034760190539107618160642361150572403424263466169100277670818153653470935838757717 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (9032177897740588457730248412892035206369833742593048539415002238054763461243183632662199862185728657615824417865422338565862228996640924860743 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1666470558245431680971738836488316556019679865355586535322826968102958117802282608065819518418832884454604039023370185460169480097596566695831129182440064350281 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G021082E2AtanDown * q11EdgeS004G021082E2AtanH0) + ((q11EdgeS004G021082E2AtanDown * q11EdgeS004G021082E2AtanP6) / (13 : Rat))) = N3.frac (1666470558245431680971738836488316556019679865355586535322826968102958117802282608065819518418832884454604039023370185460169480097596566695831129182440064350281) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10389301693 : Int) * 1099511627776 - (83114413543 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G021082E2AtanUp - q11EdgeS004G021082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((1666470558245431680971738836488316556019679865355586535322826968102958117802282608065819518418832884454604039023370185460169480097596566695831129182440064350281 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1666470558265520132893022246497257134193398890533078764370876057458736792837471875205124710184307054227817609857783671761935731715928774419327349298386041632841 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G021082E2AtanDown * q11EdgeS004G021082E2AtanH0) + ((q11EdgeS004G021082E2AtanDown * q11EdgeS004G021082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G021082E2AtanUp - q11EdgeS004G021082E2AtanDown)) = N3.frac (1666470558265520132893022246497257134193398890533078764370876057458736792837471875205124710184307054227817609857783671761935731715928774419327349298386041632841) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G021082E2AtanSeries.lo = N3.frac (1666470558245422739115620073305743403073751102240732229187421800984904096950066933849992887667036548876740475151999145793995793329481386492224422507924452214711) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a60dd1c70640769
  have hBridge52 : q11EdgeS004G021082E2AtanSeries.hi = N3.frac (1666470558265520132893022246497257134193398890533078764370876057458736792837471875205124710184307054227817609857783671761935731715928774419327349298386041632841) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c72eec19d739d2e1
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (1666470558245422739115620073305743403073751102240732229187421800984904096950066933849992887667036548876740475151999145793995793329481386492224422507924452214711 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1666470558245422739115620073305743403073751102240732229187421800984904096950066933849992887667036548876740475151999145793995793329481386492224422507924452214711 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G021082E2AtanDown * q11EdgeS004G021082E2AtanH0) - ((q11EdgeS004G021082E2AtanDown * q11EdgeS004G021082E2AtanP6) / (13 : Rat))) = q11EdgeS004G021082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (1666470558265520132893022246497257134193398890533078764370876057458736792837471875205124710184307054227817609857783671761935731715928774419327349298386041632841 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1666470558265520132893022246497257134193398890533078764370876057458736792837471875205124710184307054227817609857783671761935731715928774419327349298386041632841 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G021082E2AtanDown * q11EdgeS004G021082E2AtanH0) + ((q11EdgeS004G021082E2AtanDown * q11EdgeS004G021082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G021082E2AtanUp - q11EdgeS004G021082E2AtanDown)) = q11EdgeS004G021082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_87340aa6be96c58f : q11EdgeS004G021082E2AtanShifted.lo = N3.frac (1666470558245422739115620073305743403073751102240732229187421800984904096950066933849992887667036548876740475151999145793995793329481386492224422507924452214711) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e621760873890db5 : q11EdgeS004G021082E2AtanShifted.hi = N3.frac (1666470558265520132893022246497257134193398890533078764370876057458736792837471875205124710184307054227817609857783671761935731715928774419327349298386041632841) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082E2AtanShifted_exact : atanS q11EdgeS004G021082E2AtanReduced = q11EdgeS004G021082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G021082E2AtanReduced q11EdgeS004G021082E2AtanRatio q11EdgeS004G021082E2AtanIndex q11EdgeS004G021082E2AtanSeries q11EdgeS004G021082E2AtanShifted
    q11EdgeS004G021082E2AtanIndex_exact q11EdgeS004G021082E2AtanRatio_exact q11EdgeS004G021082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082E2AtanSeries.lo = N3.frac (1666470558245422739115620073305743403073751102240732229187421800984904096950066933849992887667036548876740475151999145793995793329481386492224422507924452214711) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a60dd1c70640769
  have hBridge5 : q11EdgeS004G021082E2AtanSeries.hi = N3.frac (1666470558265520132893022246497257134193398890533078764370876057458736792837471875205124710184307054227817609857783671761935731715928774419327349298386041632841) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c72eec19d739d2e1
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1666470558245422739115620073305743403073751102240732229187421800984904096950066933849992887667036548876740475151999145793995793329481386492224422507924452214711 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1666470558245422739115620073305743403073751102240732229187421800984904096950066933849992887667036548876740475151999145793995793329481386492224422507924452214711 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G021082E2AtanSeries.lo) = N3.frac (1666470558245422739115620073305743403073751102240732229187421800984904096950066933849992887667036548876740475151999145793995793329481386492224422507924452214711) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1666470558265520132893022246497257134193398890533078764370876057458736792837471875205124710184307054227817609857783671761935731715928774419327349298386041632841 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1666470558265520132893022246497257134193398890533078764370876057458736792837471875205124710184307054227817609857783671761935731715928774419327349298386041632841 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G021082E2AtanSeries.hi) = N3.frac (1666470558265520132893022246497257134193398890533078764370876057458736792837471875205124710184307054227817609857783671761935731715928774419327349298386041632841) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G021082E2AtanShifted.lo = N3.frac (1666470558245422739115620073305743403073751102240732229187421800984904096950066933849992887667036548876740475151999145793995793329481386492224422507924452214711) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_87340aa6be96c58f
  have hBridge17 : q11EdgeS004G021082E2AtanShifted.hi = N3.frac (1666470558265520132893022246497257134193398890533078764370876057458736792837471875205124710184307054227817609857783671761935731715928774419327349298386041632841) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e621760873890db5
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (1666470558245422739115620073305743403073751102240732229187421800984904096950066933849992887667036548876740475151999145793995793329481386492224422507924452214711 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1666470558245422739115620073305743403073751102240732229187421800984904096950066933849992887667036548876740475151999145793995793329481386492224422507924452214711 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G021082E2AtanSeries.lo) = q11EdgeS004G021082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (1666470558265520132893022246497257134193398890533078764370876057458736792837471875205124710184307054227817609857783671761935731715928774419327349298386041632841 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1666470558265520132893022246497257134193398890533078764370876057458736792837471875205124710184307054227817609857783671761935731715928774419327349298386041632841 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G021082E2AtanSeries.hi) = q11EdgeS004G021082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G021082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_17bd07310ceedb0c : q11EdgeS004G021082E2AtanPositive.lo = N3.frac (1666470558245422739115620073305743403073751102240732229187421800984904096950066933849992887667036548876740475151999145793995793329481386492224422507924452214711) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_134dc0fe40e1c753 : q11EdgeS004G021082E2AtanPositive.hi = N3.frac (1666470558265520132893022246497257134193398890533078764370876057458736792837471875205124710184307054227817609857783671761935731715928774419327349298386041632841) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G021082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G021082E2AtanPositive_exact : atanP q11EdgeS004G021082E2AtanMagnitude = q11EdgeS004G021082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G021082E2AtanMagnitude q11EdgeS004G021082E2AtanReduced q11EdgeS004G021082E2AtanShifted q11EdgeS004G021082E2AtanPositive
    q11EdgeS004G021082E2AtanReduced_exact q11EdgeS004G021082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082E2AtanMagnitude = N3.frac (85764032187168142289) (1134563147525000000000) := rfl
  have hInt5 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (85764032187168142289 : Int) * 1 ≤ (1 : Int) * 1134563147525000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1048799115337831857711 rfl
  have hBridge8 : q11EdgeS004G021082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G021082E2AtanShifted.lo = N3.frac (1666470558245422739115620073305743403073751102240732229187421800984904096950066933849992887667036548876740475151999145793995793329481386492224422507924452214711) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_87340aa6be96c58f
  have hBridge10 : q11EdgeS004G021082E2AtanShifted.hi = N3.frac (1666470558265520132893022246497257134193398890533078764370876057458736792837471875205124710184307054227817609857783671761935731715928774419327349298386041632841) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e621760873890db5
  have hBridge11 : q11EdgeS004G021082E2AtanPositive.lo = N3.frac (1666470558245422739115620073305743403073751102240732229187421800984904096950066933849992887667036548876740475151999145793995793329481386492224422507924452214711) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17bd07310ceedb0c
  have hBridge12 : q11EdgeS004G021082E2AtanPositive.hi = N3.frac (1666470558265520132893022246497257134193398890533078764370876057458736792837471875205124710184307054227817609857783671761935731715928774419327349298386041632841) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_134dc0fe40e1c753
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt15 : (1666470558245422739115620073305743403073751102240732229187421800984904096950066933849992887667036548876740475151999145793995793329481386492224422507924452214711 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1666470558245422739115620073305743403073751102240732229187421800984904096950066933849992887667036548876740475151999145793995793329481386492224422507924452214711 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G021082E2AtanShifted.lo = q11EdgeS004G021082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (1666470558265520132893022246497257134193398890533078764370876057458736792837471875205124710184307054227817609857783671761935731715928774419327349298386041632841 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1666470558265520132893022246497257134193398890533078764370876057458736792837471875205124710184307054227817609857783671761935731715928774419327349298386041632841 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G021082E2AtanShifted.hi = q11EdgeS004G021082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G021082E2AtanValue_exact : atanI q11EdgeS004G021082E2AtanArgument = q11EdgeS004G021082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G021082E2AtanArgument q11EdgeS004G021082E2AtanMagnitude q11EdgeS004G021082E2AtanPositive q11EdgeS004G021082E2AtanValue
    q11EdgeS004G021082E2AtanMagnitude_exact q11EdgeS004G021082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082E2AtanArgument = N3.frac (85764032187168142289) (1134563147525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1134563147525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134563147524999999999 rfl
  have hInt7 : (0 : Int) * 1134563147525000000000 ≤ (85764032187168142289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85764032187168142289 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G021082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G021082E2AtanPositive.lo = N3.frac (1666470558245422739115620073305743403073751102240732229187421800984904096950066933849992887667036548876740475151999145793995793329481386492224422507924452214711) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17bd07310ceedb0c
  have hBridge10 : q11EdgeS004G021082E2AtanPositive.hi = N3.frac (1666470558265520132893022246497257134193398890533078764370876057458736792837471875205124710184307054227817609857783671761935731715928774419327349298386041632841) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_134dc0fe40e1c753
  have hInt11 : 0 < ((6435 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (82956644184 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) ≤ (1666470558245422739115620073305743403073751102240732229187421800984904096950066933849992887667036548876740475151999145793995793329481386492224422507924452214711 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4534076310410252006646901471706599700249459898820950987780918309501176521141869285639036687289959416381604700905643796046718907007781783574878672704139423645696 rfl
  have hInt13 : (1666470558245422739115620073305743403073751102240732229187421800984904096950066933849992887667036548876740475151999145793995793329481386492224422507924452214711 : Int) * 1099511627776 < ((82956644184 : Int)+1) * ((6435 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17553410161059984751307364349337782976314948179390134166945767870428308671440089062065298956538270614257846180996445864687721089381306517892078263322523272740863 rfl
  have hBridge14 : (rdn q11EdgeS004G021082E2AtanPositive.lo) = N3.frac (82956644184) 1099511627776 := root129_rdn_cert (82956644184 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((6435 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt16 : ((82956644186 : Int)-1) * ((6435 * 2 ^ 520 : Nat) : Int) < (1666470558265520132893022246497257134193398890533078764370876057458736792837471875205124710184307054227817609857783671761935731715928774419327349298386041632841 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4543907985186732099093767143481343744801226082843310151033805534222679214406720404956324254538668121033320809125737779996193348130962945382103188209769713238015 rfl
  have hInt17 : (1666470558265520132893022246497257134193398890533078764370876057458736792837471875205124710184307054227817609857783671761935731715928774419327349298386041632841 : Int) * 1099511627776 ≤ (82956644186 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17543578486283504658860498677563038931763181995367775003692880645706805978175237942748011389289561909606130072776351880738246648258125356084853747816892983148544 rfl
  have hBridge18 : (rup q11EdgeS004G021082E2AtanPositive.hi) = N3.frac (82956644186) 1099511627776 := root129_rup_cert (82956644186 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G021082E2AtanValue.lo = N3.frac (10369580523) (137438953472) := rfl
  have hBridge20 : q11EdgeS004G021082E2AtanValue.hi = N3.frac (41478322093) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (82956644184 : Int) * 137438953472 = (10369580523 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G021082E2AtanPositive.lo) = q11EdgeS004G021082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (82956644186 : Int) * 549755813888 = (41478322093 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G021082E2AtanPositive.hi) = q11EdgeS004G021082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G021082E2 : EV := ⟨⟨((-7884199163 : Rat) / 549755813888), ((-15768398323 : Rat) / 1099511627776)⟩, ⟨((-527679195161 : Rat) / 2199023255552), ((-527679195159 : Rat) / 2199023255552)⟩, ⟨((10369580523 : Rat) / 137438953472), ((41478322093 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G021082E2AtU_exact : edge q11EdgeS004G021082E2U q11EdgeS004G021082Y = q11EdgeS004G021082E2 := by
  refine q11Edge082_exact q11EdgeS004G021082E2U q11EdgeS004G021082Y q11EdgeS004G021082E2LogArgument q11EdgeS004G021082E2AtanArgument q11EdgeS004G021082E2LogValue q11EdgeS004G021082E2AtanValue q11EdgeS004G021082E2
    q11EdgeS004G021082E2LogArgument_exact q11EdgeS004G021082E2AtanArgument_exact q11EdgeS004G021082E2LogValue_exact q11EdgeS004G021082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G021082E2U = N3.frac (85764032187168142289) (1446370555210134805000) := rfl
  have hBridge5 : q11EdgeS004G021082Y = N3.frac (226912629505000000) (289274111042026961) := rfl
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
  have hInt17 : 0 < (1446370555210134805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1446370555210134804999 rfl
  have hInt18 : (0 : Int) * 1446370555210134805000 ≤ (85764032187168142289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85764032187168142289 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G021082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (289274111042026961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289274111042026960 rfl
  have hInt22 : (0 : Int) * 289274111042026961 ≤ (226912629505000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 226912629505000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G021082E2LogValue.lo = N3.frac (-527679195161) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G021082E2LogValue.hi = N3.frac (-527679195159) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-527679195161 : Int) * (2199023255552 : Int) = (-527679195161 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082E2LogValue.lo) = N3.frac (-527679195161) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-527679195159 : Int) * (2199023255552 : Int) = (-527679195159 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082E2LogValue.hi) = N3.frac (-527679195159) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G021082E2AtanValue.lo = N3.frac (10369580523) (137438953472) := rfl
  have hBridge37 : q11EdgeS004G021082E2AtanValue.hi = N3.frac (41478322093) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-527679195161 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2726702450713 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2726702450713) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3180602487052744394355884687360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (85764032187168142289 : Int) * (-2726702450713 : Int) * (3180602487052744394355884687360000 : Int) = (-233852996747779987090815793502057 : Int) * 1446370555210134805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082E2LogValue.lo) - (1 : Rat))) = N3.frac (-233852996747779987090815793502057) (3180602487052744394355884687360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (621211423252489139522633728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (226912629505000000 : Int) * (10369580523 : Int) * (621211423252489139522633728 : Int) = (36765449739652548923671875 : Int) * 289274111042026961 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS004G021082Y * q11EdgeS004G021082E2AtanValue.lo) = N3.frac (36765449739652548923671875) (621211423252489139522633728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3180602487052744394355884687360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (621211423252489139522633728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3180602487052744394355884687360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-233852996747779987090815793502057 : Int) * 621211423252489139522633728 + (36765449739652548923671875 : Int) * 3180602487052744394355884687360000) * (3180602487052744394355884687360000 : Int) = (-45613894080758936601615793502057 : Int) * 3180602487052744394355884687360000 * 621211423252489139522633728 := rfl
  have hBridge57 : ((q11EdgeS004G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082E2AtanValue.lo)) = N3.frac (-45613894080758936601615793502057) (3180602487052744394355884687360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-527679195159 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2726702450711 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2726702450711) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1446370555210134805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (4136024040380681917237821440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (85764032187168142289 : Int) * (-2726702450711 : Int) * (4136024040380681917237821440000 : Int) = (-304100125809633886900444027591 : Int) * 1446370555210134805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082E2LogValue.hi) - (1 : Rat))) = N3.frac (-304100125809633886900444027591) (4136024040380681917237821440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (289274111042026961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2484845693009956558090534912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (226912629505000000 : Int) * (41478322093 : Int) * (2484845693009956558090534912 : Int) = (147061798962155705530703125 : Int) * 289274111042026961 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G021082Y * q11EdgeS004G021082E2AtanValue.hi) = N3.frac (147061798962155705530703125) (2484845693009956558090534912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (4136024040380681917237821440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2484845693009956558090534912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3180602487052744394355884687360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-304100125809633886900444027591 : Int) * 2484845693009956558090534912 + (147061798962155705530703125 : Int) * 4136024040380681917237821440000) * (3180602487052744394355884687360000 : Int) = (-45613894076049155947141457217479 : Int) * 4136024040380681917237821440000 * 2484845693009956558090534912 := rfl
  have hBridge77 : ((q11EdgeS004G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082E2AtanValue.hi)) = N3.frac (-45613894076049155947141457217479) (3180602487052744394355884687360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3180602487052744394355884687360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-15768398326 : Int) * 3180602487052744394355884687360000 ≤ (-45613894080758936601615793502057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2576621797365849207219881685024768 rfl
  have hInt80 : (-45613894080758936601615793502057 : Int) * 1099511627776 < ((-15768398326 : Int)+1) * 3180602487052744394355884687360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 603980689686895187136003002335231 rfl
  have hBridge81 : (rdn ((q11EdgeS004G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082E2AtanValue.lo))) = N3.frac (-15768398326) 1099511627776 := root129_rdn_cert (-15768398326 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3180602487052744394355884687360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-15768398323 : Int)-1) * 3180602487052744394355884687360000 < (-45613894076049155947141457217479 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1393875417129352524381689055543295 rfl
  have hInt84 : (-45613894076049155947141457217479 : Int) * 1099511627776 ≤ (-15768398323 : Int) * 3180602487052744394355884687360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1786727069923391869974195631816704 rfl
  have hBridge85 : (rup ((q11EdgeS004G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082E2AtanValue.hi))) = N3.frac (-15768398323) 1099511627776 := root129_rup_cert (-15768398323 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G021082E2.g.lo = N3.frac (-7884199163) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-15768398326 : Int) * 549755813888 = (-7884199163 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082E2AtanValue.lo))) = q11EdgeS004G021082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G021082E2.g.hi = N3.frac (-15768398323) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-15768398323 : Int) * 1099511627776 = (-15768398323 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G021082Y * q11EdgeS004G021082E2AtanValue.hi))) = q11EdgeS004G021082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G021082E2.l.lo = N3.frac (-527679195161) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-527679195161 : Int) * 2199023255552 = (-527679195161 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082E2LogValue.lo) = q11EdgeS004G021082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G021082E2.l.hi = N3.frac (-527679195159) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-527679195159 : Int) * 2199023255552 = (-527679195159 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G021082E2LogValue.hi) = q11EdgeS004G021082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G021082E2.a.lo = N3.frac (10369580523) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (10369580523 : Int) * 137438953472 = (10369580523 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS004G021082E2AtanValue.lo = q11EdgeS004G021082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G021082E2.a.hi = N3.frac (41478322093) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (41478322093 : Int) * 549755813888 = (41478322093 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G021082E2AtanValue.hi = q11EdgeS004G021082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G021082E2_exact : edge (q11EdgeS004G021082X - 2) q11EdgeS004G021082Y = q11EdgeS004G021082E2 := by
  rw [q11EdgeS004G021082E2U_exact]
  exact q11EdgeS004G021082E2AtU_exact

end Li2Lean.P0.Q11Data
end
