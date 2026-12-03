/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G002.Coordinates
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
def q11EdgeS004G002082P08U : Rat := ((211338142942990690511 : Rat) / 214242149019432445000)
def q11EdgeS004G002082P08LogArgument : Rat := ((59601261397153102765914983514412585441121 : Rat) / 45899698416464698554626229918678025000000)
def q11EdgeS004G002082P08AtanArgument : Rat := ((211338142942990690511 : Rat) / 122218864070000000000)
theorem q11EdgeS004G002082P08U_exact : q11EdgeS004G002082X - pinnedEdge 8 = q11EdgeS004G002082P08U := by
  have hBridge1 : q11EdgeS004G002082X = N3.frac (479140829217281246761) (214242149019432445000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((479140829217281246761 : Int) * 32 - (40 : Int) * 214242149019432445000) * (214242149019432445000 : Int) = (211338142942990690511 : Int) * 214242149019432445000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G002082X - pinnedEdge 8) = N3.frac (211338142942990690511) (214242149019432445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G002082P08U = N3.frac (211338142942990690511) (214242149019432445000) := rfl
  have hInt9 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (211338142942990690511 : Int) * 214242149019432445000 = (211338142942990690511 : Int) * 214242149019432445000 := rfl
  have hBridge12 : (q11EdgeS004G002082X - pinnedEdge 8) = q11EdgeS004G002082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G002082P08LogArgument_exact : q11EdgeS004G002082P08U ^ 2 + q11EdgeS004G002082Y ^ 2 = q11EdgeS004G002082P08LogArgument := by
  have hBridge1 : q11EdgeS004G002082P08U = N3.frac (211338142942990690511) (214242149019432445000) := rfl
  have hInt2 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (211338142942990690511 : Int) * (211338142942990690511 : Int) * (45899698416464698554626229918678025000000 : Int) = (44663810662591965801014983514412585441121 : Int) * 214242149019432445000 * 214242149019432445000 := rfl
  have hBridge6 : (q11EdgeS004G002082P08U * q11EdgeS004G002082P08U) = N3.frac (44663810662591965801014983514412585441121) (45899698416464698554626229918678025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P08U ^ 2) = (q11EdgeS004G002082P08U * q11EdgeS004G002082P08U) := pow_two q11EdgeS004G002082P08U
  have hBridge8 : (q11EdgeS004G002082P08U ^ 2) = N3.frac (44663810662591965801014983514412585441121) (45899698416464698554626229918678025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082Y = N3.frac (24443772814000000) (42848429803886489) := rfl
  have hInt10 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1835987936658587942185049196747121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24443772814000000 : Int) * (24443772814000000 : Int) * (1835987936658587942185049196747121 : Int) = (597498029382445478596000000000000 : Int) * 42848429803886489 * 42848429803886489 := rfl
  have hBridge14 : (q11EdgeS004G002082Y * q11EdgeS004G002082Y) = N3.frac (597498029382445478596000000000000) (1835987936658587942185049196747121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G002082Y ^ 2) = (q11EdgeS004G002082Y * q11EdgeS004G002082Y) := pow_two q11EdgeS004G002082Y
  have hBridge16 : (q11EdgeS004G002082Y ^ 2) = N3.frac (597498029382445478596000000000000) (1835987936658587942185049196747121) := hBridge15.trans hBridge14
  have hInt17 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1835987936658587942185049196747121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((44663810662591965801014983514412585441121 : Int) * 1835987936658587942185049196747121 + (597498029382445478596000000000000 : Int) * 45899698416464698554626229918678025000000) * (45899698416464698554626229918678025000000 : Int) = (59601261397153102765914983514412585441121 : Int) * 45899698416464698554626229918678025000000 * 1835987936658587942185049196747121 := rfl
  have hBridge21 : ((q11EdgeS004G002082P08U ^ 2) + (q11EdgeS004G002082Y ^ 2)) = N3.frac (59601261397153102765914983514412585441121) (45899698416464698554626229918678025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G002082P08LogArgument = N3.frac (59601261397153102765914983514412585441121) (45899698416464698554626229918678025000000) := rfl
  have hInt23 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59601261397153102765914983514412585441121 : Int) * 45899698416464698554626229918678025000000 = (59601261397153102765914983514412585441121 : Int) * 45899698416464698554626229918678025000000 := rfl
  have hBridge26 : ((q11EdgeS004G002082P08U ^ 2) + (q11EdgeS004G002082Y ^ 2)) = q11EdgeS004G002082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G002082P08AtanArgument_exact : q11EdgeS004G002082P08U / q11EdgeS004G002082Y = q11EdgeS004G002082P08AtanArgument := by
  have hBridge1 : q11EdgeS004G002082P08U = N3.frac (211338142942990690511) (214242149019432445000) := rfl
  have hBridge2 : q11EdgeS004G002082Y = N3.frac (24443772814000000) (42848429803886489) := rfl
  have hInt3 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (24443772814000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (211338142942990690511 : Int) * 42848429803886489 * (122218864070000000000 : Int) = (211338142942990690511 : Int) * 214242149019432445000 * (24443772814000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G002082P08U / q11EdgeS004G002082Y) = N3.frac (211338142942990690511) (122218864070000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G002082P08AtanArgument = N3.frac (211338142942990690511) (122218864070000000000) := rfl
  have hInt10 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (211338142942990690511 : Int) * 122218864070000000000 = (211338142942990690511 : Int) * 122218864070000000000 := rfl
  have hBridge13 : (q11EdgeS004G002082P08U / q11EdgeS004G002082Y) = q11EdgeS004G002082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G002082P08LogK : Int := 0
def q11EdgeS004G002082P08LogDown : Rat := ((1427727897941 : Rat) / 1099511627776)
def q11EdgeS004G002082P08LogUp : Rat := ((713863948971 : Rat) / 549755813888)
def q11EdgeS004G002082P08LogY : Rat := ((328216270165 : Rat) / 2527239525717)
theorem q11EdgeS004G002082P08LogK_exact : logRed q11EdgeS004G002082P08LogArgument = q11EdgeS004G002082P08LogK := by
  have hBridge1 : q11EdgeS004G002082P08LogArgument = N3.frac (59601261397153102765914983514412585441121) (45899698416464698554626229918678025000000) := rfl
  have hInt2 : (45899698416464698554626229918678025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8890736879158423525257396737151683645281 : Int) * 59601261397153102765914983514412585441121 + (-11544719268960383313745351951829160507067 : Int) * 45899698416464698554626229918678025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G002082P08LogArgument.num = (59601261397153102765914983514412585441121 : Int) ∧ q11EdgeS004G002082P08LogArgument.den = (45899698416464698554626229918678025000000 : Nat) := N3.canonical hInt2 (8890736879158423525257396737151683645281) (-11544719268960383313745351951829160507067) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 59601261397153102765914983514412585441121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (59601261397153102765914983514412585441121 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 59601261397153102765914983514412585441121 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 45899698416464698554626229918678025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (45899698416464698554626229918678025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 45899698416464698554626229918678025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59601261397153102765914983514412585441121 : Int) * 1 * (45899698416464698554626229918678025000000 : Int) = (59601261397153102765914983514412585441121 : Int) * 45899698416464698554626229918678025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G002082P08LogArgument / pow2z (0 : Int)) = N3.frac (59601261397153102765914983514412585441121) (45899698416464698554626229918678025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (45899698416464698554626229918678025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45899698416464698554626229918678024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (59601261397153102765914983514412585441121 : Int) * 3 ≤ (4 : Int) * 45899698416464698554626229918678025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4795009474399485920759969131474343676637 rfl
  have hBridge42 : (q11EdgeS004G002082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (45899698416464698554626229918678025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45899698416464698554626229918678024999999 rfl
  have hInt45 : (2 : Int) * 45899698416464698554626229918678025000000 ≤ (59601261397153102765914983514412585441121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87004387358529911188492490705881706323363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G002082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 135 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G002082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G002082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 59601261397153102765914983514412585441121 : Int) - (Nat.log2 45899698416464698554626229918678025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G002082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS004G002082P08LogDown_exact : rdn (q11EdgeS004G002082P08LogArgument / pow2z q11EdgeS004G002082P08LogK) = q11EdgeS004G002082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G002082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G002082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G002082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P08LogArgument = N3.frac (59601261397153102765914983514412585441121) (45899698416464698554626229918678025000000) := rfl
  have hInt10 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59601261397153102765914983514412585441121 : Int) * 1 * (45899698416464698554626229918678025000000 : Int) = (59601261397153102765914983514412585441121 : Int) * 45899698416464698554626229918678025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P08LogArgument / pow2z q11EdgeS004G002082P08LogK) = N3.frac (59601261397153102765914983514412585441121) (45899698416464698554626229918678025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (45899698416464698554626229918678025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1427727897941 : Int) * 45899698416464698554626229918678025000000 ≤ (59601261397153102765914983514412585441121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21689582411463211224046967988183191176896 rfl
  have hInt18 : (59601261397153102765914983514412585441121 : Int) * 1099511627776 < ((1427727897941 : Int)+1) * 45899698416464698554626229918678025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24210116005001487330579261930494833823103 rfl
  have hBridge19 : (rdn (q11EdgeS004G002082P08LogArgument / pow2z q11EdgeS004G002082P08LogK)) = N3.frac (1427727897941) 1099511627776 := root129_rdn_cert (1427727897941 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G002082P08LogDown = N3.frac (1427727897941) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1427727897941 : Int) * 1099511627776 = (1427727897941 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G002082P08LogArgument / pow2z q11EdgeS004G002082P08LogK)) = q11EdgeS004G002082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G002082P08LogUp_exact : rup (q11EdgeS004G002082P08LogArgument / pow2z q11EdgeS004G002082P08LogK) = q11EdgeS004G002082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G002082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G002082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G002082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P08LogArgument = N3.frac (59601261397153102765914983514412585441121) (45899698416464698554626229918678025000000) := rfl
  have hInt10 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59601261397153102765914983514412585441121 : Int) * 1 * (45899698416464698554626229918678025000000 : Int) = (59601261397153102765914983514412585441121 : Int) * 45899698416464698554626229918678025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P08LogArgument / pow2z q11EdgeS004G002082P08LogK) = N3.frac (59601261397153102765914983514412585441121) (45899698416464698554626229918678025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (45899698416464698554626229918678025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1427727897942 : Int)-1) * 45899698416464698554626229918678025000000 < (59601261397153102765914983514412585441121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21689582411463211224046967988183191176895 rfl
  have hInt18 : (59601261397153102765914983514412585441121 : Int) * 1099511627776 ≤ (1427727897942 : Int) * 45899698416464698554626229918678025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24210116005001487330579261930494833823104 rfl
  have hBridge19 : (rup (q11EdgeS004G002082P08LogArgument / pow2z q11EdgeS004G002082P08LogK)) = N3.frac (1427727897942) 1099511627776 := root129_rup_cert (1427727897942 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G002082P08LogUp = N3.frac (713863948971) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1427727897942 : Int) * 549755813888 = (713863948971 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G002082P08LogArgument / pow2z q11EdgeS004G002082P08LogK)) = q11EdgeS004G002082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G002082P08LogY_exact : logCoordinate q11EdgeS004G002082P08LogDown = q11EdgeS004G002082P08LogY := by
  have hBridge1 : q11EdgeS004G002082P08LogDown = N3.frac (1427727897941) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1427727897941 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (328216270165 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G002082P08LogDown - (1 : Rat)) = N3.frac (328216270165) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1427727897941 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2527239525717 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G002082P08LogDown + (1 : Rat)) = N3.frac (2527239525717) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2527239525717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2527239525717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (328216270165 : Int) * 1099511627776 * (2527239525717 : Int) = (328216270165 : Int) * 1099511627776 * (2527239525717 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G002082P08LogDown - (1 : Rat)) / (q11EdgeS004G002082P08LogDown + (1 : Rat))) = N3.frac (328216270165) (2527239525717) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G002082P08LogDown = ((q11EdgeS004G002082P08LogDown - (1 : Rat)) / (q11EdgeS004G002082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G002082P08LogDown = N3.frac (328216270165) (2527239525717) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G002082P08LogY = N3.frac (328216270165) (2527239525717) := rfl
  have hInt23 : (2527239525717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2527239525717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (328216270165 : Int) * 2527239525717 = (328216270165 : Int) * 2527239525717 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G002082P08LogDown = q11EdgeS004G002082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G002082P08LogH0 : Rat := ((4354644396073594019491034038073416695064534899014941149590582559268680337360996672069324816886137471430220248630997475210732 : Rat) / 4330050621696030489653640172776431419079052825702081506790340188256664213042296666944958332329688170722514887054580490721257)
def q11EdgeS004G002082P08LogH1 : Rat := ((228299506537792294566493399192611431694083779298889124404079058467550927513578412603567575532752411 : Rat) / 677953899533069923853764391667838396268427869358866993550534327082281463379414906174634842647172913)
def q11EdgeS004G002082P08LogH2 : Rat := ((107442728736051170162858938287128853209536757319618021503445275003111136992 : Rat) / 530734545676128231545837782807138314638518830523444543420126701914773853085)
def q11EdgeS004G002082P08LogH3 : Rat := ((16840398681565999108740456979883037237708020901253 : Rat) / 116335586073114311189999147298856087442780689096071)
def q11EdgeS004G002082P08LogH4 : Rat := ((879331717331091068767284 : Rat) / 7806259535978795349778331)
def q11EdgeS004G002082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G002082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G002082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G002082P08LogP1 : Rat := ((107725920001024269127225 : Rat) / 6386939620346287104364089)
def q11EdgeS004G002082P08LogP2 : Rat := ((11604873840067080668116869471244986263236200625 : Rat) / 40792997713949174053636064637261225466949072799921)
def q11EdgeS004G002082P08LogP3 : Rat := ((1250145710917045640686826174261165426372093238946702057318193749515625 : Rat) / 260542413331917495486138547923504263549818334984236412224425835485434436969)
def q11EdgeS004G002082P08LogP4 : Rat := ((134673096843873270981202860995126152223191776161794799030447416299361675735929819485250390625 : Rat) / 1664068662490262540368330779548330609022504770244491711442220621020145410113109315155921886497606241)
def q11EdgeS004G002082P08LogP5 : Rat := ((14507783256893285975224342884688502838115530282379834710743095051664192582688920282413179056215509216366059072265625 : Rat) / 10628306071435711201877116787723968028648584208541472789394471371175448522922000909773988633900143691773445631861243022679449)
def q11EdgeS004G002082P08LogP6 : Rat := ((1562864298524285447998647097639328252318680597575216013328785049183085267327103310050074632976892396030260279170717144512062304922119140625 : Rat) / 67882349144819739491919514466402683817859890752594814026594058061554067833474104612275168441479651076481786701986671932552713400691980825410033906961)
theorem q11EdgeS004G002082P08LogH6_exact : hsum (q11EdgeS004G002082P08LogY ^ 2) 6 0 = q11EdgeS004G002082P08LogH6 := by
  have hBridge1 : q11EdgeS004G002082P08LogY = N3.frac (328216270165) (2527239525717) := rfl
  have hInt2 : (2527239525717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2527239525717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6386939620346287104364089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (328216270165 : Int) * (328216270165 : Int) * (6386939620346287104364089 : Int) = (107725920001024269127225 : Int) * 2527239525717 * 2527239525717 := rfl
  have hBridge6 : (q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogY) = N3.frac (107725920001024269127225) (6386939620346287104364089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P08LogY ^ 2) = (q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogY) := pow_two q11EdgeS004G002082P08LogY
  have hBridge8 : (q11EdgeS004G002082P08LogY ^ 2) = N3.frac (107725920001024269127225) (6386939620346287104364089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G002082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G002082P08LogH5_exact : hsum (q11EdgeS004G002082P08LogY ^ 2) 5 1 = q11EdgeS004G002082P08LogH5 := by
  have hBridge1 : q11EdgeS004G002082P08LogY = N3.frac (328216270165) (2527239525717) := rfl
  have hInt2 : (2527239525717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2527239525717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6386939620346287104364089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (328216270165 : Int) * (328216270165 : Int) * (6386939620346287104364089 : Int) = (107725920001024269127225 : Int) * 2527239525717 * 2527239525717 := rfl
  have hBridge6 : (q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogY) = N3.frac (107725920001024269127225) (6386939620346287104364089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P08LogY ^ 2) = (q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogY) := pow_two q11EdgeS004G002082P08LogY
  have hBridge8 : (q11EdgeS004G002082P08LogY ^ 2) = N3.frac (107725920001024269127225) (6386939620346287104364089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6386939620346287104364089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (107725920001024269127225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6386939620346287104364089 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G002082P08LogY ^ 2) * q11EdgeS004G002082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G002082P08LogY ^ 2) * q11EdgeS004G002082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G002082P08LogY ^ 2) * q11EdgeS004G002082P08LogH6)) = q11EdgeS004G002082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P08LogY ^ 2) 5 0 q11EdgeS004G002082P08LogH6 q11EdgeS004G002082P08LogH5 q11EdgeS004G002082P08LogH6_exact hBridge32
theorem q11EdgeS004G002082P08LogH4_exact : hsum (q11EdgeS004G002082P08LogY ^ 2) 4 2 = q11EdgeS004G002082P08LogH4 := by
  have hBridge1 : q11EdgeS004G002082P08LogY = N3.frac (328216270165) (2527239525717) := rfl
  have hInt2 : (2527239525717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2527239525717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6386939620346287104364089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (328216270165 : Int) * (328216270165 : Int) * (6386939620346287104364089 : Int) = (107725920001024269127225 : Int) * 2527239525717 * 2527239525717 := rfl
  have hBridge6 : (q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogY) = N3.frac (107725920001024269127225) (6386939620346287104364089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P08LogY ^ 2) = (q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogY) := pow_two q11EdgeS004G002082P08LogY
  have hBridge8 : (q11EdgeS004G002082P08LogY ^ 2) = N3.frac (107725920001024269127225) (6386939620346287104364089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P08LogH4 = N3.frac (879331717331091068767284) (7806259535978795349778331) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6386939620346287104364089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70256335823809158148004979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (107725920001024269127225 : Int) * (1 : Int) * (70256335823809158148004979 : Int) = (107725920001024269127225 : Int) * 6386939620346287104364089 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G002082P08LogY ^ 2) * q11EdgeS004G002082P08LogH5) = N3.frac (107725920001024269127225) (70256335823809158148004979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70256335823809158148004979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7806259535978795349778331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70256335823809158148004979 + (107725920001024269127225 : Int) * 9) * (7806259535978795349778331 : Int) = (879331717331091068767284 : Int) * 9 * 70256335823809158148004979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G002082P08LogY ^ 2) * q11EdgeS004G002082P08LogH5)) = N3.frac (879331717331091068767284) (7806259535978795349778331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7806259535978795349778331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7806259535978795349778331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (879331717331091068767284 : Int) * 7806259535978795349778331 = (879331717331091068767284 : Int) * 7806259535978795349778331 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G002082P08LogY ^ 2) * q11EdgeS004G002082P08LogH5)) = q11EdgeS004G002082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P08LogY ^ 2) 4 1 q11EdgeS004G002082P08LogH5 q11EdgeS004G002082P08LogH4 q11EdgeS004G002082P08LogH5_exact hBridge32
theorem q11EdgeS004G002082P08LogH3_exact : hsum (q11EdgeS004G002082P08LogY ^ 2) 3 3 = q11EdgeS004G002082P08LogH3 := by
  have hBridge1 : q11EdgeS004G002082P08LogY = N3.frac (328216270165) (2527239525717) := rfl
  have hInt2 : (2527239525717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2527239525717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6386939620346287104364089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (328216270165 : Int) * (328216270165 : Int) * (6386939620346287104364089 : Int) = (107725920001024269127225 : Int) * 2527239525717 * 2527239525717 := rfl
  have hBridge6 : (q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogY) = N3.frac (107725920001024269127225) (6386939620346287104364089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P08LogY ^ 2) = (q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogY) := pow_two q11EdgeS004G002082P08LogY
  have hBridge8 : (q11EdgeS004G002082P08LogY ^ 2) = N3.frac (107725920001024269127225) (6386939620346287104364089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P08LogH3 = N3.frac (16840398681565999108740456979883037237708020901253) (116335586073114311189999147298856087442780689096071) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P08LogH4 = N3.frac (879331717331091068767284) (7806259535978795349778331) := rfl
  have hInt19 : (6386939620346287104364089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7806259535978795349778331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16619369439016330169999878185550869634682955585153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (107725920001024269127225 : Int) * (879331717331091068767284 : Int) * (16619369439016330169999878185550869634682955585153 : Int) = (31575606078524134105796970618881086146437902300 : Int) * 6386939620346287104364089 * 7806259535978795349778331 := rfl
  have hBridge23 : ((q11EdgeS004G002082P08LogY ^ 2) * q11EdgeS004G002082P08LogH4) = N3.frac (31575606078524134105796970618881086146437902300) (16619369439016330169999878185550869634682955585153) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16619369439016330169999878185550869634682955585153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (116335586073114311189999147298856087442780689096071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16619369439016330169999878185550869634682955585153 + (31575606078524134105796970618881086146437902300 : Int) * 7) * (116335586073114311189999147298856087442780689096071 : Int) = (16840398681565999108740456979883037237708020901253 : Int) * 7 * 16619369439016330169999878185550869634682955585153 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G002082P08LogY ^ 2) * q11EdgeS004G002082P08LogH4)) = N3.frac (16840398681565999108740456979883037237708020901253) (116335586073114311189999147298856087442780689096071) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (116335586073114311189999147298856087442780689096071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (116335586073114311189999147298856087442780689096071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16840398681565999108740456979883037237708020901253 : Int) * 116335586073114311189999147298856087442780689096071 = (16840398681565999108740456979883037237708020901253 : Int) * 116335586073114311189999147298856087442780689096071 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G002082P08LogY ^ 2) * q11EdgeS004G002082P08LogH4)) = q11EdgeS004G002082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P08LogY ^ 2) 3 2 q11EdgeS004G002082P08LogH4 q11EdgeS004G002082P08LogH3 q11EdgeS004G002082P08LogH4_exact hBridge32
theorem q11EdgeS004G002082P08LogH2_exact : hsum (q11EdgeS004G002082P08LogY ^ 2) 2 4 = q11EdgeS004G002082P08LogH2 := by
  have hBridge1 : q11EdgeS004G002082P08LogY = N3.frac (328216270165) (2527239525717) := rfl
  have hInt2 : (2527239525717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2527239525717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6386939620346287104364089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (328216270165 : Int) * (328216270165 : Int) * (6386939620346287104364089 : Int) = (107725920001024269127225 : Int) * 2527239525717 * 2527239525717 := rfl
  have hBridge6 : (q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogY) = N3.frac (107725920001024269127225) (6386939620346287104364089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P08LogY ^ 2) = (q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogY) := pow_two q11EdgeS004G002082P08LogY
  have hBridge8 : (q11EdgeS004G002082P08LogY ^ 2) = N3.frac (107725920001024269127225) (6386939620346287104364089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P08LogH2 = N3.frac (107442728736051170162858938287128853209536757319618021503445275003111136992) (530734545676128231545837782807138314638518830523444543420126701914773853085) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P08LogH3 = N3.frac (16840398681565999108740456979883037237708020901253) (116335586073114311189999147298856087442780689096071) := rfl
  have hInt19 : (6386939620346287104364089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (116335586073114311189999147298856087442780689096071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (106146909135225646309167556561427662927703766104688908684025340382954770617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (107725920001024269127225 : Int) * (16840398681565999108740456979883037237708020901253 : Int) * (106146909135225646309167556561427662927703766104688908684025340382954770617 : Int) = (259163920165104770738276345140238056366598242985822563883986924031273275 : Int) * 6386939620346287104364089 * 116335586073114311189999147298856087442780689096071 := rfl
  have hBridge23 : ((q11EdgeS004G002082P08LogY ^ 2) * q11EdgeS004G002082P08LogH3) = N3.frac (259163920165104770738276345140238056366598242985822563883986924031273275) (106146909135225646309167556561427662927703766104688908684025340382954770617) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (106146909135225646309167556561427662927703766104688908684025340382954770617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (530734545676128231545837782807138314638518830523444543420126701914773853085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 106146909135225646309167556561427662927703766104688908684025340382954770617 + (259163920165104770738276345140238056366598242985822563883986924031273275 : Int) * 5) * (530734545676128231545837782807138314638518830523444543420126701914773853085 : Int) = (107442728736051170162858938287128853209536757319618021503445275003111136992 : Int) * 5 * 106146909135225646309167556561427662927703766104688908684025340382954770617 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G002082P08LogY ^ 2) * q11EdgeS004G002082P08LogH3)) = N3.frac (107442728736051170162858938287128853209536757319618021503445275003111136992) (530734545676128231545837782807138314638518830523444543420126701914773853085) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (530734545676128231545837782807138314638518830523444543420126701914773853085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (530734545676128231545837782807138314638518830523444543420126701914773853085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (107442728736051170162858938287128853209536757319618021503445275003111136992 : Int) * 530734545676128231545837782807138314638518830523444543420126701914773853085 = (107442728736051170162858938287128853209536757319618021503445275003111136992 : Int) * 530734545676128231545837782807138314638518830523444543420126701914773853085 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G002082P08LogY ^ 2) * q11EdgeS004G002082P08LogH3)) = q11EdgeS004G002082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P08LogY ^ 2) 2 3 q11EdgeS004G002082P08LogH3 q11EdgeS004G002082P08LogH2 q11EdgeS004G002082P08LogH3_exact hBridge32
theorem q11EdgeS004G002082P08LogH1_exact : hsum (q11EdgeS004G002082P08LogY ^ 2) 1 5 = q11EdgeS004G002082P08LogH1 := by
  have hBridge1 : q11EdgeS004G002082P08LogY = N3.frac (328216270165) (2527239525717) := rfl
  have hInt2 : (2527239525717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2527239525717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6386939620346287104364089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (328216270165 : Int) * (328216270165 : Int) * (6386939620346287104364089 : Int) = (107725920001024269127225 : Int) * 2527239525717 * 2527239525717 := rfl
  have hBridge6 : (q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogY) = N3.frac (107725920001024269127225) (6386939620346287104364089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P08LogY ^ 2) = (q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogY) := pow_two q11EdgeS004G002082P08LogY
  have hBridge8 : (q11EdgeS004G002082P08LogY ^ 2) = N3.frac (107725920001024269127225) (6386939620346287104364089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P08LogH1 = N3.frac (228299506537792294566493399192611431694083779298889124404079058467550927513578412603567575532752411) (677953899533069923853764391667838396268427869358866993550534327082281463379414906174634842647172913) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P08LogH2 = N3.frac (107442728736051170162858938287128853209536757319618021503445275003111136992) (530734545676128231545837782807138314638518830523444543420126701914773853085) := rfl
  have hInt19 : (6386939620346287104364089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (530734545676128231545837782807138314638518830523444543420126701914773853085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (677953899533069923853764391667838396268427869358866993550534327082281463379414906174634842647172913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (107725920001024269127225 : Int) * (107442728736051170162858938287128853209536757319618021503445275003111136992 : Int) * (677953899533069923853764391667838396268427869358866993550534327082281463379414906174634842647172913 : Int) = (2314873360102319948571935303331966271274489512600126553900949440123773053773443878689294650361440 : Int) * 6386939620346287104364089 * 530734545676128231545837782807138314638518830523444543420126701914773853085 := rfl
  have hBridge23 : ((q11EdgeS004G002082P08LogY ^ 2) * q11EdgeS004G002082P08LogH2) = N3.frac (2314873360102319948571935303331966271274489512600126553900949440123773053773443878689294650361440) (677953899533069923853764391667838396268427869358866993550534327082281463379414906174634842647172913) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (677953899533069923853764391667838396268427869358866993550534327082281463379414906174634842647172913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (677953899533069923853764391667838396268427869358866993550534327082281463379414906174634842647172913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 677953899533069923853764391667838396268427869358866993550534327082281463379414906174634842647172913 + (2314873360102319948571935303331966271274489512600126553900949440123773053773443878689294650361440 : Int) * 3) * (677953899533069923853764391667838396268427869358866993550534327082281463379414906174634842647172913 : Int) = (228299506537792294566493399192611431694083779298889124404079058467550927513578412603567575532752411 : Int) * 3 * 677953899533069923853764391667838396268427869358866993550534327082281463379414906174634842647172913 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G002082P08LogY ^ 2) * q11EdgeS004G002082P08LogH2)) = N3.frac (228299506537792294566493399192611431694083779298889124404079058467550927513578412603567575532752411) (677953899533069923853764391667838396268427869358866993550534327082281463379414906174634842647172913) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (677953899533069923853764391667838396268427869358866993550534327082281463379414906174634842647172913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (677953899533069923853764391667838396268427869358866993550534327082281463379414906174634842647172913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (228299506537792294566493399192611431694083779298889124404079058467550927513578412603567575532752411 : Int) * 677953899533069923853764391667838396268427869358866993550534327082281463379414906174634842647172913 = (228299506537792294566493399192611431694083779298889124404079058467550927513578412603567575532752411 : Int) * 677953899533069923853764391667838396268427869358866993550534327082281463379414906174634842647172913 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G002082P08LogY ^ 2) * q11EdgeS004G002082P08LogH2)) = q11EdgeS004G002082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P08LogY ^ 2) 1 4 q11EdgeS004G002082P08LogH2 q11EdgeS004G002082P08LogH1 q11EdgeS004G002082P08LogH2_exact hBridge32
theorem q11EdgeS004G002082P08LogH0_exact : hsum (q11EdgeS004G002082P08LogY ^ 2) 0 6 = q11EdgeS004G002082P08LogH0 := by
  have hBridge1 : q11EdgeS004G002082P08LogY = N3.frac (328216270165) (2527239525717) := rfl
  have hInt2 : (2527239525717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2527239525717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6386939620346287104364089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (328216270165 : Int) * (328216270165 : Int) * (6386939620346287104364089 : Int) = (107725920001024269127225 : Int) * 2527239525717 * 2527239525717 := rfl
  have hBridge6 : (q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogY) = N3.frac (107725920001024269127225) (6386939620346287104364089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P08LogY ^ 2) = (q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogY) := pow_two q11EdgeS004G002082P08LogY
  have hBridge8 : (q11EdgeS004G002082P08LogY ^ 2) = N3.frac (107725920001024269127225) (6386939620346287104364089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P08LogH0 = N3.frac (4354644396073594019491034038073416695064534899014941149590582559268680337360996672069324816886137471430220248630997475210732) (4330050621696030489653640172776431419079052825702081506790340188256664213042296666944958332329688170722514887054580490721257) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P08LogH1 = N3.frac (228299506537792294566493399192611431694083779298889124404079058467550927513578412603567575532752411) (677953899533069923853764391667838396268427869358866993550534327082281463379414906174634842647172913) := rfl
  have hInt19 : (6386939620346287104364089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (677953899533069923853764391667838396268427869358866993550534327082281463379414906174634842647172913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4330050621696030489653640172776431419079052825702081506790340188256664213042296666944958332329688170722514887054580490721257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (107725920001024269127225 : Int) * (228299506537792294566493399192611431694083779298889124404079058467550927513578412603567575532752411 : Int) * (4330050621696030489653640172776431419079052825702081506790340188256664213042296666944958332329688170722514887054580490721257 : Int) = (24593774377563529837393865296985275985482073312859642800242371012016124318700005124366484556449300707705361576416984489475 : Int) * 6386939620346287104364089 * 677953899533069923853764391667838396268427869358866993550534327082281463379414906174634842647172913 := rfl
  have hBridge23 : ((q11EdgeS004G002082P08LogY ^ 2) * q11EdgeS004G002082P08LogH1) = N3.frac (24593774377563529837393865296985275985482073312859642800242371012016124318700005124366484556449300707705361576416984489475) (4330050621696030489653640172776431419079052825702081506790340188256664213042296666944958332329688170722514887054580490721257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4330050621696030489653640172776431419079052825702081506790340188256664213042296666944958332329688170722514887054580490721257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4330050621696030489653640172776431419079052825702081506790340188256664213042296666944958332329688170722514887054580490721257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4330050621696030489653640172776431419079052825702081506790340188256664213042296666944958332329688170722514887054580490721257 + (24593774377563529837393865296985275985482073312859642800242371012016124318700005124366484556449300707705361576416984489475 : Int) * 1) * (4330050621696030489653640172776431419079052825702081506790340188256664213042296666944958332329688170722514887054580490721257 : Int) = (4354644396073594019491034038073416695064534899014941149590582559268680337360996672069324816886137471430220248630997475210732 : Int) * 1 * 4330050621696030489653640172776431419079052825702081506790340188256664213042296666944958332329688170722514887054580490721257 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G002082P08LogY ^ 2) * q11EdgeS004G002082P08LogH1)) = N3.frac (4354644396073594019491034038073416695064534899014941149590582559268680337360996672069324816886137471430220248630997475210732) (4330050621696030489653640172776431419079052825702081506790340188256664213042296666944958332329688170722514887054580490721257) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4330050621696030489653640172776431419079052825702081506790340188256664213042296666944958332329688170722514887054580490721257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4330050621696030489653640172776431419079052825702081506790340188256664213042296666944958332329688170722514887054580490721257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4354644396073594019491034038073416695064534899014941149590582559268680337360996672069324816886137471430220248630997475210732 : Int) * 4330050621696030489653640172776431419079052825702081506790340188256664213042296666944958332329688170722514887054580490721257 = (4354644396073594019491034038073416695064534899014941149590582559268680337360996672069324816886137471430220248630997475210732 : Int) * 4330050621696030489653640172776431419079052825702081506790340188256664213042296666944958332329688170722514887054580490721257 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G002082P08LogY ^ 2) * q11EdgeS004G002082P08LogH1)) = q11EdgeS004G002082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P08LogY ^ 2) 0 5 q11EdgeS004G002082P08LogH1 q11EdgeS004G002082P08LogH0 q11EdgeS004G002082P08LogH1_exact hBridge32
theorem q11EdgeS004G002082P08LogP0_exact : (q11EdgeS004G002082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G002082P08LogP0 := by
  have hBridge1 : q11EdgeS004G002082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G002082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G002082P08LogP1_exact : (q11EdgeS004G002082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G002082P08LogP1 := by
  have hBridge1 : q11EdgeS004G002082P08LogP1 = N3.frac (107725920001024269127225) (6386939620346287104364089) := rfl
  have hBridge2 : q11EdgeS004G002082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G002082P08LogY = N3.frac (328216270165) (2527239525717) := rfl
  have hInt4 : (2527239525717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2527239525717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6386939620346287104364089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (328216270165 : Int) * (328216270165 : Int) * (6386939620346287104364089 : Int) = (107725920001024269127225 : Int) * 2527239525717 * 2527239525717 := rfl
  have hBridge8 : (q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogY) = N3.frac (107725920001024269127225) (6386939620346287104364089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P08LogY ^ 2) = (q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogY) := pow_two q11EdgeS004G002082P08LogY
  have hBridge10 : (q11EdgeS004G002082P08LogY ^ 2) = N3.frac (107725920001024269127225) (6386939620346287104364089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6386939620346287104364089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6386939620346287104364089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (107725920001024269127225 : Int) * (6386939620346287104364089 : Int) = (107725920001024269127225 : Int) * 1 * 6386939620346287104364089 := rfl
  have hBridge15 : (q11EdgeS004G002082P08LogP0 * (q11EdgeS004G002082P08LogY ^ 2)) = N3.frac (107725920001024269127225) (6386939620346287104364089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6386939620346287104364089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6386939620346287104364089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (107725920001024269127225 : Int) * 6386939620346287104364089 = (107725920001024269127225 : Int) * 6386939620346287104364089 := rfl
  have hBridge19 : (q11EdgeS004G002082P08LogP0 * (q11EdgeS004G002082P08LogY ^ 2)) = q11EdgeS004G002082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P08LogY ^ 2) 0 q11EdgeS004G002082P08LogP0 q11EdgeS004G002082P08LogP1 q11EdgeS004G002082P08LogP0_exact hBridge19
theorem q11EdgeS004G002082P08LogP2_exact : (q11EdgeS004G002082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G002082P08LogP2 := by
  have hBridge1 : q11EdgeS004G002082P08LogP2 = N3.frac (11604873840067080668116869471244986263236200625) (40792997713949174053636064637261225466949072799921) := rfl
  have hBridge2 : q11EdgeS004G002082P08LogP1 = N3.frac (107725920001024269127225) (6386939620346287104364089) := rfl
  have hBridge3 : q11EdgeS004G002082P08LogY = N3.frac (328216270165) (2527239525717) := rfl
  have hInt4 : (2527239525717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2527239525717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6386939620346287104364089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (328216270165 : Int) * (328216270165 : Int) * (6386939620346287104364089 : Int) = (107725920001024269127225 : Int) * 2527239525717 * 2527239525717 := rfl
  have hBridge8 : (q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogY) = N3.frac (107725920001024269127225) (6386939620346287104364089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P08LogY ^ 2) = (q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogY) := pow_two q11EdgeS004G002082P08LogY
  have hBridge10 : (q11EdgeS004G002082P08LogY ^ 2) = N3.frac (107725920001024269127225) (6386939620346287104364089) := hBridge9.trans hBridge8
  have hInt11 : (6386939620346287104364089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6386939620346287104364089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40792997713949174053636064637261225466949072799921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (107725920001024269127225 : Int) * (107725920001024269127225 : Int) * (40792997713949174053636064637261225466949072799921 : Int) = (11604873840067080668116869471244986263236200625 : Int) * 6386939620346287104364089 * 6386939620346287104364089 := rfl
  have hBridge15 : (q11EdgeS004G002082P08LogP1 * (q11EdgeS004G002082P08LogY ^ 2)) = N3.frac (11604873840067080668116869471244986263236200625) (40792997713949174053636064637261225466949072799921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40792997713949174053636064637261225466949072799921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40792997713949174053636064637261225466949072799921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11604873840067080668116869471244986263236200625 : Int) * 40792997713949174053636064637261225466949072799921 = (11604873840067080668116869471244986263236200625 : Int) * 40792997713949174053636064637261225466949072799921 := rfl
  have hBridge19 : (q11EdgeS004G002082P08LogP1 * (q11EdgeS004G002082P08LogY ^ 2)) = q11EdgeS004G002082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P08LogY ^ 2) 1 q11EdgeS004G002082P08LogP1 q11EdgeS004G002082P08LogP2 q11EdgeS004G002082P08LogP1_exact hBridge19
theorem q11EdgeS004G002082P08LogP3_exact : (q11EdgeS004G002082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G002082P08LogP3 := by
  have hBridge1 : q11EdgeS004G002082P08LogP3 = N3.frac (1250145710917045640686826174261165426372093238946702057318193749515625) (260542413331917495486138547923504263549818334984236412224425835485434436969) := rfl
  have hBridge2 : q11EdgeS004G002082P08LogP2 = N3.frac (11604873840067080668116869471244986263236200625) (40792997713949174053636064637261225466949072799921) := rfl
  have hBridge3 : q11EdgeS004G002082P08LogY = N3.frac (328216270165) (2527239525717) := rfl
  have hInt4 : (2527239525717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2527239525717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6386939620346287104364089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (328216270165 : Int) * (328216270165 : Int) * (6386939620346287104364089 : Int) = (107725920001024269127225 : Int) * 2527239525717 * 2527239525717 := rfl
  have hBridge8 : (q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogY) = N3.frac (107725920001024269127225) (6386939620346287104364089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P08LogY ^ 2) = (q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogY) := pow_two q11EdgeS004G002082P08LogY
  have hBridge10 : (q11EdgeS004G002082P08LogY ^ 2) = N3.frac (107725920001024269127225) (6386939620346287104364089) := hBridge9.trans hBridge8
  have hInt11 : (40792997713949174053636064637261225466949072799921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6386939620346287104364089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (260542413331917495486138547923504263549818334984236412224425835485434436969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11604873840067080668116869471244986263236200625 : Int) * (107725920001024269127225 : Int) * (260542413331917495486138547923504263549818334984236412224425835485434436969 : Int) = (1250145710917045640686826174261165426372093238946702057318193749515625 : Int) * 40792997713949174053636064637261225466949072799921 * 6386939620346287104364089 := rfl
  have hBridge15 : (q11EdgeS004G002082P08LogP2 * (q11EdgeS004G002082P08LogY ^ 2)) = N3.frac (1250145710917045640686826174261165426372093238946702057318193749515625) (260542413331917495486138547923504263549818334984236412224425835485434436969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (260542413331917495486138547923504263549818334984236412224425835485434436969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (260542413331917495486138547923504263549818334984236412224425835485434436969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1250145710917045640686826174261165426372093238946702057318193749515625 : Int) * 260542413331917495486138547923504263549818334984236412224425835485434436969 = (1250145710917045640686826174261165426372093238946702057318193749515625 : Int) * 260542413331917495486138547923504263549818334984236412224425835485434436969 := rfl
  have hBridge19 : (q11EdgeS004G002082P08LogP2 * (q11EdgeS004G002082P08LogY ^ 2)) = q11EdgeS004G002082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P08LogY ^ 2) 2 q11EdgeS004G002082P08LogP2 q11EdgeS004G002082P08LogP3 q11EdgeS004G002082P08LogP2_exact hBridge19
theorem q11EdgeS004G002082P08LogP4_exact : (q11EdgeS004G002082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G002082P08LogP4 := by
  have hBridge1 : q11EdgeS004G002082P08LogP4 = N3.frac (134673096843873270981202860995126152223191776161794799030447416299361675735929819485250390625) (1664068662490262540368330779548330609022504770244491711442220621020145410113109315155921886497606241) := rfl
  have hBridge2 : q11EdgeS004G002082P08LogP3 = N3.frac (1250145710917045640686826174261165426372093238946702057318193749515625) (260542413331917495486138547923504263549818334984236412224425835485434436969) := rfl
  have hBridge3 : q11EdgeS004G002082P08LogY = N3.frac (328216270165) (2527239525717) := rfl
  have hInt4 : (2527239525717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2527239525717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6386939620346287104364089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (328216270165 : Int) * (328216270165 : Int) * (6386939620346287104364089 : Int) = (107725920001024269127225 : Int) * 2527239525717 * 2527239525717 := rfl
  have hBridge8 : (q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogY) = N3.frac (107725920001024269127225) (6386939620346287104364089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P08LogY ^ 2) = (q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogY) := pow_two q11EdgeS004G002082P08LogY
  have hBridge10 : (q11EdgeS004G002082P08LogY ^ 2) = N3.frac (107725920001024269127225) (6386939620346287104364089) := hBridge9.trans hBridge8
  have hInt11 : (260542413331917495486138547923504263549818334984236412224425835485434436969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6386939620346287104364089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1664068662490262540368330779548330609022504770244491711442220621020145410113109315155921886497606241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1250145710917045640686826174261165426372093238946702057318193749515625 : Int) * (107725920001024269127225 : Int) * (1664068662490262540368330779548330609022504770244491711442220621020145410113109315155921886497606241 : Int) = (134673096843873270981202860995126152223191776161794799030447416299361675735929819485250390625 : Int) * 260542413331917495486138547923504263549818334984236412224425835485434436969 * 6386939620346287104364089 := rfl
  have hBridge15 : (q11EdgeS004G002082P08LogP3 * (q11EdgeS004G002082P08LogY ^ 2)) = N3.frac (134673096843873270981202860995126152223191776161794799030447416299361675735929819485250390625) (1664068662490262540368330779548330609022504770244491711442220621020145410113109315155921886497606241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1664068662490262540368330779548330609022504770244491711442220621020145410113109315155921886497606241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1664068662490262540368330779548330609022504770244491711442220621020145410113109315155921886497606241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (134673096843873270981202860995126152223191776161794799030447416299361675735929819485250390625 : Int) * 1664068662490262540368330779548330609022504770244491711442220621020145410113109315155921886497606241 = (134673096843873270981202860995126152223191776161794799030447416299361675735929819485250390625 : Int) * 1664068662490262540368330779548330609022504770244491711442220621020145410113109315155921886497606241 := rfl
  have hBridge19 : (q11EdgeS004G002082P08LogP3 * (q11EdgeS004G002082P08LogY ^ 2)) = q11EdgeS004G002082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P08LogY ^ 2) 3 q11EdgeS004G002082P08LogP3 q11EdgeS004G002082P08LogP4 q11EdgeS004G002082P08LogP3_exact hBridge19
theorem q11EdgeS004G002082P08LogP5_exact : (q11EdgeS004G002082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G002082P08LogP5 := by
  have hBridge1 : q11EdgeS004G002082P08LogP5 = N3.frac (14507783256893285975224342884688502838115530282379834710743095051664192582688920282413179056215509216366059072265625) (10628306071435711201877116787723968028648584208541472789394471371175448522922000909773988633900143691773445631861243022679449) := rfl
  have hBridge2 : q11EdgeS004G002082P08LogP4 = N3.frac (134673096843873270981202860995126152223191776161794799030447416299361675735929819485250390625) (1664068662490262540368330779548330609022504770244491711442220621020145410113109315155921886497606241) := rfl
  have hBridge3 : q11EdgeS004G002082P08LogY = N3.frac (328216270165) (2527239525717) := rfl
  have hInt4 : (2527239525717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2527239525717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6386939620346287104364089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (328216270165 : Int) * (328216270165 : Int) * (6386939620346287104364089 : Int) = (107725920001024269127225 : Int) * 2527239525717 * 2527239525717 := rfl
  have hBridge8 : (q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogY) = N3.frac (107725920001024269127225) (6386939620346287104364089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P08LogY ^ 2) = (q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogY) := pow_two q11EdgeS004G002082P08LogY
  have hBridge10 : (q11EdgeS004G002082P08LogY ^ 2) = N3.frac (107725920001024269127225) (6386939620346287104364089) := hBridge9.trans hBridge8
  have hInt11 : (1664068662490262540368330779548330609022504770244491711442220621020145410113109315155921886497606241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6386939620346287104364089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10628306071435711201877116787723968028648584208541472789394471371175448522922000909773988633900143691773445631861243022679449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (134673096843873270981202860995126152223191776161794799030447416299361675735929819485250390625 : Int) * (107725920001024269127225 : Int) * (10628306071435711201877116787723968028648584208541472789394471371175448522922000909773988633900143691773445631861243022679449 : Int) = (14507783256893285975224342884688502838115530282379834710743095051664192582688920282413179056215509216366059072265625 : Int) * 1664068662490262540368330779548330609022504770244491711442220621020145410113109315155921886497606241 * 6386939620346287104364089 := rfl
  have hBridge15 : (q11EdgeS004G002082P08LogP4 * (q11EdgeS004G002082P08LogY ^ 2)) = N3.frac (14507783256893285975224342884688502838115530282379834710743095051664192582688920282413179056215509216366059072265625) (10628306071435711201877116787723968028648584208541472789394471371175448522922000909773988633900143691773445631861243022679449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10628306071435711201877116787723968028648584208541472789394471371175448522922000909773988633900143691773445631861243022679449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10628306071435711201877116787723968028648584208541472789394471371175448522922000909773988633900143691773445631861243022679449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14507783256893285975224342884688502838115530282379834710743095051664192582688920282413179056215509216366059072265625 : Int) * 10628306071435711201877116787723968028648584208541472789394471371175448522922000909773988633900143691773445631861243022679449 = (14507783256893285975224342884688502838115530282379834710743095051664192582688920282413179056215509216366059072265625 : Int) * 10628306071435711201877116787723968028648584208541472789394471371175448522922000909773988633900143691773445631861243022679449 := rfl
  have hBridge19 : (q11EdgeS004G002082P08LogP4 * (q11EdgeS004G002082P08LogY ^ 2)) = q11EdgeS004G002082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P08LogY ^ 2) 4 q11EdgeS004G002082P08LogP4 q11EdgeS004G002082P08LogP5 q11EdgeS004G002082P08LogP4_exact hBridge19
theorem q11EdgeS004G002082P08LogP6_exact : (q11EdgeS004G002082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G002082P08LogP6 := by
  have hBridge1 : q11EdgeS004G002082P08LogP6 = N3.frac (1562864298524285447998647097639328252318680597575216013328785049183085267327103310050074632976892396030260279170717144512062304922119140625) (67882349144819739491919514466402683817859890752594814026594058061554067833474104612275168441479651076481786701986671932552713400691980825410033906961) := rfl
  have hBridge2 : q11EdgeS004G002082P08LogP5 = N3.frac (14507783256893285975224342884688502838115530282379834710743095051664192582688920282413179056215509216366059072265625) (10628306071435711201877116787723968028648584208541472789394471371175448522922000909773988633900143691773445631861243022679449) := rfl
  have hBridge3 : q11EdgeS004G002082P08LogY = N3.frac (328216270165) (2527239525717) := rfl
  have hInt4 : (2527239525717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2527239525717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6386939620346287104364089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (328216270165 : Int) * (328216270165 : Int) * (6386939620346287104364089 : Int) = (107725920001024269127225 : Int) * 2527239525717 * 2527239525717 := rfl
  have hBridge8 : (q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogY) = N3.frac (107725920001024269127225) (6386939620346287104364089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P08LogY ^ 2) = (q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogY) := pow_two q11EdgeS004G002082P08LogY
  have hBridge10 : (q11EdgeS004G002082P08LogY ^ 2) = N3.frac (107725920001024269127225) (6386939620346287104364089) := hBridge9.trans hBridge8
  have hInt11 : (10628306071435711201877116787723968028648584208541472789394471371175448522922000909773988633900143691773445631861243022679449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6386939620346287104364089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (67882349144819739491919514466402683817859890752594814026594058061554067833474104612275168441479651076481786701986671932552713400691980825410033906961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14507783256893285975224342884688502838115530282379834710743095051664192582688920282413179056215509216366059072265625 : Int) * (107725920001024269127225 : Int) * (67882349144819739491919514466402683817859890752594814026594058061554067833474104612275168441479651076481786701986671932552713400691980825410033906961 : Int) = (1562864298524285447998647097639328252318680597575216013328785049183085267327103310050074632976892396030260279170717144512062304922119140625 : Int) * 10628306071435711201877116787723968028648584208541472789394471371175448522922000909773988633900143691773445631861243022679449 * 6386939620346287104364089 := rfl
  have hBridge15 : (q11EdgeS004G002082P08LogP5 * (q11EdgeS004G002082P08LogY ^ 2)) = N3.frac (1562864298524285447998647097639328252318680597575216013328785049183085267327103310050074632976892396030260279170717144512062304922119140625) (67882349144819739491919514466402683817859890752594814026594058061554067833474104612275168441479651076481786701986671932552713400691980825410033906961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (67882349144819739491919514466402683817859890752594814026594058061554067833474104612275168441479651076481786701986671932552713400691980825410033906961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (67882349144819739491919514466402683817859890752594814026594058061554067833474104612275168441479651076481786701986671932552713400691980825410033906961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1562864298524285447998647097639328252318680597575216013328785049183085267327103310050074632976892396030260279170717144512062304922119140625 : Int) * 67882349144819739491919514466402683817859890752594814026594058061554067833474104612275168441479651076481786701986671932552713400691980825410033906961 = (1562864298524285447998647097639328252318680597575216013328785049183085267327103310050074632976892396030260279170717144512062304922119140625 : Int) * 67882349144819739491919514466402683817859890752594814026594058061554067833474104612275168441479651076481786701986671932552713400691980825410033906961 := rfl
  have hBridge19 : (q11EdgeS004G002082P08LogP5 * (q11EdgeS004G002082P08LogY ^ 2)) = q11EdgeS004G002082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P08LogY ^ 2) 5 q11EdgeS004G002082P08LogP5 q11EdgeS004G002082P08LogP6 q11EdgeS004G002082P08LogP5_exact hBridge19
def q11EdgeS004G002082P08LogPositive : QI := ⟨((287212439077 : Rat) / 1099511627776), ((287212439093 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G002082P08LogPositive_exact : logPos q11EdgeS004G002082P08LogArgument q11EdgeS004G002082P08LogK = q11EdgeS004G002082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G002082P08LogArgument q11EdgeS004G002082P08LogK q11EdgeS004G002082P08LogDown q11EdgeS004G002082P08LogUp q11EdgeS004G002082P08LogY q11EdgeS004G002082P08LogH0 q11EdgeS004G002082P08LogP6 q11EdgeS004G002082P08LogPositive
    q11EdgeS004G002082P08LogDown_exact q11EdgeS004G002082P08LogUp_exact q11EdgeS004G002082P08LogY_exact q11EdgeS004G002082P08LogH0_exact q11EdgeS004G002082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P08LogDown = N3.frac (1427727897941) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G002082P08LogUp = N3.frac (713863948971) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G002082P08LogY = N3.frac (328216270165) (2527239525717) := rfl
  have hBridge7 : q11EdgeS004G002082P08LogH0 = N3.frac (4354644396073594019491034038073416695064534899014941149590582559268680337360996672069324816886137471430220248630997475210732) (4330050621696030489653640172776431419079052825702081506790340188256664213042296666944958332329688170722514887054580490721257) := rfl
  have hBridge8 : q11EdgeS004G002082P08LogP6 = N3.frac (1562864298524285447998647097639328252318680597575216013328785049183085267327103310050074632976892396030260279170717144512062304922119140625) (67882349144819739491919514466402683817859890752594814026594058061554067833474104612275168441479651076481786701986671932552713400691980825410033906961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1427727897941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1427727897940 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G002082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2527239525717 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2527239525716 rfl
  have hInt15 : (0 : Int) * 2527239525717 ≤ (328216270165 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 328216270165 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G002082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2527239525717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4330050621696030489653640172776431419079052825702081506790340188256664213042296666944958332329688170722514887054580490721257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10943075079505677084813836865850086474629122728156917134760496052326856558833540874230386407141208400255273848373289822462790659930066269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (328216270165 : Int) * (4354644396073594019491034038073416695064534899014941149590582559268680337360996672069324816886137471430220248630997475210732 : Int) * (10943075079505677084813836865850086474629122728156917134760496052326856558833540874230386407141208400255273848373289822462790659930066269 : Int) = (1429265141574193999923797503635515430091922808525158916725598324412666310430300226853571423708239650366271138070124938717198504419410780 : Int) * 2527239525717 * 4330050621696030489653640172776431419079052825702081506790340188256664213042296666944958332329688170722514887054580490721257 := rfl
  have hBridge21 : (q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogH0) = N3.frac (1429265141574193999923797503635515430091922808525158916725598324412666310430300226853571423708239650366271138070124938717198504419410780) (10943075079505677084813836865850086474629122728156917134760496052326856558833540874230386407141208400255273848373289822462790659930066269) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (10943075079505677084813836865850086474629122728156917134760496052326856558833540874230386407141208400255273848373289822462790659930066269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10943075079505677084813836865850086474629122728156917134760496052326856558833540874230386407141208400255273848373289822462790659930066269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1429265141574193999923797503635515430091922808525158916725598324412666310430300226853571423708239650366271138070124938717198504419410780 : Int) * (10943075079505677084813836865850086474629122728156917134760496052326856558833540874230386407141208400255273848373289822462790659930066269 : Int) = (2858530283148387999847595007271030860183845617050317833451196648825332620860600453707142847416479300732542276140249877434397008838821560 : Int) * 1 * 10943075079505677084813836865850086474629122728156917134760496052326856558833540874230386407141208400255273848373289822462790659930066269 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogH0)) = N3.frac (2858530283148387999847595007271030860183845617050317833451196648825332620860600453707142847416479300732542276140249877434397008838821560) (10943075079505677084813836865850086474629122728156917134760496052326856558833540874230386407141208400255273848373289822462790659930066269) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2527239525717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (67882349144819739491919514466402683817859890752594814026594058061554067833474104612275168441479651076481786701986671932552713400691980825410033906961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (171554955857310038981018168294008438982984141119545151987643386320372262783421141876727538868341319456234479117717554396479795227866231800814512273081006144816037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (328216270165 : Int) * (1562864298524285447998647097639328252318680597575216013328785049183085267327103310050074632976892396030260279170717144512062304922119140625 : Int) * (171554955857310038981018168294008438982984141119545151987643386320372262783421141876727538868341319456234479117717554396479795227866231800814512273081006144816037 : Int) = (512957490835680083413902014353282895392145358690090742938954754673888326649263787438261055415556932857602081303564420459968388573630865143692626953125 : Int) * 2527239525717 * 67882349144819739491919514466402683817859890752594814026594058061554067833474104612275168441479651076481786701986671932552713400691980825410033906961 := rfl
  have hBridge31 : (q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogP6) = N3.frac (512957490835680083413902014353282895392145358690090742938954754673888326649263787438261055415556932857602081303564420459968388573630865143692626953125) (171554955857310038981018168294008438982984141119545151987643386320372262783421141876727538868341319456234479117717554396479795227866231800814512273081006144816037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2527239525717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2527239525717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6386939620346287104364089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (328216270165 : Int) * (328216270165 : Int) * (6386939620346287104364089 : Int) = (107725920001024269127225 : Int) * 2527239525717 * 2527239525717 := rfl
  have hBridge36 : (q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogY) = N3.frac (107725920001024269127225) (6386939620346287104364089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G002082P08LogY ^ 2) = (q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogY) := pow_two q11EdgeS004G002082P08LogY
  have hBridge38 : (q11EdgeS004G002082P08LogY ^ 2) = N3.frac (107725920001024269127225) (6386939620346287104364089) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6386939620346287104364089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6386939620346287104364089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6386939620346287104364089 - (107725920001024269127225 : Int) * 1) * (6386939620346287104364089 : Int) = (6279213700345262835236864 : Int) * 1 * 6386939620346287104364089 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G002082P08LogY ^ 2)) = N3.frac (6279213700345262835236864) (6386939620346287104364089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (171554955857310038981018168294008438982984141119545151987643386320372262783421141876727538868341319456234479117717554396479795227866231800814512273081006144816037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6386939620346287104364089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (168661408000431781407843263623435327468368368305140954743425138314901975810534672828503497471352018520996551366945537092042561447289650393404196170314106496090112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6279213700345262835236864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (512957490835680083413902014353282895392145358690090742938954754673888326649263787438261055415556932857602081303564420459968388573630865143692626953125 : Int) * 6386939620346287104364089 * (168661408000431781407843263623435327468368368305140954743425138314901975810534672828503497471352018520996551366945537092042561447289650393404196170314106496090112 : Int) = (512957490835680083413902014353282895392145358690090742938954754673888326649263787438261055415556932857602081303564420459968388573630865143692626953125 : Int) * 171554955857310038981018168294008438982984141119545151987643386320372262783421141876727538868341319456234479117717554396479795227866231800814512273081006144816037 * (6279213700345262835236864 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogP6) / ((1 : Rat) - (q11EdgeS004G002082P08LogY ^ 2))) = N3.frac (512957490835680083413902014353282895392145358690090742938954754673888326649263787438261055415556932857602081303564420459968388573630865143692626953125) (168661408000431781407843263623435327468368368305140954743425138314901975810534672828503497471352018520996551366945537092042561447289650393404196170314106496090112) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (168661408000431781407843263623435327468368368305140954743425138314901975810534672828503497471352018520996551366945537092042561447289650393404196170314106496090112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (84330704000215890703921631811717663734184184152570477371712569157450987905267336414251748735676009260498275683472768546021280723644825196702098085157053248045056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (512957490835680083413902014353282895392145358690090742938954754673888326649263787438261055415556932857602081303564420459968388573630865143692626953125 : Int) * (84330704000215890703921631811717663734184184152570477371712569157450987905267336414251748735676009260498275683472768546021280723644825196702098085157053248045056 : Int) = (512957490835680083413902014353282895392145358690090742938954754673888326649263787438261055415556932857602081303564420459968388573630865143692626953125 : Int) * 1 * 168661408000431781407843263623435327468368368305140954743425138314901975810534672828503497471352018520996551366945537092042561447289650393404196170314106496090112 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogP6) / ((1 : Rat) - (q11EdgeS004G002082P08LogY ^ 2)))) = N3.frac (512957490835680083413902014353282895392145358690090742938954754673888326649263787438261055415556932857602081303564420459968388573630865143692626953125) (84330704000215890703921631811717663734184184152570477371712569157450987905267336414251748735676009260498275683472768546021280723644825196702098085157053248045056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS004G002082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G002082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS004G002082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G002082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((713863948971 : Int) * 1099511627776 - (1427727897941 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G002082P08LogUp - q11EdgeS004G002082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1427727897941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1427727897941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1427727897941 : Int) = (1 : Int) * 1099511627776 * (1427727897941 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G002082P08LogUp - q11EdgeS004G002082P08LogDown) / q11EdgeS004G002082P08LogDown) = N3.frac (1) (1427727897941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (10943075079505677084813836865850086474629122728156917134760496052326856558833540874230386407141208400255273848373289822462790659930066269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (84330704000215890703921631811717663734184184152570477371712569157450987905267336414251748735676009260498275683472768546021280723644825196702098085157053248045056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (927637744002374797743137949928894301076026025678275251088838260731960866957940700556769236092436101865481032518200454006234087960093077163723078936727585728495616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2858530283148387999847595007271030860183845617050317833451196648825332620860600453707142847416479300732542276140249877434397008838821560 : Int) * 84330704000215890703921631811717663734184184152570477371712569157450987905267336414251748735676009260498275683472768546021280723644825196702098085157053248045056 - (512957490835680083413902014353282895392145358690090742938954754673888326649263787438261055415556932857602081303564420459968388573630865143692626953125 : Int) * 10943075079505677084813836865850086474629122728156917134760496052326856558833540874230386407141208400255273848373289822462790659930066269) * (927637744002374797743137949928894301076026025678275251088838260731960866957940700556769236092436101865481032518200454006234087960093077163723078936727585728495616 : Int) = (242315853971119415579147190712685911749432848405279493268341474584479314325761861602873152553281760686996876095601012182521863512152633943893322623464717708351465 : Int) * 10943075079505677084813836865850086474629122728156917134760496052326856558833540874230386407141208400255273848373289822462790659930066269 * 84330704000215890703921631811717663734184184152570477371712569157450987905267336414251748735676009260498275683472768546021280723644825196702098085157053248045056 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogP6) / ((1 : Rat) - (q11EdgeS004G002082P08LogY ^ 2))))) = N3.frac (242315853971119415579147190712685911749432848405279493268341474584479314325761861602873152553281760686996876095601012182521863512152633943893322623464717708351465) (927637744002374797743137949928894301076026025678275251088838260731960866957940700556769236092436101865481032518200454006234087960093077163723078936727585728495616) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G002082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (927637744002374797743137949928894301076026025678275251088838260731960866957940700556769236092436101865481032518200454006234087960093077163723078936727585728495616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (927637744002374797743137949928894301076026025678275251088838260731960866957940700556769236092436101865481032518200454006234087960093077163723078936727585728495616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((242315853971119415579147190712685911749432848405279493268341474584479314325761861602873152553281760686996876095601012182521863512152633943893322623464717708351465 : Int) * 1 + (0 : Int) * 927637744002374797743137949928894301076026025678275251088838260731960866957940700556769236092436101865481032518200454006234087960093077163723078936727585728495616) * (927637744002374797743137949928894301076026025678275251088838260731960866957940700556769236092436101865481032518200454006234087960093077163723078936727585728495616 : Int) = (242315853971119415579147190712685911749432848405279493268341474584479314325761861602873152553281760686996876095601012182521863512152633943893322623464717708351465 : Int) * 927637744002374797743137949928894301076026025678275251088838260731960866957940700556769236092436101865481032518200454006234087960093077163723078936727585728495616 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogP6) / ((1 : Rat) - (q11EdgeS004G002082P08LogY ^ 2))))) + ((q11EdgeS004G002082P08LogK : Rat) * L2.lo)) = N3.frac (242315853971119415579147190712685911749432848405279493268341474584479314325761861602873152553281760686996876095601012182521863512152633943893322623464717708351465) (927637744002374797743137949928894301076026025678275251088838260731960866957940700556769236092436101865481032518200454006234087960093077163723078936727585728495616) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (10943075079505677084813836865850086474629122728156917134760496052326856558833540874230386407141208400255273848373289822462790659930066269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (84330704000215890703921631811717663734184184152570477371712569157450987905267336414251748735676009260498275683472768546021280723644825196702098085157053248045056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (927637744002374797743137949928894301076026025678275251088838260731960866957940700556769236092436101865481032518200454006234087960093077163723078936727585728495616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2858530283148387999847595007271030860183845617050317833451196648825332620860600453707142847416479300732542276140249877434397008838821560 : Int) * 84330704000215890703921631811717663734184184152570477371712569157450987905267336414251748735676009260498275683472768546021280723644825196702098085157053248045056 + (512957490835680083413902014353282895392145358690090742938954754673888326649263787438261055415556932857602081303564420459968388573630865143692626953125 : Int) * 10943075079505677084813836865850086474629122728156917134760496052326856558833540874230386407141208400255273848373289822462790659930066269) * (927637744002374797743137949928894301076026025678275251088838260731960866957940700556769236092436101865481032518200454006234087960093077163723078936727585728495616 : Int) = (242315853982404480377532152547791756065205072103906691159523470929136318928587404789156955876923503906139128618468257971200280762271938492513201656625955501320215 : Int) * 10943075079505677084813836865850086474629122728156917134760496052326856558833540874230386407141208400255273848373289822462790659930066269 * 84330704000215890703921631811717663734184184152570477371712569157450987905267336414251748735676009260498275683472768546021280723644825196702098085157053248045056 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogP6) / ((1 : Rat) - (q11EdgeS004G002082P08LogY ^ 2))))) = N3.frac (242315853982404480377532152547791756065205072103906691159523470929136318928587404789156955876923503906139128618468257971200280762271938492513201656625955501320215) (927637744002374797743137949928894301076026025678275251088838260731960866957940700556769236092436101865481032518200454006234087960093077163723078936727585728495616) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (927637744002374797743137949928894301076026025678275251088838260731960866957940700556769236092436101865481032518200454006234087960093077163723078936727585728495616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1427727897941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (927637744002374797743137949928894301076026025678275251088838260731960866957940700556769236092436101865481032518200454006234087960093077163723078936727585728495616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((242315853982404480377532152547791756065205072103906691159523470929136318928587404789156955876923503906139128618468257971200280762271938492513201656625955501320215 : Int) * 1427727897941 + (1 : Int) * 927637744002374797743137949928894301076026025678275251088838260731960866957940700556769236092436101865481032518200454006234087960093077163723078936727585728495616) * (927637744002374797743137949928894301076026025678275251088838260731960866957940700556769236092436101865481032518200454006234087960093077163723078936727585728495616 : Int) = (242315853983054210445383434999755417011049215227095021874586928184124819712772741492036789612599851547626022511686283309679772986200257450928528423400549520058391 : Int) * 927637744002374797743137949928894301076026025678275251088838260731960866957940700556769236092436101865481032518200454006234087960093077163723078936727585728495616 * 1427727897941 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogP6) / ((1 : Rat) - (q11EdgeS004G002082P08LogY ^ 2))))) + ((q11EdgeS004G002082P08LogUp - q11EdgeS004G002082P08LogDown) / q11EdgeS004G002082P08LogDown)) = N3.frac (242315853983054210445383434999755417011049215227095021874586928184124819712772741492036789612599851547626022511686283309679772986200257450928528423400549520058391) (927637744002374797743137949928894301076026025678275251088838260731960866957940700556769236092436101865481032518200454006234087960093077163723078936727585728495616) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G002082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (927637744002374797743137949928894301076026025678275251088838260731960866957940700556769236092436101865481032518200454006234087960093077163723078936727585728495616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (927637744002374797743137949928894301076026025678275251088838260731960866957940700556769236092436101865481032518200454006234087960093077163723078936727585728495616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((242315853983054210445383434999755417011049215227095021874586928184124819712772741492036789612599851547626022511686283309679772986200257450928528423400549520058391 : Int) * 1 + (0 : Int) * 927637744002374797743137949928894301076026025678275251088838260731960866957940700556769236092436101865481032518200454006234087960093077163723078936727585728495616) * (927637744002374797743137949928894301076026025678275251088838260731960866957940700556769236092436101865481032518200454006234087960093077163723078936727585728495616 : Int) = (242315853983054210445383434999755417011049215227095021874586928184124819712772741492036789612599851547626022511686283309679772986200257450928528423400549520058391 : Int) * 927637744002374797743137949928894301076026025678275251088838260731960866957940700556769236092436101865481032518200454006234087960093077163723078936727585728495616 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogP6) / ((1 : Rat) - (q11EdgeS004G002082P08LogY ^ 2))))) + ((q11EdgeS004G002082P08LogUp - q11EdgeS004G002082P08LogDown) / q11EdgeS004G002082P08LogDown)) + ((q11EdgeS004G002082P08LogK : Rat) * L2.hi)) = N3.frac (242315853983054210445383434999755417011049215227095021874586928184124819712772741492036789612599851547626022511686283309679772986200257450928528423400549520058391) (927637744002374797743137949928894301076026025678275251088838260731960866957940700556769236092436101865481032518200454006234087960093077163723078936727585728495616) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (927637744002374797743137949928894301076026025678275251088838260731960866957940700556769236092436101865481032518200454006234087960093077163723078936727585728495616 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (287212439077 : Int) * 927637744002374797743137949928894301076026025678275251088838260731960866957940700556769236092436101865481032518200454006234087960093077163723078936727585728495616 ≤ (242315853971119415579147190712685911749432848405279493268341474584479314325761861602873152553281760686996876095601012182521863512152633943893322623464717708351465 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 909228576184735883643565430870974549505033239916732213008032191813134602275308241160965816176382171468548507898572000516950773280743049009084846623009938402705408 rfl
  have hInt114 : (242315853971119415579147190712685911749432848405279493268341474584479314325761861602873152553281760686996876095601012182521863512152633943893322623464717708351465 : Int) * 1099511627776 < ((287212439077 : Int)+1) * 927637744002374797743137949928894301076026025678275251088838260731960866957940700556769236092436101865481032518200454006234087960093077163723078936727585728495616 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18409167817638914099572519057919751570992785761543038080806068918826264682632459395803419916053930396932524619628453489283314679350028154638232313717647325790207 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogP6) / ((1 : Rat) - (q11EdgeS004G002082P08LogY ^ 2))))) + ((q11EdgeS004G002082P08LogK : Rat) * L2.lo))) = N3.frac (287212439077) 1099511627776 := root129_rdn_cert (287212439077 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (927637744002374797743137949928894301076026025678275251088838260731960866957940700556769236092436101865481032518200454006234087960093077163723078936727585728495616 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((287212439093 : Int)-1) * 927637744002374797743137949928894301076026025678275251088838260731960866957940700556769236092436101865481032518200454006234087960093077163723078936727585728495616 < (242315853983054210445383434999755417011049215227095021874586928184124819712772741492036789612599851547626022511686283309679772986200257450928528423400549520058391 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117108146697175056141068540988368250462154460189434693821166525468230991862530779128739225524862170905686066765252516826794003444027808379841294210541491788447743 rfl
  have hInt118 : (242315853983054210445383434999755417011049215227095021874586928184124819712772741492036789612599851547626022511686283309679772986200257450928528423400549520058391 : Int) * 1099511627776 ≤ (287212439093 : Int) * 927637744002374797743137949928894301076026025678275251088838260731960866957940700556769236092436101865481032518200454006234087960093077163723078936727585728495616 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 810529597305199741602069408940526050613871565488840557267671735263729875095409921428030010567573930959794965752947937179440084516065268783881784726186093940047872 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogP6) / ((1 : Rat) - (q11EdgeS004G002082P08LogY ^ 2))))) + ((q11EdgeS004G002082P08LogUp - q11EdgeS004G002082P08LogDown) / q11EdgeS004G002082P08LogDown)) + ((q11EdgeS004G002082P08LogK : Rat) * L2.hi))) = N3.frac (287212439093) 1099511627776 := root129_rup_cert (287212439093 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G002082P08LogPositive.lo = N3.frac (287212439077) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G002082P08LogPositive.hi = N3.frac (287212439093) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (287212439077 : Int) * 1099511627776 = (287212439077 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogP6) / ((1 : Rat) - (q11EdgeS004G002082P08LogY ^ 2))))) + ((q11EdgeS004G002082P08LogK : Rat) * L2.lo))) = q11EdgeS004G002082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (287212439093 : Int) * 1099511627776 = (287212439093 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G002082P08LogY * q11EdgeS004G002082P08LogP6) / ((1 : Rat) - (q11EdgeS004G002082P08LogY ^ 2))))) + ((q11EdgeS004G002082P08LogUp - q11EdgeS004G002082P08LogDown) / q11EdgeS004G002082P08LogDown)) + ((q11EdgeS004G002082P08LogK : Rat) * L2.hi))) = q11EdgeS004G002082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G002082P08LogValue : QI := ⟨((287212439077 : Rat) / 1099511627776), ((287212439093 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G002082P08LogValue_exact : logI q11EdgeS004G002082P08LogArgument = q11EdgeS004G002082P08LogValue := by
  refine q11LogI082_exact q11EdgeS004G002082P08LogArgument q11EdgeS004G002082P08LogK q11EdgeS004G002082P08LogPositive q11EdgeS004G002082P08LogValue q11EdgeS004G002082P08LogK_exact q11EdgeS004G002082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P08LogArgument = N3.frac (59601261397153102765914983514412585441121) (45899698416464698554626229918678025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (45899698416464698554626229918678025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45899698416464698554626229918678024999999 rfl
  have hInt7 : (0 : Int) * 45899698416464698554626229918678025000000 < (59601261397153102765914983514412585441121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59601261397153102765914983514412585441120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G002082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G002082P08LogPositive.lo = N3.frac (287212439077) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G002082P08LogPositive.hi = N3.frac (287212439093) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G002082P08LogValue.lo = N3.frac (287212439077) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G002082P08LogValue.hi = N3.frac (287212439093) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (287212439077 : Int) * 1099511627776 = (287212439077 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G002082P08LogPositive.lo = q11EdgeS004G002082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (287212439093 : Int) * 1099511627776 = (287212439093 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G002082P08LogPositive.hi = q11EdgeS004G002082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G002082P08AtanMagnitude : Rat := ((211338142942990690511 : Rat) / 122218864070000000000)
def q11EdgeS004G002082P08AtanReduced : Rat := ((122218864070000000000 : Rat) / 211338142942990690511)
def q11EdgeS004G002082P08AtanRatio : Rat := ((33099585197009309489 : Rat) / 544895149955981381022)
def q11EdgeS004G002082P08AtanDown : Rat := ((33394845597 : Rat) / 549755813888)
def q11EdgeS004G002082P08AtanUp : Rat := ((66789691195 : Rat) / 1099511627776)
def q11EdgeS004G002082P08AtanIndex : Nat := 2
theorem q11EdgeS004G002082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G002082P08AtanArgument = q11EdgeS004G002082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS004G002082P08AtanArgument = N3.frac (211338142942990690511) (122218864070000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt5 : (0 : Int) * 122218864070000000000 ≤ (211338142942990690511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 211338142942990690511 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G002082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G002082P08AtanMagnitude = N3.frac (211338142942990690511) (122218864070000000000) := rfl
  have hInt8 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (211338142942990690511 : Int) * 122218864070000000000 = (211338142942990690511 : Int) * 122218864070000000000 := rfl
  have hBridge11 : q11EdgeS004G002082P08AtanArgument = q11EdgeS004G002082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G002082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS004G002082P08AtanMagnitude = q11EdgeS004G002082P08AtanReduced := by
  have hBridge1 : q11EdgeS004G002082P08AtanMagnitude = N3.frac (211338142942990690511) (122218864070000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt5 : (1 : Int) * 122218864070000000000 < (211338142942990690511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89119278872990690510 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G002082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (211338142942990690511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (211338142942990690511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 122218864070000000000 * (211338142942990690511 : Int) = (122218864070000000000 : Int) * 1 * (211338142942990690511 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G002082P08AtanMagnitude) = N3.frac (122218864070000000000) (211338142942990690511) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G002082P08AtanReduced = N3.frac (122218864070000000000) (211338142942990690511) := rfl
  have hInt14 : (211338142942990690511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (211338142942990690511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (122218864070000000000 : Int) * 211338142942990690511 = (122218864070000000000 : Int) * 211338142942990690511 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G002082P08AtanMagnitude) = q11EdgeS004G002082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G002082P08AtanIndex_exact : atIdx q11EdgeS004G002082P08AtanReduced = q11EdgeS004G002082P08AtanIndex := by
  have hBridge1 : q11EdgeS004G002082P08AtanReduced = N3.frac (122218864070000000000) (211338142942990690511) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (211338142942990690511 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211338142942990690510 rfl
  have hInt12 : (1 : Int) * 211338142942990690511 ≤ (122218864070000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 766412769617009309489 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G002082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (211338142942990690511 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211338142942990690510 rfl
  have hInt24 : (3 : Int) * 211338142942990690511 ≤ (122218864070000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 343736483731027928467 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G002082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (211338142942990690511 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211338142942990690510 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (122218864070000000000 : Int) * 8 < (5 : Int) * 211338142942990690511 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78939802154953452554 rfl
  have hBridge37 : q11EdgeS004G002082P08AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G002082P08AtanIndex]
theorem q11EdgeS004G002082P08AtanRatio_exact : (q11EdgeS004G002082P08AtanReduced - (q11EdgeS004G002082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS004G002082P08AtanReduced * ((q11EdgeS004G002082P08AtanIndex : Rat) / 4)) = q11EdgeS004G002082P08AtanRatio := by
  have hBridge1 : q11EdgeS004G002082P08AtanReduced = N3.frac (122218864070000000000) (211338142942990690511) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G002082P08AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G002082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G002082P08AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G002082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (211338142942990690511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (422676285885981381022 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((122218864070000000000 : Int) * 2 - (1 : Int) * 211338142942990690511) * (422676285885981381022 : Int) = (33099585197009309489 : Int) * 211338142942990690511 * 2 := rfl
  have hBridge16 : (q11EdgeS004G002082P08AtanReduced - ((q11EdgeS004G002082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (33099585197009309489) (422676285885981381022) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (211338142942990690511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (211338142942990690511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (122218864070000000000 : Int) * (1 : Int) * (211338142942990690511 : Int) = (61109432035000000000 : Int) * 211338142942990690511 * 2 := rfl
  have hBridge22 : (q11EdgeS004G002082P08AtanReduced * ((q11EdgeS004G002082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (61109432035000000000) (211338142942990690511) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (211338142942990690511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211338142942990690511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 211338142942990690511 + (61109432035000000000 : Int) * 1) * (211338142942990690511 : Int) = (272447574977990690511 : Int) * 1 * 211338142942990690511 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G002082P08AtanReduced * ((q11EdgeS004G002082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (272447574977990690511) (211338142942990690511) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (422676285885981381022 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (211338142942990690511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (544895149955981381022 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (272447574977990690511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (33099585197009309489 : Int) * 211338142942990690511 * (544895149955981381022 : Int) = (33099585197009309489 : Int) * 422676285885981381022 * (272447574977990690511 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G002082P08AtanReduced - ((q11EdgeS004G002082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G002082P08AtanReduced * ((q11EdgeS004G002082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (33099585197009309489) (544895149955981381022) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G002082P08AtanRatio = N3.frac (33099585197009309489) (544895149955981381022) := rfl
  have hInt35 : (544895149955981381022 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (544895149955981381022 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (33099585197009309489 : Int) * 544895149955981381022 = (33099585197009309489 : Int) * 544895149955981381022 := rfl
  have hBridge38 : ((q11EdgeS004G002082P08AtanReduced - ((q11EdgeS004G002082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G002082P08AtanReduced * ((q11EdgeS004G002082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G002082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G002082P08AtanDown_exact : rdn q11EdgeS004G002082P08AtanRatio = q11EdgeS004G002082P08AtanDown := by
  have hBridge1 : q11EdgeS004G002082P08AtanRatio = N3.frac (33099585197009309489) (544895149955981381022) := rfl
  have hInt2 : 0 < (544895149955981381022 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (66789691194 : Int) * 544895149955981381022 ≤ (33099585197009309489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5780391603120646196 rfl
  have hInt4 : (33099585197009309489 : Int) * 1099511627776 < ((66789691194 : Int)+1) * 544895149955981381022 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 539114758352860734825 rfl
  have hBridge5 : (rdn q11EdgeS004G002082P08AtanRatio) = N3.frac (66789691194) 1099511627776 := root129_rdn_cert (66789691194 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G002082P08AtanDown = N3.frac (33394845597) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (66789691194 : Int) * 549755813888 = (33394845597 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G002082P08AtanRatio) = q11EdgeS004G002082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G002082P08AtanUp_exact : rup q11EdgeS004G002082P08AtanRatio = q11EdgeS004G002082P08AtanUp := by
  have hBridge1 : q11EdgeS004G002082P08AtanRatio = N3.frac (33099585197009309489) (544895149955981381022) := rfl
  have hInt2 : 0 < (544895149955981381022 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((66789691195 : Int)-1) * 544895149955981381022 < (33099585197009309489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5780391603120646195 rfl
  have hInt4 : (33099585197009309489 : Int) * 1099511627776 ≤ (66789691195 : Int) * 544895149955981381022 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 539114758352860734826 rfl
  have hBridge5 : (rup q11EdgeS004G002082P08AtanRatio) = N3.frac (66789691195) 1099511627776 := root129_rup_cert (66789691195 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G002082P08AtanUp = N3.frac (66789691195) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (66789691195 : Int) * 1099511627776 = (66789691195 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G002082P08AtanRatio) = q11EdgeS004G002082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G002082P08AtanH0 : Rat := ((969673924697163306874891691952510632511325338305768936456735907028855709774172012589548774123809882124897471755386726693 : Rat) / (385 * 2 ^ 390))
def q11EdgeS004G002082P08AtanH1 : Rat := ((3205230975579850084054280561573529274961078965787766992455545449537196407481250312712342992829449 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS004G002082P08AtanH2 : Rat := ((2120151160416631757624047137848059528382035739108460587510859032942262293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS004G002082P08AtanH3 : Rat := ((1001907403653988322129365604754404334174443611575 : Rat) / (77 * 2 ^ 156))
def q11EdgeS004G002082P08AtanH4 : Rat := ((3314509062528202997864303 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G002082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G002082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G002082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G002082P08AtanP1 : Rat := ((1115215712447470286409 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G002082P08AtanP2 : Rat := ((1243706085289718732313143373634952490115281 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G002082P08AtanP3 : Rat := ((1387000567981627920529546217277600237825598752660064530497515929 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G002082P08AtanP4 : Rat := ((1546804826586677125716622022387572787670054767454132948589445167069222016012669708961 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G002082P08AtanP5 : Rat := ((1725021046699046859241740130239862682083048953866409254189254249954144085336510481133772094073497343811049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G002082P08AtanP6 : Rat := ((1923770575581358454678616461596634556427457398437515577404628138008110445796246624795043895275465710585947351933318839608733041 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G002082P08AtanH6_exact : hsum (-q11EdgeS004G002082P08AtanDown ^ 2) 6 0 = q11EdgeS004G002082P08AtanH6 := by
  have hBridge1 : q11EdgeS004G002082P08AtanDown = N3.frac (33394845597) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33394845597 : Int) * (33394845597 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1115215712447470286409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G002082P08AtanDown * q11EdgeS004G002082P08AtanDown) = N3.frac (1115215712447470286409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P08AtanDown ^ 2) = (q11EdgeS004G002082P08AtanDown * q11EdgeS004G002082P08AtanDown) := pow_two q11EdgeS004G002082P08AtanDown
  have hBridge8 : (q11EdgeS004G002082P08AtanDown ^ 2) = N3.frac (1115215712447470286409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P08AtanDown ^ 2)) = N3.frac (-1115215712447470286409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1115215712447470286409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G002082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G002082P08AtanH5_exact : hsum (-q11EdgeS004G002082P08AtanDown ^ 2) 5 1 = q11EdgeS004G002082P08AtanH5 := by
  have hBridge1 : q11EdgeS004G002082P08AtanDown = N3.frac (33394845597) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33394845597 : Int) * (33394845597 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1115215712447470286409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G002082P08AtanDown * q11EdgeS004G002082P08AtanDown) = N3.frac (1115215712447470286409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P08AtanDown ^ 2) = (q11EdgeS004G002082P08AtanDown * q11EdgeS004G002082P08AtanDown) := pow_two q11EdgeS004G002082P08AtanDown
  have hBridge8 : (q11EdgeS004G002082P08AtanDown ^ 2) = N3.frac (1115215712447470286409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P08AtanDown ^ 2)) = N3.frac (-1115215712447470286409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1115215712447470286409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1115215712447470286409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P08AtanDown ^ 2)) * q11EdgeS004G002082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G002082P08AtanDown ^ 2)) * q11EdgeS004G002082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G002082P08AtanDown ^ 2)) * q11EdgeS004G002082P08AtanH6)) = q11EdgeS004G002082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P08AtanDown ^ 2) 5 0 q11EdgeS004G002082P08AtanH6 q11EdgeS004G002082P08AtanH5 q11EdgeS004G002082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a6cfc6174f9c2484 : q11EdgeS004G002082P08AtanH4 = N3.frac (3314509062528202997864303) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G002082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P08AtanH4_exact : hsum (-q11EdgeS004G002082P08AtanDown ^ 2) 4 2 = q11EdgeS004G002082P08AtanH4 := by
  have hBridge1 : q11EdgeS004G002082P08AtanDown = N3.frac (33394845597) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33394845597 : Int) * (33394845597 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1115215712447470286409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G002082P08AtanDown * q11EdgeS004G002082P08AtanDown) = N3.frac (1115215712447470286409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P08AtanDown ^ 2) = (q11EdgeS004G002082P08AtanDown * q11EdgeS004G002082P08AtanDown) := pow_two q11EdgeS004G002082P08AtanDown
  have hBridge8 : (q11EdgeS004G002082P08AtanDown ^ 2) = N3.frac (1115215712447470286409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P08AtanDown ^ 2)) = N3.frac (-1115215712447470286409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1115215712447470286409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P08AtanH4 = N3.frac (3314509062528202997864303) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a6cfc6174f9c2484
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1115215712447470286409 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1115215712447470286409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P08AtanDown ^ 2)) * q11EdgeS004G002082P08AtanH5) = N3.frac (-1115215712447470286409) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1115215712447470286409 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3314509062528202997864303 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G002082P08AtanDown ^ 2)) * q11EdgeS004G002082P08AtanH5)) = N3.frac (3314509062528202997864303) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3314509062528202997864303 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3314509062528202997864303 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G002082P08AtanDown ^ 2)) * q11EdgeS004G002082P08AtanH5)) = q11EdgeS004G002082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P08AtanDown ^ 2) 4 1 q11EdgeS004G002082P08AtanH5 q11EdgeS004G002082P08AtanH4 q11EdgeS004G002082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_890cbd232dbecce6 : q11EdgeS004G002082P08AtanH3 = N3.frac (1001907403653988322129365604754404334174443611575) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G002082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P08AtanH3_exact : hsum (-q11EdgeS004G002082P08AtanDown ^ 2) 3 3 = q11EdgeS004G002082P08AtanH3 := by
  have hBridge1 : q11EdgeS004G002082P08AtanDown = N3.frac (33394845597) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33394845597 : Int) * (33394845597 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1115215712447470286409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G002082P08AtanDown * q11EdgeS004G002082P08AtanDown) = N3.frac (1115215712447470286409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P08AtanDown ^ 2) = (q11EdgeS004G002082P08AtanDown * q11EdgeS004G002082P08AtanDown) := pow_two q11EdgeS004G002082P08AtanDown
  have hBridge8 : (q11EdgeS004G002082P08AtanDown ^ 2) = N3.frac (1115215712447470286409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P08AtanDown ^ 2)) = N3.frac (-1115215712447470286409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1115215712447470286409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P08AtanH3 = N3.frac (1001907403653988322129365604754404334174443611575) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_890cbd232dbecce6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P08AtanH4 = N3.frac (3314509062528202997864303) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a6cfc6174f9c2484
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1115215712447470286409 : Int) * (3314509062528202997864303 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-410710287286776305095388248291463119858573103 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P08AtanDown ^ 2)) * q11EdgeS004G002082P08AtanH4) = N3.frac (-410710287286776305095388248291463119858573103) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-410710287286776305095388248291463119858573103 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1001907403653988322129365604754404334174443611575 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G002082P08AtanDown ^ 2)) * q11EdgeS004G002082P08AtanH4)) = N3.frac (1001907403653988322129365604754404334174443611575) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1001907403653988322129365604754404334174443611575 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1001907403653988322129365604754404334174443611575 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G002082P08AtanDown ^ 2)) * q11EdgeS004G002082P08AtanH4)) = q11EdgeS004G002082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P08AtanDown ^ 2) 3 2 q11EdgeS004G002082P08AtanH4 q11EdgeS004G002082P08AtanH3 q11EdgeS004G002082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ddd73782c2930438 : q11EdgeS004G002082P08AtanH2 = N3.frac (2120151160416631757624047137848059528382035739108460587510859032942262293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G002082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P08AtanH2_exact : hsum (-q11EdgeS004G002082P08AtanDown ^ 2) 2 4 = q11EdgeS004G002082P08AtanH2 := by
  have hBridge1 : q11EdgeS004G002082P08AtanDown = N3.frac (33394845597) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33394845597 : Int) * (33394845597 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1115215712447470286409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G002082P08AtanDown * q11EdgeS004G002082P08AtanDown) = N3.frac (1115215712447470286409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P08AtanDown ^ 2) = (q11EdgeS004G002082P08AtanDown * q11EdgeS004G002082P08AtanDown) := pow_two q11EdgeS004G002082P08AtanDown
  have hBridge8 : (q11EdgeS004G002082P08AtanDown ^ 2) = N3.frac (1115215712447470286409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P08AtanDown ^ 2)) = N3.frac (-1115215712447470286409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1115215712447470286409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P08AtanH2 = N3.frac (2120151160416631757624047137848059528382035739108460587510859032942262293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ddd73782c2930438
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P08AtanH3 = N3.frac (1001907403653988322129365604754404334174443611575) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_890cbd232dbecce6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1115215712447470286409 : Int) * (1001907403653988322129365604754404334174443611575 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-1117342878972377781171533546652862194581164864003694295839685597584175 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P08AtanDown ^ 2)) * q11EdgeS004G002082P08AtanH3) = N3.frac (-1117342878972377781171533546652862194581164864003694295839685597584175) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-1117342878972377781171533546652862194581164864003694295839685597584175 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2120151160416631757624047137848059528382035739108460587510859032942262293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G002082P08AtanDown ^ 2)) * q11EdgeS004G002082P08AtanH3)) = N3.frac (2120151160416631757624047137848059528382035739108460587510859032942262293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2120151160416631757624047137848059528382035739108460587510859032942262293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2120151160416631757624047137848059528382035739108460587510859032942262293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G002082P08AtanDown ^ 2)) * q11EdgeS004G002082P08AtanH3)) = q11EdgeS004G002082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P08AtanDown ^ 2) 2 3 q11EdgeS004G002082P08AtanH3 q11EdgeS004G002082P08AtanH2 q11EdgeS004G002082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a6438106f33153ff : q11EdgeS004G002082P08AtanH1 = N3.frac (3205230975579850084054280561573529274961078965787766992455545449537196407481250312712342992829449) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G002082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P08AtanH1_exact : hsum (-q11EdgeS004G002082P08AtanDown ^ 2) 1 5 = q11EdgeS004G002082P08AtanH1 := by
  have hBridge1 : q11EdgeS004G002082P08AtanDown = N3.frac (33394845597) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33394845597 : Int) * (33394845597 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1115215712447470286409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G002082P08AtanDown * q11EdgeS004G002082P08AtanDown) = N3.frac (1115215712447470286409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P08AtanDown ^ 2) = (q11EdgeS004G002082P08AtanDown * q11EdgeS004G002082P08AtanDown) := pow_two q11EdgeS004G002082P08AtanDown
  have hBridge8 : (q11EdgeS004G002082P08AtanDown ^ 2) = N3.frac (1115215712447470286409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P08AtanDown ^ 2)) = N3.frac (-1115215712447470286409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1115215712447470286409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P08AtanH1 = N3.frac (3205230975579850084054280561573529274961078965787766992455545449537196407481250312712342992829449) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a6438106f33153ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P08AtanH2 = N3.frac (2120151160416631757624047137848059528382035739108460587510859032942262293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ddd73782c2930438
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1115215712447470286409 : Int) * (2120151160416631757624047137848059528382035739108460587510859032942262293 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-2364425886860364849202517073507903296881544095889279115874197825562908997847046490209111075837 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P08AtanDown ^ 2)) * q11EdgeS004G002082P08AtanH2) = N3.frac (-2364425886860364849202517073507903296881544095889279115874197825562908997847046490209111075837) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-2364425886860364849202517073507903296881544095889279115874197825562908997847046490209111075837 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3205230975579850084054280561573529274961078965787766992455545449537196407481250312712342992829449 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G002082P08AtanDown ^ 2)) * q11EdgeS004G002082P08AtanH2)) = N3.frac (3205230975579850084054280561573529274961078965787766992455545449537196407481250312712342992829449) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3205230975579850084054280561573529274961078965787766992455545449537196407481250312712342992829449 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3205230975579850084054280561573529274961078965787766992455545449537196407481250312712342992829449 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G002082P08AtanDown ^ 2)) * q11EdgeS004G002082P08AtanH2)) = q11EdgeS004G002082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P08AtanDown ^ 2) 1 4 q11EdgeS004G002082P08AtanH2 q11EdgeS004G002082P08AtanH1 q11EdgeS004G002082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_611cadced0f4934e : q11EdgeS004G002082P08AtanH0 = N3.frac (969673924697163306874891691952510632511325338305768936456735907028855709774172012589548774123809882124897471755386726693) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G002082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P08AtanH0_exact : hsum (-q11EdgeS004G002082P08AtanDown ^ 2) 0 6 = q11EdgeS004G002082P08AtanH0 := by
  have hBridge1 : q11EdgeS004G002082P08AtanDown = N3.frac (33394845597) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33394845597 : Int) * (33394845597 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1115215712447470286409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G002082P08AtanDown * q11EdgeS004G002082P08AtanDown) = N3.frac (1115215712447470286409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P08AtanDown ^ 2) = (q11EdgeS004G002082P08AtanDown * q11EdgeS004G002082P08AtanDown) := pow_two q11EdgeS004G002082P08AtanDown
  have hBridge8 : (q11EdgeS004G002082P08AtanDown ^ 2) = N3.frac (1115215712447470286409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P08AtanDown ^ 2)) = N3.frac (-1115215712447470286409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1115215712447470286409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P08AtanH0 = N3.frac (969673924697163306874891691952510632511325338305768936456735907028855709774172012589548774123809882124897471755386726693) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_611cadced0f4934e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P08AtanH1 = N3.frac (3205230975579850084054280561573529274961078965787766992455545449537196407481250312712342992829449) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a6438106f33153ff
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1115215712447470286409 : Int) * (3205230975579850084054280561573529274961078965787766992455545449537196407481250312712342992829449 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-1191507981996660915663856115028011645839437318499669441510042451758874675519256875698746396554439264577841925773219547 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P08AtanDown ^ 2)) * q11EdgeS004G002082P08AtanH1) = N3.frac (-1191507981996660915663856115028011645839437318499669441510042451758874675519256875698746396554439264577841925773219547) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-1191507981996660915663856115028011645839437318499669441510042451758874675519256875698746396554439264577841925773219547 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (969673924697163306874891691952510632511325338305768936456735907028855709774172012589548774123809882124897471755386726693 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G002082P08AtanDown ^ 2)) * q11EdgeS004G002082P08AtanH1)) = N3.frac (969673924697163306874891691952510632511325338305768936456735907028855709774172012589548774123809882124897471755386726693) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (969673924697163306874891691952510632511325338305768936456735907028855709774172012589548774123809882124897471755386726693 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (969673924697163306874891691952510632511325338305768936456735907028855709774172012589548774123809882124897471755386726693 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G002082P08AtanDown ^ 2)) * q11EdgeS004G002082P08AtanH1)) = q11EdgeS004G002082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P08AtanDown ^ 2) 0 5 q11EdgeS004G002082P08AtanH1 q11EdgeS004G002082P08AtanH0 q11EdgeS004G002082P08AtanH1_exact hBridge33
theorem q11EdgeS004G002082P08AtanP0_exact : (q11EdgeS004G002082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G002082P08AtanP0 := by
  have hBridge1 : q11EdgeS004G002082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G002082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fa278cdc3c91660b : q11EdgeS004G002082P08AtanP1 = N3.frac (1115215712447470286409) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G002082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P08AtanP1_exact : (q11EdgeS004G002082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G002082P08AtanP1 := by
  have hBridge1 : q11EdgeS004G002082P08AtanP1 = N3.frac (1115215712447470286409) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fa278cdc3c91660b
  have hBridge2 : q11EdgeS004G002082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G002082P08AtanDown = N3.frac (33394845597) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33394845597 : Int) * (33394845597 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1115215712447470286409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G002082P08AtanDown * q11EdgeS004G002082P08AtanDown) = N3.frac (1115215712447470286409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P08AtanDown ^ 2) = (q11EdgeS004G002082P08AtanDown * q11EdgeS004G002082P08AtanDown) := pow_two q11EdgeS004G002082P08AtanDown
  have hBridge10 : (q11EdgeS004G002082P08AtanDown ^ 2) = N3.frac (1115215712447470286409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1115215712447470286409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1115215712447470286409 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P08AtanP0 * (q11EdgeS004G002082P08AtanDown ^ 2)) = N3.frac (1115215712447470286409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1115215712447470286409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1115215712447470286409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P08AtanP0 * (q11EdgeS004G002082P08AtanDown ^ 2)) = q11EdgeS004G002082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P08AtanDown ^ 2) 0 q11EdgeS004G002082P08AtanP0 q11EdgeS004G002082P08AtanP1 q11EdgeS004G002082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1a0c8575787bbc36 : q11EdgeS004G002082P08AtanP2 = N3.frac (1243706085289718732313143373634952490115281) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G002082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P08AtanP2_exact : (q11EdgeS004G002082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G002082P08AtanP2 := by
  have hBridge1 : q11EdgeS004G002082P08AtanP2 = N3.frac (1243706085289718732313143373634952490115281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1a0c8575787bbc36
  have hBridge2 : q11EdgeS004G002082P08AtanP1 = N3.frac (1115215712447470286409) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fa278cdc3c91660b
  have hBridge3 : q11EdgeS004G002082P08AtanDown = N3.frac (33394845597) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33394845597 : Int) * (33394845597 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1115215712447470286409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G002082P08AtanDown * q11EdgeS004G002082P08AtanDown) = N3.frac (1115215712447470286409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P08AtanDown ^ 2) = (q11EdgeS004G002082P08AtanDown * q11EdgeS004G002082P08AtanDown) := pow_two q11EdgeS004G002082P08AtanDown
  have hBridge10 : (q11EdgeS004G002082P08AtanDown ^ 2) = N3.frac (1115215712447470286409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1115215712447470286409 : Int) * (1115215712447470286409 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1243706085289718732313143373634952490115281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P08AtanP1 * (q11EdgeS004G002082P08AtanDown ^ 2)) = N3.frac (1243706085289718732313143373634952490115281) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1243706085289718732313143373634952490115281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1243706085289718732313143373634952490115281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P08AtanP1 * (q11EdgeS004G002082P08AtanDown ^ 2)) = q11EdgeS004G002082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P08AtanDown ^ 2) 1 q11EdgeS004G002082P08AtanP1 q11EdgeS004G002082P08AtanP2 q11EdgeS004G002082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b0f71447bfcb9e53 : q11EdgeS004G002082P08AtanP3 = N3.frac (1387000567981627920529546217277600237825598752660064530497515929) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G002082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P08AtanP3_exact : (q11EdgeS004G002082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G002082P08AtanP3 := by
  have hBridge1 : q11EdgeS004G002082P08AtanP3 = N3.frac (1387000567981627920529546217277600237825598752660064530497515929) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b0f71447bfcb9e53
  have hBridge2 : q11EdgeS004G002082P08AtanP2 = N3.frac (1243706085289718732313143373634952490115281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1a0c8575787bbc36
  have hBridge3 : q11EdgeS004G002082P08AtanDown = N3.frac (33394845597) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33394845597 : Int) * (33394845597 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1115215712447470286409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G002082P08AtanDown * q11EdgeS004G002082P08AtanDown) = N3.frac (1115215712447470286409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P08AtanDown ^ 2) = (q11EdgeS004G002082P08AtanDown * q11EdgeS004G002082P08AtanDown) := pow_two q11EdgeS004G002082P08AtanDown
  have hBridge10 : (q11EdgeS004G002082P08AtanDown ^ 2) = N3.frac (1115215712447470286409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1243706085289718732313143373634952490115281 : Int) * (1115215712447470286409 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1387000567981627920529546217277600237825598752660064530497515929 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P08AtanP2 * (q11EdgeS004G002082P08AtanDown ^ 2)) = N3.frac (1387000567981627920529546217277600237825598752660064530497515929) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1387000567981627920529546217277600237825598752660064530497515929 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1387000567981627920529546217277600237825598752660064530497515929 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P08AtanP2 * (q11EdgeS004G002082P08AtanDown ^ 2)) = q11EdgeS004G002082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P08AtanDown ^ 2) 2 q11EdgeS004G002082P08AtanP2 q11EdgeS004G002082P08AtanP3 q11EdgeS004G002082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2c64c7b67731a4cc : q11EdgeS004G002082P08AtanP4 = N3.frac (1546804826586677125716622022387572787670054767454132948589445167069222016012669708961) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G002082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P08AtanP4_exact : (q11EdgeS004G002082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G002082P08AtanP4 := by
  have hBridge1 : q11EdgeS004G002082P08AtanP4 = N3.frac (1546804826586677125716622022387572787670054767454132948589445167069222016012669708961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2c64c7b67731a4cc
  have hBridge2 : q11EdgeS004G002082P08AtanP3 = N3.frac (1387000567981627920529546217277600237825598752660064530497515929) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b0f71447bfcb9e53
  have hBridge3 : q11EdgeS004G002082P08AtanDown = N3.frac (33394845597) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33394845597 : Int) * (33394845597 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1115215712447470286409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G002082P08AtanDown * q11EdgeS004G002082P08AtanDown) = N3.frac (1115215712447470286409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P08AtanDown ^ 2) = (q11EdgeS004G002082P08AtanDown * q11EdgeS004G002082P08AtanDown) := pow_two q11EdgeS004G002082P08AtanDown
  have hBridge10 : (q11EdgeS004G002082P08AtanDown ^ 2) = N3.frac (1115215712447470286409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1387000567981627920529546217277600237825598752660064530497515929 : Int) * (1115215712447470286409 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1546804826586677125716622022387572787670054767454132948589445167069222016012669708961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P08AtanP3 * (q11EdgeS004G002082P08AtanDown ^ 2)) = N3.frac (1546804826586677125716622022387572787670054767454132948589445167069222016012669708961) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1546804826586677125716622022387572787670054767454132948589445167069222016012669708961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1546804826586677125716622022387572787670054767454132948589445167069222016012669708961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P08AtanP3 * (q11EdgeS004G002082P08AtanDown ^ 2)) = q11EdgeS004G002082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P08AtanDown ^ 2) 3 q11EdgeS004G002082P08AtanP3 q11EdgeS004G002082P08AtanP4 q11EdgeS004G002082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9a564ec23c3029dd : q11EdgeS004G002082P08AtanP5 = N3.frac (1725021046699046859241740130239862682083048953866409254189254249954144085336510481133772094073497343811049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G002082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P08AtanP5_exact : (q11EdgeS004G002082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G002082P08AtanP5 := by
  have hBridge1 : q11EdgeS004G002082P08AtanP5 = N3.frac (1725021046699046859241740130239862682083048953866409254189254249954144085336510481133772094073497343811049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9a564ec23c3029dd
  have hBridge2 : q11EdgeS004G002082P08AtanP4 = N3.frac (1546804826586677125716622022387572787670054767454132948589445167069222016012669708961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2c64c7b67731a4cc
  have hBridge3 : q11EdgeS004G002082P08AtanDown = N3.frac (33394845597) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33394845597 : Int) * (33394845597 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1115215712447470286409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G002082P08AtanDown * q11EdgeS004G002082P08AtanDown) = N3.frac (1115215712447470286409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P08AtanDown ^ 2) = (q11EdgeS004G002082P08AtanDown * q11EdgeS004G002082P08AtanDown) := pow_two q11EdgeS004G002082P08AtanDown
  have hBridge10 : (q11EdgeS004G002082P08AtanDown ^ 2) = N3.frac (1115215712447470286409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1546804826586677125716622022387572787670054767454132948589445167069222016012669708961 : Int) * (1115215712447470286409 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1725021046699046859241740130239862682083048953866409254189254249954144085336510481133772094073497343811049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P08AtanP4 * (q11EdgeS004G002082P08AtanDown ^ 2)) = N3.frac (1725021046699046859241740130239862682083048953866409254189254249954144085336510481133772094073497343811049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1725021046699046859241740130239862682083048953866409254189254249954144085336510481133772094073497343811049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1725021046699046859241740130239862682083048953866409254189254249954144085336510481133772094073497343811049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P08AtanP4 * (q11EdgeS004G002082P08AtanDown ^ 2)) = q11EdgeS004G002082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P08AtanDown ^ 2) 4 q11EdgeS004G002082P08AtanP4 q11EdgeS004G002082P08AtanP5 q11EdgeS004G002082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_756b156bc054fbe1 : q11EdgeS004G002082P08AtanP6 = N3.frac (1923770575581358454678616461596634556427457398437515577404628138008110445796246624795043895275465710585947351933318839608733041) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G002082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P08AtanP6_exact : (q11EdgeS004G002082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G002082P08AtanP6 := by
  have hBridge1 : q11EdgeS004G002082P08AtanP6 = N3.frac (1923770575581358454678616461596634556427457398437515577404628138008110445796246624795043895275465710585947351933318839608733041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_756b156bc054fbe1
  have hBridge2 : q11EdgeS004G002082P08AtanP5 = N3.frac (1725021046699046859241740130239862682083048953866409254189254249954144085336510481133772094073497343811049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9a564ec23c3029dd
  have hBridge3 : q11EdgeS004G002082P08AtanDown = N3.frac (33394845597) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33394845597 : Int) * (33394845597 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1115215712447470286409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G002082P08AtanDown * q11EdgeS004G002082P08AtanDown) = N3.frac (1115215712447470286409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P08AtanDown ^ 2) = (q11EdgeS004G002082P08AtanDown * q11EdgeS004G002082P08AtanDown) := pow_two q11EdgeS004G002082P08AtanDown
  have hBridge10 : (q11EdgeS004G002082P08AtanDown ^ 2) = N3.frac (1115215712447470286409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1725021046699046859241740130239862682083048953866409254189254249954144085336510481133772094073497343811049 : Int) * (1115215712447470286409 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1923770575581358454678616461596634556427457398437515577404628138008110445796246624795043895275465710585947351933318839608733041 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P08AtanP5 * (q11EdgeS004G002082P08AtanDown ^ 2)) = N3.frac (1923770575581358454678616461596634556427457398437515577404628138008110445796246624795043895275465710585947351933318839608733041) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1923770575581358454678616461596634556427457398437515577404628138008110445796246624795043895275465710585947351933318839608733041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1923770575581358454678616461596634556427457398437515577404628138008110445796246624795043895275465710585947351933318839608733041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P08AtanP5 * (q11EdgeS004G002082P08AtanDown ^ 2)) = q11EdgeS004G002082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P08AtanDown ^ 2) 5 q11EdgeS004G002082P08AtanP5 q11EdgeS004G002082P08AtanP6 q11EdgeS004G002082P08AtanP5_exact hBridge19
def q11EdgeS004G002082P08AtanSeries : QI := ⟨((127229602744133831820691026488191771652503551024622383556675469914057683235221703023841276699598049554591640233868424274429634934492119742907388372517353267 : Rat) / (5005 * 2 ^ 507)), ((127229602746041150758110348096369313912104055865375081356577482262487092189220707900819407275714577048262354925977027394285971028219294922679600972144085197 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS004G002082P08AtanShifted : QI := ⟨((104859233562812944656470612260290515203608676072918572605416334528516759707688209791447350643969329828009547336183422574973747002091025307134714520742661287947069389042371 : Rat) / (477313995361328125 * 2 ^ 507)), ((20971846712598968153010362125047378526470135992174052864146203343478132939400144641147655662917195475346765974424647435357097578119137664569939836042077178476515707106777 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS004G002082P08AtanPositive : QI := ⟨((41857398563172779161369435585090963641849722986590938883596261735386388420692904546701210297640224640448255797487931488281762055831958514377281767632551033718267603798567 : Rat) / (95462799072265625 * 2 ^ 507)), ((209286992816045791916428334786038414269546772045553733164353381822864290651820241305104178234196518074402497974312769791422466930241264557047263393200069396576158034660669 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G002082P08AtanValue : QI := ⟨((1150615166265 : Rat) / 1099511627776), ((1150615166267 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2d904e636335bf1a : q11EdgeS004G002082P08AtanSeries.lo = N3.frac (127229602744133831820691026488191771652503551024622383556675469914057683235221703023841276699598049554591640233868424274429634934492119742907388372517353267) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G002082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_beb13e76a611d17d : q11EdgeS004G002082P08AtanSeries.hi = N3.frac (127229602746041150758110348096369313912104055865375081356577482262487092189220707900819407275714577048262354925977027394285971028219294922679600972144085197) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G002082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P08AtanSeries_exact : atser q11EdgeS004G002082P08AtanRatio = q11EdgeS004G002082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G002082P08AtanRatio q11EdgeS004G002082P08AtanDown q11EdgeS004G002082P08AtanUp q11EdgeS004G002082P08AtanH0 q11EdgeS004G002082P08AtanP6 q11EdgeS004G002082P08AtanSeries
    q11EdgeS004G002082P08AtanDown_exact q11EdgeS004G002082P08AtanUp_exact q11EdgeS004G002082P08AtanH0_exact q11EdgeS004G002082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P08AtanDown = N3.frac (33394845597) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G002082P08AtanUp = N3.frac (66789691195) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G002082P08AtanH0 = N3.frac (969673924697163306874891691952510632511325338305768936456735907028855709774172012589548774123809882124897471755386726693) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_611cadced0f4934e
  have hBridge7 : q11EdgeS004G002082P08AtanP6 = N3.frac (1923770575581358454678616461596634556427457398437515577404628138008110445796246624795043895275465710585947351933318839608733041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_756b156bc054fbe1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (33394845597 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33394845597 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G002082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (33394845597 : Int) * (969673924697163306874891691952510632511325338305768936456735907028855709774172012589548774123809882124897471755386726693 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (32382110994698773616980936648852180029216518026554943207331599885834383451500318098946721447765259974943721338726808290935973420721 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G002082P08AtanDown * q11EdgeS004G002082P08AtanH0) = N3.frac (32382110994698773616980936648852180029216518026554943207331599885834383451500318098946721447765259974943721338726808290935973420721) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (33394845597 : Int) * (1923770575581358454678616461596634556427457398437515577404628138008110445796246624795043895275465710585947351933318839608733041 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (64244021335591284105502918992602091106729523752116141759709858661982455471088493757162882653561615187285600215784202088504847796987270477 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G002082P08AtanDown * q11EdgeS004G002082P08AtanP6) = N3.frac (64244021335591284105502918992602091106729523752116141759709858661982455471088493757162882653561615187285600215784202088504847796987270477) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (64244021335591284105502918992602091106729523752116141759709858661982455471088493757162882653561615187285600215784202088504847796987270477 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (64244021335591284105502918992602091106729523752116141759709858661982455471088493757162882653561615187285600215784202088504847796987270477 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G002082P08AtanDown * q11EdgeS004G002082P08AtanP6) / (13 : Rat)) = N3.frac (64244021335591284105502918992602091106729523752116141759709858661982455471088493757162882653561615187285600215784202088504847796987270477) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((32382110994698773616980936648852180029216518026554943207331599885834383451500318098946721447765259974943721338726808290935973420721 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (64244021335591284105502918992602091106729523752116141759709858661982455471088493757162882653561615187285600215784202088504847796987270477 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (127229602744133831820691026488191771652503551024622383556675469914057683235221703023841276699598049554591640233868424274429634934492119742907388372517353267 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G002082P08AtanDown * q11EdgeS004G002082P08AtanH0) - ((q11EdgeS004G002082P08AtanDown * q11EdgeS004G002082P08AtanP6) / (13 : Rat))) = N3.frac (127229602744133831820691026488191771652503551024622383556675469914057683235221703023841276699598049554591640233868424274429634934492119742907388372517353267) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((32382110994698773616980936648852180029216518026554943207331599885834383451500318098946721447765259974943721338726808290935973420721 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (64244021335591284105502918992602091106729523752116141759709858661982455471088493757162882653561615187285600215784202088504847796987270477 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (127229602744133881288587454893480532889751175328232535738408759043486838211812872750331989437738242570011283476312118484341801088327727891640192052715620557 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G002082P08AtanDown * q11EdgeS004G002082P08AtanH0) + ((q11EdgeS004G002082P08AtanDown * q11EdgeS004G002082P08AtanP6) / (13 : Rat))) = N3.frac (127229602744133881288587454893480532889751175328232535738408759043486838211812872750331989437738242570011283476312118484341801088327727891640192052715620557) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((66789691195 : Int) * 549755813888 - (33394845597 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G002082P08AtanUp - q11EdgeS004G002082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((127229602744133881288587454893480532889751175328232535738408759043486838211812872750331989437738242570011283476312118484341801088327727891640192052715620557 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (127229602746041150758110348096369313912104055865375081356577482262487092189220707900819407275714577048262354925977027394285971028219294922679600972144085197 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G002082P08AtanDown * q11EdgeS004G002082P08AtanH0) + ((q11EdgeS004G002082P08AtanDown * q11EdgeS004G002082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G002082P08AtanUp - q11EdgeS004G002082P08AtanDown)) = N3.frac (127229602746041150758110348096369313912104055865375081356577482262487092189220707900819407275714577048262354925977027394285971028219294922679600972144085197) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G002082P08AtanSeries.lo = N3.frac (127229602744133831820691026488191771652503551024622383556675469914057683235221703023841276699598049554591640233868424274429634934492119742907388372517353267) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2d904e636335bf1a
  have hBridge52 : q11EdgeS004G002082P08AtanSeries.hi = N3.frac (127229602746041150758110348096369313912104055865375081356577482262487092189220707900819407275714577048262354925977027394285971028219294922679600972144085197) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_beb13e76a611d17d
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (127229602744133831820691026488191771652503551024622383556675469914057683235221703023841276699598049554591640233868424274429634934492119742907388372517353267 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (127229602744133831820691026488191771652503551024622383556675469914057683235221703023841276699598049554591640233868424274429634934492119742907388372517353267 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G002082P08AtanDown * q11EdgeS004G002082P08AtanH0) - ((q11EdgeS004G002082P08AtanDown * q11EdgeS004G002082P08AtanP6) / (13 : Rat))) = q11EdgeS004G002082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (127229602746041150758110348096369313912104055865375081356577482262487092189220707900819407275714577048262354925977027394285971028219294922679600972144085197 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (127229602746041150758110348096369313912104055865375081356577482262487092189220707900819407275714577048262354925977027394285971028219294922679600972144085197 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G002082P08AtanDown * q11EdgeS004G002082P08AtanH0) + ((q11EdgeS004G002082P08AtanDown * q11EdgeS004G002082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G002082P08AtanUp - q11EdgeS004G002082P08AtanDown)) = q11EdgeS004G002082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7339662c148c2a63 : q11EdgeS004G002082P08AtanShifted.lo = N3.frac (104859233562812944656470612260290515203608676072918572605416334528516759707688209791447350643969329828009547336183422574973747002091025307134714520742661287947069389042371) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G002082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f0e45a473f270af6 : q11EdgeS004G002082P08AtanShifted.hi = N3.frac (20971846712598968153010362125047378526470135992174052864146203343478132939400144641147655662917195475346765974424647435357097578119137664569939836042077178476515707106777) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G002082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P08AtanShifted_exact : atanS q11EdgeS004G002082P08AtanReduced = q11EdgeS004G002082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G002082P08AtanReduced q11EdgeS004G002082P08AtanRatio q11EdgeS004G002082P08AtanIndex q11EdgeS004G002082P08AtanSeries q11EdgeS004G002082P08AtanShifted
    q11EdgeS004G002082P08AtanIndex_exact q11EdgeS004G002082P08AtanRatio_exact q11EdgeS004G002082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G002082P08AtanSeries.lo = N3.frac (127229602744133831820691026488191771652503551024622383556675469914057683235221703023841276699598049554591640233868424274429634934492119742907388372517353267) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2d904e636335bf1a
  have hBridge9 : q11EdgeS004G002082P08AtanSeries.hi = N3.frac (127229602746041150758110348096369313912104055865375081356577482262487092189220707900819407275714577048262354925977027394285971028219294922679600972144085197) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_beb13e76a611d17d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (127229602744133831820691026488191771652503551024622383556675469914057683235221703023841276699598049554591640233868424274429634934492119742907388372517353267 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (104859233562812944656470612260290515203608676072918572605416334528516759707688209791447350643969329828009547336183422574973747002091025307134714520742661287947069389042371 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G002082P08AtanSeries.lo) = N3.frac (104859233562812944656470612260290515203608676072918572605416334528516759707688209791447350643969329828009547336183422574973747002091025307134714520742661287947069389042371) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (127229602746041150758110348096369313912104055865375081356577482262487092189220707900819407275714577048262354925977027394285971028219294922679600972144085197 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (20971846712598968153010362125047378526470135992174052864146203343478132939400144641147655662917195475346765974424647435357097578119137664569939836042077178476515707106777 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G002082P08AtanSeries.hi) = N3.frac (20971846712598968153010362125047378526470135992174052864146203343478132939400144641147655662917195475346765974424647435357097578119137664569939836042077178476515707106777) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G002082P08AtanShifted.lo = N3.frac (104859233562812944656470612260290515203608676072918572605416334528516759707688209791447350643969329828009547336183422574973747002091025307134714520742661287947069389042371) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7339662c148c2a63
  have hBridge21 : q11EdgeS004G002082P08AtanShifted.hi = N3.frac (20971846712598968153010362125047378526470135992174052864146203343478132939400144641147655662917195475346765974424647435357097578119137664569939836042077178476515707106777) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f0e45a473f270af6
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (104859233562812944656470612260290515203608676072918572605416334528516759707688209791447350643969329828009547336183422574973747002091025307134714520742661287947069389042371 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (104859233562812944656470612260290515203608676072918572605416334528516759707688209791447350643969329828009547336183422574973747002091025307134714520742661287947069389042371 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G002082P08AtanSeries.lo) = q11EdgeS004G002082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (20971846712598968153010362125047378526470135992174052864146203343478132939400144641147655662917195475346765974424647435357097578119137664569939836042077178476515707106777 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (20971846712598968153010362125047378526470135992174052864146203343478132939400144641147655662917195475346765974424647435357097578119137664569939836042077178476515707106777 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G002082P08AtanSeries.hi) = q11EdgeS004G002082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G002082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_df6fd7bc5525543d : q11EdgeS004G002082P08AtanPositive.lo = N3.frac (41857398563172779161369435585090963641849722986590938883596261735386388420692904546701210297640224640448255797487931488281762055831958514377281767632551033718267603798567) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G002082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bddccf0a2a7745dc : q11EdgeS004G002082P08AtanPositive.hi = N3.frac (209286992816045791916428334786038414269546772045553733164353381822864290651820241305104178234196518074402497974312769791422466930241264557047263393200069396576158034660669) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G002082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P08AtanPositive_exact : atanP q11EdgeS004G002082P08AtanMagnitude = q11EdgeS004G002082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G002082P08AtanMagnitude q11EdgeS004G002082P08AtanReduced q11EdgeS004G002082P08AtanShifted q11EdgeS004G002082P08AtanPositive
    q11EdgeS004G002082P08AtanReduced_exact q11EdgeS004G002082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P08AtanMagnitude = N3.frac (211338142942990690511) (122218864070000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt7 : (1 : Int) * 122218864070000000000 < (211338142942990690511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89119278872990690510 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G002082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G002082P08AtanShifted.lo = N3.frac (104859233562812944656470612260290515203608676072918572605416334528516759707688209791447350643969329828009547336183422574973747002091025307134714520742661287947069389042371) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7339662c148c2a63
  have hBridge24 : q11EdgeS004G002082P08AtanShifted.hi = N3.frac (20971846712598968153010362125047378526470135992174052864146203343478132939400144641147655662917195475346765974424647435357097578119137664569939836042077178476515707106777) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f0e45a473f270af6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) - (20971846712598968153010362125047378526470135992174052864146203343478132939400144641147655662917195475346765974424647435357097578119137664569939836042077178476515707106777 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (41857398563172779161369435585090963641849722986590938883596261735386388420692904546701210297640224640448255797487931488281762055831958514377281767632551033718267603798567 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G002082P08AtanShifted.hi) = N3.frac (41857398563172779161369435585090963641849722986590938883596261735386388420692904546701210297640224640448255797487931488281762055831958514377281767632551033718267603798567) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (104859233562812944656470612260290515203608676072918572605416334528516759707688209791447350643969329828009547336183422574973747002091025307134714520742661287947069389042371 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (209286992816045791916428334786038414269546772045553733164353381822864290651820241305104178234196518074402497974312769791422466930241264557047263393200069396576158034660669 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G002082P08AtanShifted.lo) = N3.frac (209286992816045791916428334786038414269546772045553733164353381822864290651820241305104178234196518074402497974312769791422466930241264557047263393200069396576158034660669) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G002082P08AtanPositive.lo = N3.frac (41857398563172779161369435585090963641849722986590938883596261735386388420692904546701210297640224640448255797487931488281762055831958514377281767632551033718267603798567) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_df6fd7bc5525543d
  have hBridge46 : q11EdgeS004G002082P08AtanPositive.hi = N3.frac (209286992816045791916428334786038414269546772045553733164353381822864290651820241305104178234196518074402497974312769791422466930241264557047263393200069396576158034660669) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bddccf0a2a7745dc
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (41857398563172779161369435585090963641849722986590938883596261735386388420692904546701210297640224640448255797487931488281762055831958514377281767632551033718267603798567 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (41857398563172779161369435585090963641849722986590938883596261735386388420692904546701210297640224640448255797487931488281762055831958514377281767632551033718267603798567 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G002082P08AtanShifted.hi) = q11EdgeS004G002082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (209286992816045791916428334786038414269546772045553733164353381822864290651820241305104178234196518074402497974312769791422466930241264557047263393200069396576158034660669 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (209286992816045791916428334786038414269546772045553733164353381822864290651820241305104178234196518074402497974312769791422466930241264557047263393200069396576158034660669 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G002082P08AtanShifted.lo) = q11EdgeS004G002082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G002082P08AtanValue_exact : atanI q11EdgeS004G002082P08AtanArgument = q11EdgeS004G002082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G002082P08AtanArgument q11EdgeS004G002082P08AtanMagnitude q11EdgeS004G002082P08AtanPositive q11EdgeS004G002082P08AtanValue
    q11EdgeS004G002082P08AtanMagnitude_exact q11EdgeS004G002082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P08AtanArgument = N3.frac (211338142942990690511) (122218864070000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt7 : (0 : Int) * 122218864070000000000 ≤ (211338142942990690511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 211338142942990690511 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G002082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G002082P08AtanPositive.lo = N3.frac (41857398563172779161369435585090963641849722986590938883596261735386388420692904546701210297640224640448255797487931488281762055831958514377281767632551033718267603798567) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_df6fd7bc5525543d
  have hBridge10 : q11EdgeS004G002082P08AtanPositive.hi = N3.frac (209286992816045791916428334786038414269546772045553733164353381822864290651820241305104178234196518074402497974312769791422466930241264557047263393200069396576158034660669) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bddccf0a2a7745dc
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1150615166265 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (41857398563172779161369435585090963641849722986590938883596261735386388420692904546701210297640224640448255797487931488281762055831958514377281767632551033718267603798567 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 34202268045519567000820385628461404044946992530424069722096760814988583804264516153480727149669664242411873911730675006846836944704368784548760893171874839329442986196992 rfl
  have hInt13 : (41857398563172779161369435585090963641849722986590938883596261735386388420692904546701210297640224640448255797487931488281762055831958514377281767632551033718267603798567 : Int) * 1099511627776 < ((1150615166265 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5796071779969178261425743357432477197348645751913672639631445477299379210885376783996730887662245685664756591341683770987958878079216157423673873880925160670557013803007 rfl
  have hBridge14 : (rdn q11EdgeS004G002082P08AtanPositive.lo) = N3.frac (1150615166265) 1099511627776 := root129_rdn_cert (1150615166265 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1150615166267 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (209286992816045791916428334786038414269546772045553733164353381822864290651820241305104178234196518074402497974312769791422466930241264557047263393200069396576158034660669 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 171016528631853558050330880794924988780017981276884196033656518190689878881583056281775050851554086928929553374135861405618338807957228217143177861389601841973199995142143 rfl
  have hInt17 : (209286992816045791916428334786038414269546772045553733164353381822864290651820241305104178234196518074402497974312769791422466930241264557047263393200069396576158034660669 : Int) * 1099511627776 ≤ (1150615166267 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 28975170495590168260899764134544417431460210134804515774984513270749936194166408405612239335105462711453599141225932483555640305960696492718995973874398158026800004857856 rfl
  have hBridge18 : (rup q11EdgeS004G002082P08AtanPositive.hi) = N3.frac (1150615166267) 1099511627776 := root129_rup_cert (1150615166267 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G002082P08AtanValue.lo = N3.frac (1150615166265) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G002082P08AtanValue.hi = N3.frac (1150615166267) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1150615166265 : Int) * 1099511627776 = (1150615166265 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G002082P08AtanPositive.lo) = q11EdgeS004G002082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1150615166267 : Int) * 1099511627776 = (1150615166267 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G002082P08AtanPositive.hi) = q11EdgeS004G002082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G002082P08 : EV := ⟨⟨((-143278051225 : Rat) / 549755813888), ((-35819512805 : Rat) / 137438953472)⟩, ⟨((287212439077 : Rat) / 2199023255552), ((287212439093 : Rat) / 2199023255552)⟩, ⟨((1150615166265 : Rat) / 1099511627776), ((1150615166267 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G002082P08AtU_exact : edge q11EdgeS004G002082P08U q11EdgeS004G002082Y = q11EdgeS004G002082P08 := by
  refine q11Edge082_exact q11EdgeS004G002082P08U q11EdgeS004G002082Y q11EdgeS004G002082P08LogArgument q11EdgeS004G002082P08AtanArgument q11EdgeS004G002082P08LogValue q11EdgeS004G002082P08AtanValue q11EdgeS004G002082P08
    q11EdgeS004G002082P08LogArgument_exact q11EdgeS004G002082P08AtanArgument_exact q11EdgeS004G002082P08LogValue_exact q11EdgeS004G002082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P08U = N3.frac (211338142942990690511) (214242149019432445000) := rfl
  have hBridge5 : q11EdgeS004G002082Y = N3.frac (24443772814000000) (42848429803886489) := rfl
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
  have hInt17 : 0 < (214242149019432445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214242149019432444999 rfl
  have hInt18 : (0 : Int) * 214242149019432445000 ≤ (211338142942990690511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 211338142942990690511 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G002082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42848429803886489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42848429803886488 rfl
  have hInt22 : (0 : Int) * 42848429803886489 ≤ (24443772814000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24443772814000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G002082P08LogValue.lo = N3.frac (287212439077) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G002082P08LogValue.hi = N3.frac (287212439093) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (287212439077 : Int) * (2199023255552 : Int) = (287212439077 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P08LogValue.lo) = N3.frac (287212439077) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (287212439093 : Int) * (2199023255552 : Int) = (287212439093 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P08LogValue.hi) = N3.frac (287212439093) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G002082P08AtanValue.lo = N3.frac (1150615166265) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G002082P08AtanValue.hi = N3.frac (1150615166267) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((287212439077 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1911810816475 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1911810816475) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (18844938720526762388609407385600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (211338142942990690511 : Int) * (-1911810816475 : Int) * (18844938720526762388609407385600 : Int) = (-16161541904485971656166357798749 : Int) * 214242149019432445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P08LogValue.lo) - (1 : Rat))) = N3.frac (-16161541904485971656166357798749) (18844938720526762388609407385600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (368065209385288327902527488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (24443772814000000 : Int) * (1150615166265 : Int) * (368065209385288327902527488 : Int) = (219729497816597632185234375 : Int) * 42848429803886489 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G002082Y * q11EdgeS004G002082P08AtanValue.lo) = N3.frac (219729497816597632185234375) (368065209385288327902527488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (18844938720526762388609407385600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (368065209385288327902527488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (308933421647979711288678809600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-16161541904485971656166357798749 : Int) * 368065209385288327902527488 + (219729497816597632185234375 : Int) * 18844938720526762388609407385600) * (308933421647979711288678809600 : Int) = (-80514616660265129316104226209 : Int) * 18844938720526762388609407385600 * 368065209385288327902527488 := rfl
  have hBridge57 : ((q11EdgeS004G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P08AtanValue.lo)) = N3.frac (-80514616660265129316104226209) (308933421647979711288678809600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((287212439093 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1911810816459 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1911810816459) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (471123468013169059715235184640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (211338142942990690511 : Int) * (-1911810816459 : Int) * (471123468013169059715235184640000 : Int) = (-404038547608767881117071093920549 : Int) * 214242149019432445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P08LogValue.hi) - (1 : Rat))) = N3.frac (-404038547608767881117071093920549) (471123468013169059715235184640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (368065209385288327902527488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (24443772814000000 : Int) * (1150615166267 : Int) * (368065209385288327902527488 : Int) = (219729497816979566135453125 : Int) * 42848429803886489 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G002082Y * q11EdgeS004G002082P08AtanValue.hi) = N3.frac (219729497816979566135453125) (368065209385288327902527488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (471123468013169059715235184640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (368065209385288327902527488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (471123468013169059715235184640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-404038547608767881117071093920549 : Int) * 368065209385288327902527488 + (219729497816979566135453125 : Int) * 471123468013169059715235184640000) * (471123468013169059715235184640000 : Int) = (-122784790403034036463691093920549 : Int) * 471123468013169059715235184640000 * 368065209385288327902527488 := rfl
  have hBridge77 : ((q11EdgeS004G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P08AtanValue.hi)) = N3.frac (-122784790403034036463691093920549) (471123468013169059715235184640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (308933421647979711288678809600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-286556102450 : Int) * 308933421647979711288678809600 ≤ (-80514616660265129316104226209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98760869479171078951131938816 rfl
  have hInt80 : (-80514616660265129316104226209 : Int) * 1099511627776 < ((-286556102450 : Int)+1) * 308933421647979711288678809600 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210172552168808632337546870783 rfl
  have hBridge81 : (rdn ((q11EdgeS004G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P08AtanValue.lo))) = N3.frac (-286556102450) 1099511627776 := root129_rdn_cert (-286556102450 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (471123468013169059715235184640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-286556102440 : Int)-1) * 471123468013169059715235184640000 < (-122784790403034036463691093920549 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165923291485846460290461100670975 rfl
  have hInt84 : (-122784790403034036463691093920549 : Int) * 1099511627776 ≤ (-286556102440 : Int) * 471123468013169059715235184640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305200176527322599424774083969024 rfl
  have hBridge85 : (rup ((q11EdgeS004G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P08AtanValue.hi))) = N3.frac (-286556102440) 1099511627776 := root129_rup_cert (-286556102440 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G002082P08.g.lo = N3.frac (-143278051225) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-286556102450 : Int) * 549755813888 = (-143278051225 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P08AtanValue.lo))) = q11EdgeS004G002082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G002082P08.g.hi = N3.frac (-35819512805) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-286556102440 : Int) * 137438953472 = (-35819512805 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P08AtanValue.hi))) = q11EdgeS004G002082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G002082P08.l.lo = N3.frac (287212439077) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (287212439077 : Int) * 2199023255552 = (287212439077 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P08LogValue.lo) = q11EdgeS004G002082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G002082P08.l.hi = N3.frac (287212439093) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (287212439093 : Int) * 2199023255552 = (287212439093 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P08LogValue.hi) = q11EdgeS004G002082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G002082P08.a.lo = N3.frac (1150615166265) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1150615166265 : Int) * 1099511627776 = (1150615166265 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G002082P08AtanValue.lo = q11EdgeS004G002082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G002082P08.a.hi = N3.frac (1150615166267) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1150615166267 : Int) * 1099511627776 = (1150615166267 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G002082P08AtanValue.hi = q11EdgeS004G002082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G002082P08_exact : edge (q11EdgeS004G002082X - pinnedEdge 8) q11EdgeS004G002082Y = q11EdgeS004G002082P08 := by
  rw [q11EdgeS004G002082P08U_exact]
  exact q11EdgeS004G002082P08AtU_exact

end Li2Lean.P0.Q11Data
end
