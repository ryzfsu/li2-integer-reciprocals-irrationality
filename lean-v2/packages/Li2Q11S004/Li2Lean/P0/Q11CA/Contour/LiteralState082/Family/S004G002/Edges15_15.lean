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
def q11EdgeS004G002082E2U : Rat := ((50656531178416356761 : Rat) / 214242149019432445000)
def q11EdgeS004G002082E2LogArgument : Rat := ((17503534885591005411073708541868430411121 : Rat) / 45899698416464698554626229918678025000000)
def q11EdgeS004G002082E2AtanArgument : Rat := ((50656531178416356761 : Rat) / 122218864070000000000)
theorem q11EdgeS004G002082E2U_exact : q11EdgeS004G002082X - 2 = q11EdgeS004G002082E2U := by
  have hBridge1 : q11EdgeS004G002082X = N3.frac (479140829217281246761) (214242149019432445000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((479140829217281246761 : Int) * 1 - (2 : Int) * 214242149019432445000) * (214242149019432445000 : Int) = (50656531178416356761 : Int) * 214242149019432445000 * 1 := rfl
  have hBridge7 : (q11EdgeS004G002082X - (2 : Rat)) = N3.frac (50656531178416356761) (214242149019432445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G002082E2U = N3.frac (50656531178416356761) (214242149019432445000) := rfl
  have hInt9 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (50656531178416356761 : Int) * 214242149019432445000 = (50656531178416356761 : Int) * 214242149019432445000 := rfl
  have hBridge12 : (q11EdgeS004G002082X - (2 : Rat)) = q11EdgeS004G002082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G002082E2LogArgument_exact : q11EdgeS004G002082E2U ^ 2 + q11EdgeS004G002082Y ^ 2 = q11EdgeS004G002082E2LogArgument := by
  have hBridge1 : q11EdgeS004G002082E2U = N3.frac (50656531178416356761) (214242149019432445000) := rfl
  have hInt2 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50656531178416356761 : Int) * (50656531178416356761 : Int) * (45899698416464698554626229918678025000000 : Int) = (2566084151029868446173708541868430411121 : Int) * 214242149019432445000 * 214242149019432445000 := rfl
  have hBridge6 : (q11EdgeS004G002082E2U * q11EdgeS004G002082E2U) = N3.frac (2566084151029868446173708541868430411121) (45899698416464698554626229918678025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082E2U ^ 2) = (q11EdgeS004G002082E2U * q11EdgeS004G002082E2U) := pow_two q11EdgeS004G002082E2U
  have hBridge8 : (q11EdgeS004G002082E2U ^ 2) = N3.frac (2566084151029868446173708541868430411121) (45899698416464698554626229918678025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2566084151029868446173708541868430411121 : Int) * 1835987936658587942185049196747121 + (597498029382445478596000000000000 : Int) * 45899698416464698554626229918678025000000) * (45899698416464698554626229918678025000000 : Int) = (17503534885591005411073708541868430411121 : Int) * 45899698416464698554626229918678025000000 * 1835987936658587942185049196747121 := rfl
  have hBridge21 : ((q11EdgeS004G002082E2U ^ 2) + (q11EdgeS004G002082Y ^ 2)) = N3.frac (17503534885591005411073708541868430411121) (45899698416464698554626229918678025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G002082E2LogArgument = N3.frac (17503534885591005411073708541868430411121) (45899698416464698554626229918678025000000) := rfl
  have hInt23 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17503534885591005411073708541868430411121 : Int) * 45899698416464698554626229918678025000000 = (17503534885591005411073708541868430411121 : Int) * 45899698416464698554626229918678025000000 := rfl
  have hBridge26 : ((q11EdgeS004G002082E2U ^ 2) + (q11EdgeS004G002082Y ^ 2)) = q11EdgeS004G002082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G002082E2AtanArgument_exact : q11EdgeS004G002082E2U / q11EdgeS004G002082Y = q11EdgeS004G002082E2AtanArgument := by
  have hBridge1 : q11EdgeS004G002082E2U = N3.frac (50656531178416356761) (214242149019432445000) := rfl
  have hBridge2 : q11EdgeS004G002082Y = N3.frac (24443772814000000) (42848429803886489) := rfl
  have hInt3 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (24443772814000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (50656531178416356761 : Int) * 42848429803886489 * (122218864070000000000 : Int) = (50656531178416356761 : Int) * 214242149019432445000 * (24443772814000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G002082E2U / q11EdgeS004G002082Y) = N3.frac (50656531178416356761) (122218864070000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G002082E2AtanArgument = N3.frac (50656531178416356761) (122218864070000000000) := rfl
  have hInt10 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50656531178416356761 : Int) * 122218864070000000000 = (50656531178416356761 : Int) * 122218864070000000000 := rfl
  have hBridge13 : (q11EdgeS004G002082E2U / q11EdgeS004G002082Y) = q11EdgeS004G002082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G002082E2LogK : Int := -1
def q11EdgeS004G002082E2LogDown : Rat := ((838582422013 : Rat) / 1099511627776)
def q11EdgeS004G002082E2LogUp : Rat := ((419291211007 : Rat) / 549755813888)
def q11EdgeS004G002082E2LogY : Rat := ((-260929205763 : Rat) / 1938094049789)
theorem q11EdgeS004G002082E2LogK_exact : logRed q11EdgeS004G002082E2LogArgument = q11EdgeS004G002082E2LogK := by
  have hBridge1 : q11EdgeS004G002082E2LogArgument = N3.frac (17503534885591005411073708541868430411121) (45899698416464698554626229918678025000000) := rfl
  have hInt2 : (45899698416464698554626229918678025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4517071738028897356102841381362917524719 : Int) * 17503534885591005411073708541868430411121 + (1722554297196529348059869894508527488194 : Int) * 45899698416464698554626229918678025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G002082E2LogArgument.num = (17503534885591005411073708541868430411121 : Int) ∧ q11EdgeS004G002082E2LogArgument.den = (45899698416464698554626229918678025000000 : Nat) := N3.canonical hInt2 (-4517071738028897356102841381362917524719) (1722554297196529348059869894508527488194) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 17503534885591005411073708541868430411121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (17503534885591005411073708541868430411121 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 17503534885591005411073708541868430411121 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 45899698416464698554626229918678025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (45899698416464698554626229918678025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 45899698416464698554626229918678025000000 = 135 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11474924604116174638656557479669506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17503534885591005411073708541868430411121 : Int) * 4 * (11474924604116174638656557479669506250000 : Int) = (17503534885591005411073708541868430411121 : Int) * 45899698416464698554626229918678025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G002082E2LogArgument / pow2z (-2 : Int)) = N3.frac (17503534885591005411073708541868430411121) (11474924604116174638656557479669506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (11474924604116174638656557479669506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11474924604116174638656557479669506249999 rfl
  have hInt42 : (4 : Int) * 11474924604116174638656557479669506250000 < (17503534885591005411073708541868430411121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6610906240308317678594895706927266233362 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G002082E2LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (133 : Int) - 135 = -2 := rfl
  have he : (Nat.log2 q11EdgeS004G002082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G002082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 17503534885591005411073708541868430411121 : Int) - (Nat.log2 45899698416464698554626229918678025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS004G002082E2LogArgument (-2) he hBridge43
theorem q11EdgeS004G002082E2LogDown_exact : rdn (q11EdgeS004G002082E2LogArgument / pow2z q11EdgeS004G002082E2LogK) = q11EdgeS004G002082E2LogDown := by
  have hInt1 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt2 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS004G002082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G002082E2LogK]
  have hBridge9 : pow2z q11EdgeS004G002082E2LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G002082E2LogArgument = N3.frac (17503534885591005411073708541868430411121) (45899698416464698554626229918678025000000) := rfl
  have hInt11 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22949849208232349277313114959339012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (17503534885591005411073708541868430411121 : Int) * 2 * (22949849208232349277313114959339012500000 : Int) = (17503534885591005411073708541868430411121 : Int) * 45899698416464698554626229918678025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS004G002082E2LogArgument / pow2z q11EdgeS004G002082E2LogK) = N3.frac (17503534885591005411073708541868430411121) (22949849208232349277313114959339012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (22949849208232349277313114959339012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (838582422013 : Int) * 22949849208232349277313114959339012500000 ≤ (17503534885591005411073708541868430411121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17554451887875159214742253948149440396896 rfl
  have hInt19 : (17503534885591005411073708541868430411121 : Int) * 1099511627776 < ((838582422013 : Int)+1) * 22949849208232349277313114959339012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5395397320357190062570861011189572103103 rfl
  have hBridge20 : (rdn (q11EdgeS004G002082E2LogArgument / pow2z q11EdgeS004G002082E2LogK)) = N3.frac (838582422013) 1099511627776 := root129_rdn_cert (838582422013 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS004G002082E2LogDown = N3.frac (838582422013) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (838582422013 : Int) * 1099511627776 = (838582422013 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS004G002082E2LogArgument / pow2z q11EdgeS004G002082E2LogK)) = q11EdgeS004G002082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS004G002082E2LogUp_exact : rup (q11EdgeS004G002082E2LogArgument / pow2z q11EdgeS004G002082E2LogK) = q11EdgeS004G002082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS004G002082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G002082E2LogK]
  have hBridge16 : pow2z q11EdgeS004G002082E2LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS004G002082E2LogArgument = N3.frac (17503534885591005411073708541868430411121) (45899698416464698554626229918678025000000) := rfl
  have hInt18 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22949849208232349277313114959339012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17503534885591005411073708541868430411121 : Int) * 2 * (22949849208232349277313114959339012500000 : Int) = (17503534885591005411073708541868430411121 : Int) * 45899698416464698554626229918678025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G002082E2LogArgument / pow2z q11EdgeS004G002082E2LogK) = N3.frac (17503534885591005411073708541868430411121) (22949849208232349277313114959339012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (22949849208232349277313114959339012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((838582422014 : Int)-1) * 22949849208232349277313114959339012500000 < (17503534885591005411073708541868430411121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17554451887875159214742253948149440396895 rfl
  have hInt26 : (17503534885591005411073708541868430411121 : Int) * 1099511627776 ≤ (838582422014 : Int) * 22949849208232349277313114959339012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5395397320357190062570861011189572103104 rfl
  have hBridge27 : (rup (q11EdgeS004G002082E2LogArgument / pow2z q11EdgeS004G002082E2LogK)) = N3.frac (838582422014) 1099511627776 := root129_rup_cert (838582422014 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS004G002082E2LogUp = N3.frac (419291211007) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (838582422014 : Int) * 549755813888 = (419291211007 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS004G002082E2LogArgument / pow2z q11EdgeS004G002082E2LogK)) = q11EdgeS004G002082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS004G002082E2LogY_exact : logCoordinate q11EdgeS004G002082E2LogDown = q11EdgeS004G002082E2LogY := by
  have hBridge1 : q11EdgeS004G002082E2LogDown = N3.frac (838582422013) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((838582422013 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-260929205763 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G002082E2LogDown - (1 : Rat)) = N3.frac (-260929205763) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((838582422013 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1938094049789 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G002082E2LogDown + (1 : Rat)) = N3.frac (1938094049789) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1938094049789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1938094049789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-260929205763 : Int) * 1099511627776 * (1938094049789 : Int) = (-260929205763 : Int) * 1099511627776 * (1938094049789 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G002082E2LogDown - (1 : Rat)) / (q11EdgeS004G002082E2LogDown + (1 : Rat))) = N3.frac (-260929205763) (1938094049789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G002082E2LogDown = ((q11EdgeS004G002082E2LogDown - (1 : Rat)) / (q11EdgeS004G002082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G002082E2LogDown = N3.frac (-260929205763) (1938094049789) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G002082E2LogY = N3.frac (-260929205763) (1938094049789) := rfl
  have hInt23 : (1938094049789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1938094049789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-260929205763 : Int) * 1938094049789 = (-260929205763 : Int) * 1938094049789 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G002082E2LogDown = q11EdgeS004G002082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G002082E2LogH0 : Rat := ((289636988183708292382422468025501406522646889102507387008255934914992966591747712085539481706125750257416884033858767325853932 : Rat) / 287878487081035358583248357530101548017488896800851323794032502264987471632685825735994323604929579952860860543417294346041385)
def q11EdgeS004G002082E2LogH1 : Rat := ((77485156589047109430799483130811431705391486187502198077099343318255463552890046425447798210930023489 : Rat) / 229922127780271941898305322535158777041543733895007510704232514186350012660778691443912805395064115555)
def q11EdgeS004G002082E2LogH2 : Rat := ((4134337502669287156767533357434981956869775693274480455564295776900724741472 : Rat) / 20403741785110603843926631986554621943131304248108823400490641718153228112985)
def q11EdgeS004G002082E2LogH3 : Rat := ((157420556845536196136154678458072519858569112911975 : Rat) / 1086400903260576255864636680332384223085326773796957)
def q11EdgeS004G002082E2LogH4 : Rat := ((41931050457883784852099252 : Rat) / 371864646036925154283507579)
def q11EdgeS004G002082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G002082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G002082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G002082E2LogP1 : Rat := ((68084050420109992412169 : Rat) / 3756208545827526810944521)
def q11EdgeS004G002082E2LogP2 : Rat := ((4635437921608079634271875333452694755179284561 : Rat) / 14109102639747743582657619225095899001108139919441)
def q11EdgeS004G002082E2LogP3 : Rat := ((315599389174054364297598848797160989286377679306026990034924050222809 : Rat) / 52996731909378191802406836328713303748392998047035904936339329138060332761)
def q11EdgeS004G002082E2LogP4 : Rat := ((21487284725082233032753085130558499918184734978444767246297836818814100011866498063812962721 : Rat) / 199066777298936746232298980549921019083587648393945896713621224403766244727946918999058705969752481)
def q11EdgeS004G002082E2LogP5 : Rat := ((1462941376613758030726024462267654675405742106846938474530139608478627652621549356747768138992181948679333263751849 : Rat) / 747736330080611320995450279298965059785685446235977464400084421467499926318664482431154087285531376500937300112772193106601)
def q11EdgeS004G002082E2LogP6 : Rat := ((99602974447036223080506143426016039104441800021538174615673537806984247817920705083128243607832061114212452498431824513785285362543850481 : Rat) / 2808653593074504643405816240762729246883252827313361976427950744348746758705365792446527317386574093358646316020571362621781584963570220078049883121)
theorem q11EdgeS004G002082E2LogH6_exact : hsum (q11EdgeS004G002082E2LogY ^ 2) 6 0 = q11EdgeS004G002082E2LogH6 := by
  have hBridge1 : q11EdgeS004G002082E2LogY = N3.frac (-260929205763) (1938094049789) := rfl
  have hInt2 : (1938094049789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1938094049789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3756208545827526810944521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-260929205763 : Int) * (-260929205763 : Int) * (3756208545827526810944521 : Int) = (68084050420109992412169 : Int) * 1938094049789 * 1938094049789 := rfl
  have hBridge6 : (q11EdgeS004G002082E2LogY * q11EdgeS004G002082E2LogY) = N3.frac (68084050420109992412169) (3756208545827526810944521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082E2LogY ^ 2) = (q11EdgeS004G002082E2LogY * q11EdgeS004G002082E2LogY) := pow_two q11EdgeS004G002082E2LogY
  have hBridge8 : (q11EdgeS004G002082E2LogY ^ 2) = N3.frac (68084050420109992412169) (3756208545827526810944521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G002082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G002082E2LogH5_exact : hsum (q11EdgeS004G002082E2LogY ^ 2) 5 1 = q11EdgeS004G002082E2LogH5 := by
  have hBridge1 : q11EdgeS004G002082E2LogY = N3.frac (-260929205763) (1938094049789) := rfl
  have hInt2 : (1938094049789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1938094049789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3756208545827526810944521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-260929205763 : Int) * (-260929205763 : Int) * (3756208545827526810944521 : Int) = (68084050420109992412169 : Int) * 1938094049789 * 1938094049789 := rfl
  have hBridge6 : (q11EdgeS004G002082E2LogY * q11EdgeS004G002082E2LogY) = N3.frac (68084050420109992412169) (3756208545827526810944521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082E2LogY ^ 2) = (q11EdgeS004G002082E2LogY * q11EdgeS004G002082E2LogY) := pow_two q11EdgeS004G002082E2LogY
  have hBridge8 : (q11EdgeS004G002082E2LogY ^ 2) = N3.frac (68084050420109992412169) (3756208545827526810944521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3756208545827526810944521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68084050420109992412169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3756208545827526810944521 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G002082E2LogY ^ 2) * q11EdgeS004G002082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G002082E2LogY ^ 2) * q11EdgeS004G002082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G002082E2LogY ^ 2) * q11EdgeS004G002082E2LogH6)) = q11EdgeS004G002082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082E2LogY ^ 2) 5 0 q11EdgeS004G002082E2LogH6 q11EdgeS004G002082E2LogH5 q11EdgeS004G002082E2LogH6_exact hBridge32
theorem q11EdgeS004G002082E2LogH4_exact : hsum (q11EdgeS004G002082E2LogY ^ 2) 4 2 = q11EdgeS004G002082E2LogH4 := by
  have hBridge1 : q11EdgeS004G002082E2LogY = N3.frac (-260929205763) (1938094049789) := rfl
  have hInt2 : (1938094049789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1938094049789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3756208545827526810944521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-260929205763 : Int) * (-260929205763 : Int) * (3756208545827526810944521 : Int) = (68084050420109992412169 : Int) * 1938094049789 * 1938094049789 := rfl
  have hBridge6 : (q11EdgeS004G002082E2LogY * q11EdgeS004G002082E2LogY) = N3.frac (68084050420109992412169) (3756208545827526810944521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082E2LogY ^ 2) = (q11EdgeS004G002082E2LogY * q11EdgeS004G002082E2LogY) := pow_two q11EdgeS004G002082E2LogY
  have hBridge8 : (q11EdgeS004G002082E2LogY ^ 2) = N3.frac (68084050420109992412169) (3756208545827526810944521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082E2LogH4 = N3.frac (41931050457883784852099252) (371864646036925154283507579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3756208545827526810944521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41318294004102794920389731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68084050420109992412169 : Int) * (1 : Int) * (41318294004102794920389731 : Int) = (68084050420109992412169 : Int) * 3756208545827526810944521 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G002082E2LogY ^ 2) * q11EdgeS004G002082E2LogH5) = N3.frac (68084050420109992412169) (41318294004102794920389731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41318294004102794920389731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (371864646036925154283507579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41318294004102794920389731 + (68084050420109992412169 : Int) * 9) * (371864646036925154283507579 : Int) = (41931050457883784852099252 : Int) * 9 * 41318294004102794920389731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G002082E2LogY ^ 2) * q11EdgeS004G002082E2LogH5)) = N3.frac (41931050457883784852099252) (371864646036925154283507579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (371864646036925154283507579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (371864646036925154283507579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41931050457883784852099252 : Int) * 371864646036925154283507579 = (41931050457883784852099252 : Int) * 371864646036925154283507579 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G002082E2LogY ^ 2) * q11EdgeS004G002082E2LogH5)) = q11EdgeS004G002082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082E2LogY ^ 2) 4 1 q11EdgeS004G002082E2LogH5 q11EdgeS004G002082E2LogH4 q11EdgeS004G002082E2LogH5_exact hBridge32
theorem q11EdgeS004G002082E2LogH3_exact : hsum (q11EdgeS004G002082E2LogY ^ 2) 3 3 = q11EdgeS004G002082E2LogH3 := by
  have hBridge1 : q11EdgeS004G002082E2LogY = N3.frac (-260929205763) (1938094049789) := rfl
  have hInt2 : (1938094049789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1938094049789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3756208545827526810944521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-260929205763 : Int) * (-260929205763 : Int) * (3756208545827526810944521 : Int) = (68084050420109992412169 : Int) * 1938094049789 * 1938094049789 := rfl
  have hBridge6 : (q11EdgeS004G002082E2LogY * q11EdgeS004G002082E2LogY) = N3.frac (68084050420109992412169) (3756208545827526810944521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082E2LogY ^ 2) = (q11EdgeS004G002082E2LogY * q11EdgeS004G002082E2LogY) := pow_two q11EdgeS004G002082E2LogY
  have hBridge8 : (q11EdgeS004G002082E2LogY ^ 2) = N3.frac (68084050420109992412169) (3756208545827526810944521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082E2LogH3 = N3.frac (157420556845536196136154678458072519858569112911975) (1086400903260576255864636680332384223085326773796957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082E2LogH4 = N3.frac (41931050457883784852099252) (371864646036925154283507579) := rfl
  have hInt19 : (3756208545827526810944521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (371864646036925154283507579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (155200129037225179409233811476054889012189539113851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68084050420109992412169 : Int) * (41931050457883784852099252 : Int) * (155200129037225179409233811476054889012189539113851 : Int) = (317203972615859532417266711716804406625653399732 : Int) * 3756208545827526810944521 * 371864646036925154283507579 := rfl
  have hBridge23 : ((q11EdgeS004G002082E2LogY ^ 2) * q11EdgeS004G002082E2LogH4) = N3.frac (317203972615859532417266711716804406625653399732) (155200129037225179409233811476054889012189539113851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (155200129037225179409233811476054889012189539113851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1086400903260576255864636680332384223085326773796957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 155200129037225179409233811476054889012189539113851 + (317203972615859532417266711716804406625653399732 : Int) * 7) * (1086400903260576255864636680332384223085326773796957 : Int) = (157420556845536196136154678458072519858569112911975 : Int) * 7 * 155200129037225179409233811476054889012189539113851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G002082E2LogY ^ 2) * q11EdgeS004G002082E2LogH4)) = N3.frac (157420556845536196136154678458072519858569112911975) (1086400903260576255864636680332384223085326773796957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1086400903260576255864636680332384223085326773796957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1086400903260576255864636680332384223085326773796957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (157420556845536196136154678458072519858569112911975 : Int) * 1086400903260576255864636680332384223085326773796957 = (157420556845536196136154678458072519858569112911975 : Int) * 1086400903260576255864636680332384223085326773796957 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G002082E2LogY ^ 2) * q11EdgeS004G002082E2LogH4)) = q11EdgeS004G002082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082E2LogY ^ 2) 3 2 q11EdgeS004G002082E2LogH4 q11EdgeS004G002082E2LogH3 q11EdgeS004G002082E2LogH4_exact hBridge32
theorem q11EdgeS004G002082E2LogH2_exact : hsum (q11EdgeS004G002082E2LogY ^ 2) 2 4 = q11EdgeS004G002082E2LogH2 := by
  have hBridge1 : q11EdgeS004G002082E2LogY = N3.frac (-260929205763) (1938094049789) := rfl
  have hInt2 : (1938094049789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1938094049789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3756208545827526810944521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-260929205763 : Int) * (-260929205763 : Int) * (3756208545827526810944521 : Int) = (68084050420109992412169 : Int) * 1938094049789 * 1938094049789 := rfl
  have hBridge6 : (q11EdgeS004G002082E2LogY * q11EdgeS004G002082E2LogY) = N3.frac (68084050420109992412169) (3756208545827526810944521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082E2LogY ^ 2) = (q11EdgeS004G002082E2LogY * q11EdgeS004G002082E2LogY) := pow_two q11EdgeS004G002082E2LogY
  have hBridge8 : (q11EdgeS004G002082E2LogY ^ 2) = N3.frac (68084050420109992412169) (3756208545827526810944521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082E2LogH2 = N3.frac (4134337502669287156767533357434981956869775693274480455564295776900724741472) (20403741785110603843926631986554621943131304248108823400490641718153228112985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082E2LogH3 = N3.frac (157420556845536196136154678458072519858569112911975) (1086400903260576255864636680332384223085326773796957) := rfl
  have hInt19 : (3756208545827526810944521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1086400903260576255864636680332384223085326773796957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4080748357022120768785326397310924388626260849621764680098128343630645622597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68084050420109992412169 : Int) * (157420556845536196136154678458072519858569112911975 : Int) * (4080748357022120768785326397310924388626260849621764680098128343630645622597 : Int) = (10717829129433277596441392024811513648702968730543155093233486654015823775 : Int) * 3756208545827526810944521 * 1086400903260576255864636680332384223085326773796957 := rfl
  have hBridge23 : ((q11EdgeS004G002082E2LogY ^ 2) * q11EdgeS004G002082E2LogH3) = N3.frac (10717829129433277596441392024811513648702968730543155093233486654015823775) (4080748357022120768785326397310924388626260849621764680098128343630645622597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4080748357022120768785326397310924388626260849621764680098128343630645622597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20403741785110603843926631986554621943131304248108823400490641718153228112985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4080748357022120768785326397310924388626260849621764680098128343630645622597 + (10717829129433277596441392024811513648702968730543155093233486654015823775 : Int) * 5) * (20403741785110603843926631986554621943131304248108823400490641718153228112985 : Int) = (4134337502669287156767533357434981956869775693274480455564295776900724741472 : Int) * 5 * 4080748357022120768785326397310924388626260849621764680098128343630645622597 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G002082E2LogY ^ 2) * q11EdgeS004G002082E2LogH3)) = N3.frac (4134337502669287156767533357434981956869775693274480455564295776900724741472) (20403741785110603843926631986554621943131304248108823400490641718153228112985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20403741785110603843926631986554621943131304248108823400490641718153228112985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20403741785110603843926631986554621943131304248108823400490641718153228112985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4134337502669287156767533357434981956869775693274480455564295776900724741472 : Int) * 20403741785110603843926631986554621943131304248108823400490641718153228112985 = (4134337502669287156767533357434981956869775693274480455564295776900724741472 : Int) * 20403741785110603843926631986554621943131304248108823400490641718153228112985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G002082E2LogY ^ 2) * q11EdgeS004G002082E2LogH3)) = q11EdgeS004G002082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082E2LogY ^ 2) 2 3 q11EdgeS004G002082E2LogH3 q11EdgeS004G002082E2LogH2 q11EdgeS004G002082E2LogH3_exact hBridge32
theorem q11EdgeS004G002082E2LogH1_exact : hsum (q11EdgeS004G002082E2LogY ^ 2) 1 5 = q11EdgeS004G002082E2LogH1 := by
  have hBridge1 : q11EdgeS004G002082E2LogY = N3.frac (-260929205763) (1938094049789) := rfl
  have hInt2 : (1938094049789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1938094049789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3756208545827526810944521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-260929205763 : Int) * (-260929205763 : Int) * (3756208545827526810944521 : Int) = (68084050420109992412169 : Int) * 1938094049789 * 1938094049789 := rfl
  have hBridge6 : (q11EdgeS004G002082E2LogY * q11EdgeS004G002082E2LogY) = N3.frac (68084050420109992412169) (3756208545827526810944521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082E2LogY ^ 2) = (q11EdgeS004G002082E2LogY * q11EdgeS004G002082E2LogY) := pow_two q11EdgeS004G002082E2LogY
  have hBridge8 : (q11EdgeS004G002082E2LogY ^ 2) = N3.frac (68084050420109992412169) (3756208545827526810944521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082E2LogH1 = N3.frac (77485156589047109430799483130811431705391486187502198077099343318255463552890046425447798210930023489) (229922127780271941898305322535158777041543733895007510704232514186350012660778691443912805395064115555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082E2LogH2 = N3.frac (4134337502669287156767533357434981956869775693274480455564295776900724741472) (20403741785110603843926631986554621943131304248108823400490641718153228112985) := rfl
  have hInt19 : (3756208545827526810944521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20403741785110603843926631986554621943131304248108823400490641718153228112985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76640709260090647299435107511719592347181244631669170234744171395450004220259563814637601798354705185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68084050420109992412169 : Int) * (4134337502669287156767533357434981956869775693274480455564295776900724741472 : Int) * (76640709260090647299435107511719592347181244631669170234744171395450004220259563814637601798354705185 : Int) = (281482442985487377121458539697279786070080518611009280785057307601819777543494203603398804191772768 : Int) * 3756208545827526810944521 * 20403741785110603843926631986554621943131304248108823400490641718153228112985 := rfl
  have hBridge23 : ((q11EdgeS004G002082E2LogY ^ 2) * q11EdgeS004G002082E2LogH2) = N3.frac (281482442985487377121458539697279786070080518611009280785057307601819777543494203603398804191772768) (76640709260090647299435107511719592347181244631669170234744171395450004220259563814637601798354705185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (76640709260090647299435107511719592347181244631669170234744171395450004220259563814637601798354705185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (229922127780271941898305322535158777041543733895007510704232514186350012660778691443912805395064115555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 76640709260090647299435107511719592347181244631669170234744171395450004220259563814637601798354705185 + (281482442985487377121458539697279786070080518611009280785057307601819777543494203603398804191772768 : Int) * 3) * (229922127780271941898305322535158777041543733895007510704232514186350012660778691443912805395064115555 : Int) = (77485156589047109430799483130811431705391486187502198077099343318255463552890046425447798210930023489 : Int) * 3 * 76640709260090647299435107511719592347181244631669170234744171395450004220259563814637601798354705185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G002082E2LogY ^ 2) * q11EdgeS004G002082E2LogH2)) = N3.frac (77485156589047109430799483130811431705391486187502198077099343318255463552890046425447798210930023489) (229922127780271941898305322535158777041543733895007510704232514186350012660778691443912805395064115555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (229922127780271941898305322535158777041543733895007510704232514186350012660778691443912805395064115555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (229922127780271941898305322535158777041543733895007510704232514186350012660778691443912805395064115555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (77485156589047109430799483130811431705391486187502198077099343318255463552890046425447798210930023489 : Int) * 229922127780271941898305322535158777041543733895007510704232514186350012660778691443912805395064115555 = (77485156589047109430799483130811431705391486187502198077099343318255463552890046425447798210930023489 : Int) * 229922127780271941898305322535158777041543733895007510704232514186350012660778691443912805395064115555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G002082E2LogY ^ 2) * q11EdgeS004G002082E2LogH2)) = q11EdgeS004G002082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082E2LogY ^ 2) 1 4 q11EdgeS004G002082E2LogH2 q11EdgeS004G002082E2LogH1 q11EdgeS004G002082E2LogH2_exact hBridge32
theorem q11EdgeS004G002082E2LogH0_exact : hsum (q11EdgeS004G002082E2LogY ^ 2) 0 6 = q11EdgeS004G002082E2LogH0 := by
  have hBridge1 : q11EdgeS004G002082E2LogY = N3.frac (-260929205763) (1938094049789) := rfl
  have hInt2 : (1938094049789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1938094049789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3756208545827526810944521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-260929205763 : Int) * (-260929205763 : Int) * (3756208545827526810944521 : Int) = (68084050420109992412169 : Int) * 1938094049789 * 1938094049789 := rfl
  have hBridge6 : (q11EdgeS004G002082E2LogY * q11EdgeS004G002082E2LogY) = N3.frac (68084050420109992412169) (3756208545827526810944521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082E2LogY ^ 2) = (q11EdgeS004G002082E2LogY * q11EdgeS004G002082E2LogY) := pow_two q11EdgeS004G002082E2LogY
  have hBridge8 : (q11EdgeS004G002082E2LogY ^ 2) = N3.frac (68084050420109992412169) (3756208545827526810944521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082E2LogH0 = N3.frac (289636988183708292382422468025501406522646889102507387008255934914992966591747712085539481706125750257416884033858767325853932) (287878487081035358583248357530101548017488896800851323794032502264987471632685825735994323604929579952860860543417294346041385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082E2LogH1 = N3.frac (77485156589047109430799483130811431705391486187502198077099343318255463552890046425447798210930023489) (229922127780271941898305322535158777041543733895007510704232514186350012660778691443912805395064115555) := rfl
  have hInt19 : (3756208545827526810944521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (229922127780271941898305322535158777041543733895007510704232514186350012660778691443912805395064115555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (287878487081035358583248357530101548017488896800851323794032502264987471632685825735994323604929579952860860543417294346041385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68084050420109992412169 : Int) * (77485156589047109430799483130811431705391486187502198077099343318255463552890046425447798210930023489 : Int) * (287878487081035358583248357530101548017488896800851323794032502264987471632685825735994323604929579952860860543417294346041385 : Int) = (1758501102672933799174110495399858505157992301656063214223432650005494959061886349545158101196170304556023490441472979812547 : Int) * 3756208545827526810944521 * 229922127780271941898305322535158777041543733895007510704232514186350012660778691443912805395064115555 := rfl
  have hBridge23 : ((q11EdgeS004G002082E2LogY ^ 2) * q11EdgeS004G002082E2LogH1) = N3.frac (1758501102672933799174110495399858505157992301656063214223432650005494959061886349545158101196170304556023490441472979812547) (287878487081035358583248357530101548017488896800851323794032502264987471632685825735994323604929579952860860543417294346041385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (287878487081035358583248357530101548017488896800851323794032502264987471632685825735994323604929579952860860543417294346041385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (287878487081035358583248357530101548017488896800851323794032502264987471632685825735994323604929579952860860543417294346041385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 287878487081035358583248357530101548017488896800851323794032502264987471632685825735994323604929579952860860543417294346041385 + (1758501102672933799174110495399858505157992301656063214223432650005494959061886349545158101196170304556023490441472979812547 : Int) * 1) * (287878487081035358583248357530101548017488896800851323794032502264987471632685825735994323604929579952860860543417294346041385 : Int) = (289636988183708292382422468025501406522646889102507387008255934914992966591747712085539481706125750257416884033858767325853932 : Int) * 1 * 287878487081035358583248357530101548017488896800851323794032502264987471632685825735994323604929579952860860543417294346041385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G002082E2LogY ^ 2) * q11EdgeS004G002082E2LogH1)) = N3.frac (289636988183708292382422468025501406522646889102507387008255934914992966591747712085539481706125750257416884033858767325853932) (287878487081035358583248357530101548017488896800851323794032502264987471632685825735994323604929579952860860543417294346041385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (287878487081035358583248357530101548017488896800851323794032502264987471632685825735994323604929579952860860543417294346041385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (287878487081035358583248357530101548017488896800851323794032502264987471632685825735994323604929579952860860543417294346041385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (289636988183708292382422468025501406522646889102507387008255934914992966591747712085539481706125750257416884033858767325853932 : Int) * 287878487081035358583248357530101548017488896800851323794032502264987471632685825735994323604929579952860860543417294346041385 = (289636988183708292382422468025501406522646889102507387008255934914992966591747712085539481706125750257416884033858767325853932 : Int) * 287878487081035358583248357530101548017488896800851323794032502264987471632685825735994323604929579952860860543417294346041385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G002082E2LogY ^ 2) * q11EdgeS004G002082E2LogH1)) = q11EdgeS004G002082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082E2LogY ^ 2) 0 5 q11EdgeS004G002082E2LogH1 q11EdgeS004G002082E2LogH0 q11EdgeS004G002082E2LogH1_exact hBridge32
theorem q11EdgeS004G002082E2LogP0_exact : (q11EdgeS004G002082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G002082E2LogP0 := by
  have hBridge1 : q11EdgeS004G002082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G002082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G002082E2LogP1_exact : (q11EdgeS004G002082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G002082E2LogP1 := by
  have hBridge1 : q11EdgeS004G002082E2LogP1 = N3.frac (68084050420109992412169) (3756208545827526810944521) := rfl
  have hBridge2 : q11EdgeS004G002082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G002082E2LogY = N3.frac (-260929205763) (1938094049789) := rfl
  have hInt4 : (1938094049789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1938094049789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3756208545827526810944521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-260929205763 : Int) * (-260929205763 : Int) * (3756208545827526810944521 : Int) = (68084050420109992412169 : Int) * 1938094049789 * 1938094049789 := rfl
  have hBridge8 : (q11EdgeS004G002082E2LogY * q11EdgeS004G002082E2LogY) = N3.frac (68084050420109992412169) (3756208545827526810944521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082E2LogY ^ 2) = (q11EdgeS004G002082E2LogY * q11EdgeS004G002082E2LogY) := pow_two q11EdgeS004G002082E2LogY
  have hBridge10 : (q11EdgeS004G002082E2LogY ^ 2) = N3.frac (68084050420109992412169) (3756208545827526810944521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3756208545827526810944521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3756208545827526810944521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (68084050420109992412169 : Int) * (3756208545827526810944521 : Int) = (68084050420109992412169 : Int) * 1 * 3756208545827526810944521 := rfl
  have hBridge15 : (q11EdgeS004G002082E2LogP0 * (q11EdgeS004G002082E2LogY ^ 2)) = N3.frac (68084050420109992412169) (3756208545827526810944521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3756208545827526810944521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3756208545827526810944521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68084050420109992412169 : Int) * 3756208545827526810944521 = (68084050420109992412169 : Int) * 3756208545827526810944521 := rfl
  have hBridge19 : (q11EdgeS004G002082E2LogP0 * (q11EdgeS004G002082E2LogY ^ 2)) = q11EdgeS004G002082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082E2LogY ^ 2) 0 q11EdgeS004G002082E2LogP0 q11EdgeS004G002082E2LogP1 q11EdgeS004G002082E2LogP0_exact hBridge19
theorem q11EdgeS004G002082E2LogP2_exact : (q11EdgeS004G002082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G002082E2LogP2 := by
  have hBridge1 : q11EdgeS004G002082E2LogP2 = N3.frac (4635437921608079634271875333452694755179284561) (14109102639747743582657619225095899001108139919441) := rfl
  have hBridge2 : q11EdgeS004G002082E2LogP1 = N3.frac (68084050420109992412169) (3756208545827526810944521) := rfl
  have hBridge3 : q11EdgeS004G002082E2LogY = N3.frac (-260929205763) (1938094049789) := rfl
  have hInt4 : (1938094049789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1938094049789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3756208545827526810944521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-260929205763 : Int) * (-260929205763 : Int) * (3756208545827526810944521 : Int) = (68084050420109992412169 : Int) * 1938094049789 * 1938094049789 := rfl
  have hBridge8 : (q11EdgeS004G002082E2LogY * q11EdgeS004G002082E2LogY) = N3.frac (68084050420109992412169) (3756208545827526810944521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082E2LogY ^ 2) = (q11EdgeS004G002082E2LogY * q11EdgeS004G002082E2LogY) := pow_two q11EdgeS004G002082E2LogY
  have hBridge10 : (q11EdgeS004G002082E2LogY ^ 2) = N3.frac (68084050420109992412169) (3756208545827526810944521) := hBridge9.trans hBridge8
  have hInt11 : (3756208545827526810944521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3756208545827526810944521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14109102639747743582657619225095899001108139919441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68084050420109992412169 : Int) * (68084050420109992412169 : Int) * (14109102639747743582657619225095899001108139919441 : Int) = (4635437921608079634271875333452694755179284561 : Int) * 3756208545827526810944521 * 3756208545827526810944521 := rfl
  have hBridge15 : (q11EdgeS004G002082E2LogP1 * (q11EdgeS004G002082E2LogY ^ 2)) = N3.frac (4635437921608079634271875333452694755179284561) (14109102639747743582657619225095899001108139919441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14109102639747743582657619225095899001108139919441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14109102639747743582657619225095899001108139919441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4635437921608079634271875333452694755179284561 : Int) * 14109102639747743582657619225095899001108139919441 = (4635437921608079634271875333452694755179284561 : Int) * 14109102639747743582657619225095899001108139919441 := rfl
  have hBridge19 : (q11EdgeS004G002082E2LogP1 * (q11EdgeS004G002082E2LogY ^ 2)) = q11EdgeS004G002082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082E2LogY ^ 2) 1 q11EdgeS004G002082E2LogP1 q11EdgeS004G002082E2LogP2 q11EdgeS004G002082E2LogP1_exact hBridge19
theorem q11EdgeS004G002082E2LogP3_exact : (q11EdgeS004G002082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G002082E2LogP3 := by
  have hBridge1 : q11EdgeS004G002082E2LogP3 = N3.frac (315599389174054364297598848797160989286377679306026990034924050222809) (52996731909378191802406836328713303748392998047035904936339329138060332761) := rfl
  have hBridge2 : q11EdgeS004G002082E2LogP2 = N3.frac (4635437921608079634271875333452694755179284561) (14109102639747743582657619225095899001108139919441) := rfl
  have hBridge3 : q11EdgeS004G002082E2LogY = N3.frac (-260929205763) (1938094049789) := rfl
  have hInt4 : (1938094049789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1938094049789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3756208545827526810944521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-260929205763 : Int) * (-260929205763 : Int) * (3756208545827526810944521 : Int) = (68084050420109992412169 : Int) * 1938094049789 * 1938094049789 := rfl
  have hBridge8 : (q11EdgeS004G002082E2LogY * q11EdgeS004G002082E2LogY) = N3.frac (68084050420109992412169) (3756208545827526810944521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082E2LogY ^ 2) = (q11EdgeS004G002082E2LogY * q11EdgeS004G002082E2LogY) := pow_two q11EdgeS004G002082E2LogY
  have hBridge10 : (q11EdgeS004G002082E2LogY ^ 2) = N3.frac (68084050420109992412169) (3756208545827526810944521) := hBridge9.trans hBridge8
  have hInt11 : (14109102639747743582657619225095899001108139919441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3756208545827526810944521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52996731909378191802406836328713303748392998047035904936339329138060332761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4635437921608079634271875333452694755179284561 : Int) * (68084050420109992412169 : Int) * (52996731909378191802406836328713303748392998047035904936339329138060332761 : Int) = (315599389174054364297598848797160989286377679306026990034924050222809 : Int) * 14109102639747743582657619225095899001108139919441 * 3756208545827526810944521 := rfl
  have hBridge15 : (q11EdgeS004G002082E2LogP2 * (q11EdgeS004G002082E2LogY ^ 2)) = N3.frac (315599389174054364297598848797160989286377679306026990034924050222809) (52996731909378191802406836328713303748392998047035904936339329138060332761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52996731909378191802406836328713303748392998047035904936339329138060332761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (52996731909378191802406836328713303748392998047035904936339329138060332761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (315599389174054364297598848797160989286377679306026990034924050222809 : Int) * 52996731909378191802406836328713303748392998047035904936339329138060332761 = (315599389174054364297598848797160989286377679306026990034924050222809 : Int) * 52996731909378191802406836328713303748392998047035904936339329138060332761 := rfl
  have hBridge19 : (q11EdgeS004G002082E2LogP2 * (q11EdgeS004G002082E2LogY ^ 2)) = q11EdgeS004G002082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082E2LogY ^ 2) 2 q11EdgeS004G002082E2LogP2 q11EdgeS004G002082E2LogP3 q11EdgeS004G002082E2LogP2_exact hBridge19
theorem q11EdgeS004G002082E2LogP4_exact : (q11EdgeS004G002082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G002082E2LogP4 := by
  have hBridge1 : q11EdgeS004G002082E2LogP4 = N3.frac (21487284725082233032753085130558499918184734978444767246297836818814100011866498063812962721) (199066777298936746232298980549921019083587648393945896713621224403766244727946918999058705969752481) := rfl
  have hBridge2 : q11EdgeS004G002082E2LogP3 = N3.frac (315599389174054364297598848797160989286377679306026990034924050222809) (52996731909378191802406836328713303748392998047035904936339329138060332761) := rfl
  have hBridge3 : q11EdgeS004G002082E2LogY = N3.frac (-260929205763) (1938094049789) := rfl
  have hInt4 : (1938094049789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1938094049789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3756208545827526810944521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-260929205763 : Int) * (-260929205763 : Int) * (3756208545827526810944521 : Int) = (68084050420109992412169 : Int) * 1938094049789 * 1938094049789 := rfl
  have hBridge8 : (q11EdgeS004G002082E2LogY * q11EdgeS004G002082E2LogY) = N3.frac (68084050420109992412169) (3756208545827526810944521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082E2LogY ^ 2) = (q11EdgeS004G002082E2LogY * q11EdgeS004G002082E2LogY) := pow_two q11EdgeS004G002082E2LogY
  have hBridge10 : (q11EdgeS004G002082E2LogY ^ 2) = N3.frac (68084050420109992412169) (3756208545827526810944521) := hBridge9.trans hBridge8
  have hInt11 : (52996731909378191802406836328713303748392998047035904936339329138060332761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3756208545827526810944521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (199066777298936746232298980549921019083587648393945896713621224403766244727946918999058705969752481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (315599389174054364297598848797160989286377679306026990034924050222809 : Int) * (68084050420109992412169 : Int) * (199066777298936746232298980549921019083587648393945896713621224403766244727946918999058705969752481 : Int) = (21487284725082233032753085130558499918184734978444767246297836818814100011866498063812962721 : Int) * 52996731909378191802406836328713303748392998047035904936339329138060332761 * 3756208545827526810944521 := rfl
  have hBridge15 : (q11EdgeS004G002082E2LogP3 * (q11EdgeS004G002082E2LogY ^ 2)) = N3.frac (21487284725082233032753085130558499918184734978444767246297836818814100011866498063812962721) (199066777298936746232298980549921019083587648393945896713621224403766244727946918999058705969752481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (199066777298936746232298980549921019083587648393945896713621224403766244727946918999058705969752481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (199066777298936746232298980549921019083587648393945896713621224403766244727946918999058705969752481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21487284725082233032753085130558499918184734978444767246297836818814100011866498063812962721 : Int) * 199066777298936746232298980549921019083587648393945896713621224403766244727946918999058705969752481 = (21487284725082233032753085130558499918184734978444767246297836818814100011866498063812962721 : Int) * 199066777298936746232298980549921019083587648393945896713621224403766244727946918999058705969752481 := rfl
  have hBridge19 : (q11EdgeS004G002082E2LogP3 * (q11EdgeS004G002082E2LogY ^ 2)) = q11EdgeS004G002082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082E2LogY ^ 2) 3 q11EdgeS004G002082E2LogP3 q11EdgeS004G002082E2LogP4 q11EdgeS004G002082E2LogP3_exact hBridge19
theorem q11EdgeS004G002082E2LogP5_exact : (q11EdgeS004G002082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G002082E2LogP5 := by
  have hBridge1 : q11EdgeS004G002082E2LogP5 = N3.frac (1462941376613758030726024462267654675405742106846938474530139608478627652621549356747768138992181948679333263751849) (747736330080611320995450279298965059785685446235977464400084421467499926318664482431154087285531376500937300112772193106601) := rfl
  have hBridge2 : q11EdgeS004G002082E2LogP4 = N3.frac (21487284725082233032753085130558499918184734978444767246297836818814100011866498063812962721) (199066777298936746232298980549921019083587648393945896713621224403766244727946918999058705969752481) := rfl
  have hBridge3 : q11EdgeS004G002082E2LogY = N3.frac (-260929205763) (1938094049789) := rfl
  have hInt4 : (1938094049789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1938094049789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3756208545827526810944521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-260929205763 : Int) * (-260929205763 : Int) * (3756208545827526810944521 : Int) = (68084050420109992412169 : Int) * 1938094049789 * 1938094049789 := rfl
  have hBridge8 : (q11EdgeS004G002082E2LogY * q11EdgeS004G002082E2LogY) = N3.frac (68084050420109992412169) (3756208545827526810944521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082E2LogY ^ 2) = (q11EdgeS004G002082E2LogY * q11EdgeS004G002082E2LogY) := pow_two q11EdgeS004G002082E2LogY
  have hBridge10 : (q11EdgeS004G002082E2LogY ^ 2) = N3.frac (68084050420109992412169) (3756208545827526810944521) := hBridge9.trans hBridge8
  have hInt11 : (199066777298936746232298980549921019083587648393945896713621224403766244727946918999058705969752481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3756208545827526810944521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (747736330080611320995450279298965059785685446235977464400084421467499926318664482431154087285531376500937300112772193106601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21487284725082233032753085130558499918184734978444767246297836818814100011866498063812962721 : Int) * (68084050420109992412169 : Int) * (747736330080611320995450279298965059785685446235977464400084421467499926318664482431154087285531376500937300112772193106601 : Int) = (1462941376613758030726024462267654675405742106846938474530139608478627652621549356747768138992181948679333263751849 : Int) * 199066777298936746232298980549921019083587648393945896713621224403766244727946918999058705969752481 * 3756208545827526810944521 := rfl
  have hBridge15 : (q11EdgeS004G002082E2LogP4 * (q11EdgeS004G002082E2LogY ^ 2)) = N3.frac (1462941376613758030726024462267654675405742106846938474530139608478627652621549356747768138992181948679333263751849) (747736330080611320995450279298965059785685446235977464400084421467499926318664482431154087285531376500937300112772193106601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (747736330080611320995450279298965059785685446235977464400084421467499926318664482431154087285531376500937300112772193106601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (747736330080611320995450279298965059785685446235977464400084421467499926318664482431154087285531376500937300112772193106601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1462941376613758030726024462267654675405742106846938474530139608478627652621549356747768138992181948679333263751849 : Int) * 747736330080611320995450279298965059785685446235977464400084421467499926318664482431154087285531376500937300112772193106601 = (1462941376613758030726024462267654675405742106846938474530139608478627652621549356747768138992181948679333263751849 : Int) * 747736330080611320995450279298965059785685446235977464400084421467499926318664482431154087285531376500937300112772193106601 := rfl
  have hBridge19 : (q11EdgeS004G002082E2LogP4 * (q11EdgeS004G002082E2LogY ^ 2)) = q11EdgeS004G002082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082E2LogY ^ 2) 4 q11EdgeS004G002082E2LogP4 q11EdgeS004G002082E2LogP5 q11EdgeS004G002082E2LogP4_exact hBridge19
theorem q11EdgeS004G002082E2LogP6_exact : (q11EdgeS004G002082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G002082E2LogP6 := by
  have hBridge1 : q11EdgeS004G002082E2LogP6 = N3.frac (99602974447036223080506143426016039104441800021538174615673537806984247817920705083128243607832061114212452498431824513785285362543850481) (2808653593074504643405816240762729246883252827313361976427950744348746758705365792446527317386574093358646316020571362621781584963570220078049883121) := rfl
  have hBridge2 : q11EdgeS004G002082E2LogP5 = N3.frac (1462941376613758030726024462267654675405742106846938474530139608478627652621549356747768138992181948679333263751849) (747736330080611320995450279298965059785685446235977464400084421467499926318664482431154087285531376500937300112772193106601) := rfl
  have hBridge3 : q11EdgeS004G002082E2LogY = N3.frac (-260929205763) (1938094049789) := rfl
  have hInt4 : (1938094049789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1938094049789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3756208545827526810944521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-260929205763 : Int) * (-260929205763 : Int) * (3756208545827526810944521 : Int) = (68084050420109992412169 : Int) * 1938094049789 * 1938094049789 := rfl
  have hBridge8 : (q11EdgeS004G002082E2LogY * q11EdgeS004G002082E2LogY) = N3.frac (68084050420109992412169) (3756208545827526810944521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082E2LogY ^ 2) = (q11EdgeS004G002082E2LogY * q11EdgeS004G002082E2LogY) := pow_two q11EdgeS004G002082E2LogY
  have hBridge10 : (q11EdgeS004G002082E2LogY ^ 2) = N3.frac (68084050420109992412169) (3756208545827526810944521) := hBridge9.trans hBridge8
  have hInt11 : (747736330080611320995450279298965059785685446235977464400084421467499926318664482431154087285531376500937300112772193106601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3756208545827526810944521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2808653593074504643405816240762729246883252827313361976427950744348746758705365792446527317386574093358646316020571362621781584963570220078049883121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1462941376613758030726024462267654675405742106846938474530139608478627652621549356747768138992181948679333263751849 : Int) * (68084050420109992412169 : Int) * (2808653593074504643405816240762729246883252827313361976427950744348746758705365792446527317386574093358646316020571362621781584963570220078049883121 : Int) = (99602974447036223080506143426016039104441800021538174615673537806984247817920705083128243607832061114212452498431824513785285362543850481 : Int) * 747736330080611320995450279298965059785685446235977464400084421467499926318664482431154087285531376500937300112772193106601 * 3756208545827526810944521 := rfl
  have hBridge15 : (q11EdgeS004G002082E2LogP5 * (q11EdgeS004G002082E2LogY ^ 2)) = N3.frac (99602974447036223080506143426016039104441800021538174615673537806984247817920705083128243607832061114212452498431824513785285362543850481) (2808653593074504643405816240762729246883252827313361976427950744348746758705365792446527317386574093358646316020571362621781584963570220078049883121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2808653593074504643405816240762729246883252827313361976427950744348746758705365792446527317386574093358646316020571362621781584963570220078049883121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2808653593074504643405816240762729246883252827313361976427950744348746758705365792446527317386574093358646316020571362621781584963570220078049883121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (99602974447036223080506143426016039104441800021538174615673537806984247817920705083128243607832061114212452498431824513785285362543850481 : Int) * 2808653593074504643405816240762729246883252827313361976427950744348746758705365792446527317386574093358646316020571362621781584963570220078049883121 = (99602974447036223080506143426016039104441800021538174615673537806984247817920705083128243607832061114212452498431824513785285362543850481 : Int) * 2808653593074504643405816240762729246883252827313361976427950744348746758705365792446527317386574093358646316020571362621781584963570220078049883121 := rfl
  have hBridge19 : (q11EdgeS004G002082E2LogP5 * (q11EdgeS004G002082E2LogY ^ 2)) = q11EdgeS004G002082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082E2LogY ^ 2) 5 q11EdgeS004G002082E2LogP5 q11EdgeS004G002082E2LogP6 q11EdgeS004G002082E2LogP5_exact hBridge19
def q11EdgeS004G002082E2LogPositive : QI := ⟨((-1059990443853 : Rat) / 1099511627776), ((-1059990443829 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G002082E2LogPositive_exact : logPos q11EdgeS004G002082E2LogArgument q11EdgeS004G002082E2LogK = q11EdgeS004G002082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G002082E2LogArgument q11EdgeS004G002082E2LogK q11EdgeS004G002082E2LogDown q11EdgeS004G002082E2LogUp q11EdgeS004G002082E2LogY q11EdgeS004G002082E2LogH0 q11EdgeS004G002082E2LogP6 q11EdgeS004G002082E2LogPositive
    q11EdgeS004G002082E2LogDown_exact q11EdgeS004G002082E2LogUp_exact q11EdgeS004G002082E2LogY_exact q11EdgeS004G002082E2LogH0_exact q11EdgeS004G002082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082E2LogDown = N3.frac (838582422013) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G002082E2LogUp = N3.frac (419291211007) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G002082E2LogY = N3.frac (-260929205763) (1938094049789) := rfl
  have hBridge7 : q11EdgeS004G002082E2LogH0 = N3.frac (289636988183708292382422468025501406522646889102507387008255934914992966591747712085539481706125750257416884033858767325853932) (287878487081035358583248357530101548017488896800851323794032502264987471632685825735994323604929579952860860543417294346041385) := rfl
  have hBridge8 : q11EdgeS004G002082E2LogP6 = N3.frac (99602974447036223080506143426016039104441800021538174615673537806984247817920705083128243607832061114212452498431824513785285362543850481) (2808653593074504643405816240762729246883252827313361976427950744348746758705365792446527317386574093358646316020571362621781584963570220078049883121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (838582422013 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 838582422012 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G002082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1938094049789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1938094049788 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-260929205763 : Int) * 1 < (0 : Int) * 1938094049789 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260929205762 rfl
  have hBridge16 : q11EdgeS004G002082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G002082E2LogY) = N3.frac (260929205763) (1938094049789) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-260929205763) (1938094049789))
  have hInt18 : (1938094049789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (287878487081035358583248357530101548017488896800851323794032502264987471632685825735994323604929579952860860543417294346041385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (557935582874014135535711610740297102669633100199103828354858188825842884117939827863770760182193767294998772927023183264500400215244517765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-260929205763 : Int) * (289636988183708292382422468025501406522646889102507387008255934914992966591747712085539481706125750257416884033858767325853932 : Int) * (557935582874014135535711610740297102669633100199103828354858188825842884117939827863770760182193767294998772927023183264500400215244517765 : Int) = (-75574749286362420667422477643820344833793640446019992383904685821200135693515923584552213278958060186470280350941043758449281892510610116 : Int) * 1938094049789 * 287878487081035358583248357530101548017488896800851323794032502264987471632685825735994323604929579952860860543417294346041385 := rfl
  have hBridge22 : (q11EdgeS004G002082E2LogY * q11EdgeS004G002082E2LogH0) = N3.frac (-75574749286362420667422477643820344833793640446019992383904685821200135693515923584552213278958060186470280350941043758449281892510610116) (557935582874014135535711610740297102669633100199103828354858188825842884117939827863770760182193767294998772927023183264500400215244517765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (557935582874014135535711610740297102669633100199103828354858188825842884117939827863770760182193767294998772927023183264500400215244517765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (557935582874014135535711610740297102669633100199103828354858188825842884117939827863770760182193767294998772927023183264500400215244517765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-75574749286362420667422477643820344833793640446019992383904685821200135693515923584552213278958060186470280350941043758449281892510610116 : Int) * (557935582874014135535711610740297102669633100199103828354858188825842884117939827863770760182193767294998772927023183264500400215244517765 : Int) = (-151149498572724841334844955287640689667587280892039984767809371642400271387031847169104426557916120372940560701882087516898563785021220232 : Int) * 1 * 557935582874014135535711610740297102669633100199103828354858188825842884117939827863770760182193767294998772927023183264500400215244517765 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G002082E2LogY * q11EdgeS004G002082E2LogH0)) = N3.frac (-151149498572724841334844955287640689667587280892039984767809371642400271387031847169104426557916120372940560701882087516898563785021220232) (557935582874014135535711610740297102669633100199103828354858188825842884117939827863770760182193767294998772927023183264500400215244517765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1938094049789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2808653593074504643405816240762729246883252827313361976427950744348746758705365792446527317386574093358646316020571362621781584963570220078049883121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5443434816656192747943463711856985788344477478169337985448132214289079610946069579327317354783163536253969807435214662817326732704268995863145697643537004711469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (260929205763 : Int) * (99602974447036223080506143426016039104441800021538174615673537806984247817920705083128243607832061114212452498431824513785285362543850481 : Int) * (5443434816656192747943463711856985788344477478169337985448132214289079610946069579327317354783163536253969807435214662817326732704268995863145697643537004711469 : Int) = (25989325014097545797687757212192528834821148685078032196052503991272752577382015415453609496064801352818732061660180973384988154364876415267155522003 : Int) * 1938094049789 * 2808653593074504643405816240762729246883252827313361976427950744348746758705365792446527317386574093358646316020571362621781584963570220078049883121 := rfl
  have hBridge32 : ((-q11EdgeS004G002082E2LogY) * q11EdgeS004G002082E2LogP6) = N3.frac (25989325014097545797687757212192528834821148685078032196052503991272752577382015415453609496064801352818732061660180973384988154364876415267155522003) (5443434816656192747943463711856985788344477478169337985448132214289079610946069579327317354783163536253969807435214662817326732704268995863145697643537004711469) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1938094049789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1938094049789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3756208545827526810944521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-260929205763 : Int) * (-260929205763 : Int) * (3756208545827526810944521 : Int) = (68084050420109992412169 : Int) * 1938094049789 * 1938094049789 := rfl
  have hBridge37 : (q11EdgeS004G002082E2LogY * q11EdgeS004G002082E2LogY) = N3.frac (68084050420109992412169) (3756208545827526810944521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G002082E2LogY ^ 2) = (q11EdgeS004G002082E2LogY * q11EdgeS004G002082E2LogY) := pow_two q11EdgeS004G002082E2LogY
  have hBridge39 : (q11EdgeS004G002082E2LogY ^ 2) = N3.frac (68084050420109992412169) (3756208545827526810944521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3756208545827526810944521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3756208545827526810944521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3756208545827526810944521 - (68084050420109992412169 : Int) * 1) * (3756208545827526810944521 : Int) = (3688124495407416818532352 : Int) * 1 * 3756208545827526810944521 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G002082E2LogY ^ 2)) = N3.frac (3688124495407416818532352) (3756208545827526810944521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5443434816656192747943463711856985788344477478169337985448132214289079610946069579327317354783163536253969807435214662817326732704268995863145697643537004711469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3756208545827526810944521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5344768545602769798353330379813824287863837264551179409129367809914478569615204879567650275642592778791738810603556190694902618894147608977153005844536678678528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3688124495407416818532352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (25989325014097545797687757212192528834821148685078032196052503991272752577382015415453609496064801352818732061660180973384988154364876415267155522003 : Int) * 3756208545827526810944521 * (5344768545602769798353330379813824287863837264551179409129367809914478569615204879567650275642592778791738810603556190694902618894147608977153005844536678678528 : Int) = (25989325014097545797687757212192528834821148685078032196052503991272752577382015415453609496064801352818732061660180973384988154364876415267155522003 : Int) * 5443434816656192747943463711856985788344477478169337985448132214289079610946069579327317354783163536253969807435214662817326732704268995863145697643537004711469 * (3688124495407416818532352 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G002082E2LogY) * q11EdgeS004G002082E2LogP6) / ((1 : Rat) - (q11EdgeS004G002082E2LogY ^ 2))) = N3.frac (25989325014097545797687757212192528834821148685078032196052503991272752577382015415453609496064801352818732061660180973384988154364876415267155522003) (5344768545602769798353330379813824287863837264551179409129367809914478569615204879567650275642592778791738810603556190694902618894147608977153005844536678678528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5344768545602769798353330379813824287863837264551179409129367809914478569615204879567650275642592778791738810603556190694902618894147608977153005844536678678528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2672384272801384899176665189906912143931918632275589704564683904957239284807602439783825137821296389395869405301778095347451309447073804488576502922268339339264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (25989325014097545797687757212192528834821148685078032196052503991272752577382015415453609496064801352818732061660180973384988154364876415267155522003 : Int) * (2672384272801384899176665189906912143931918632275589704564683904957239284807602439783825137821296389395869405301778095347451309447073804488576502922268339339264 : Int) = (25989325014097545797687757212192528834821148685078032196052503991272752577382015415453609496064801352818732061660180973384988154364876415267155522003 : Int) * 1 * 5344768545602769798353330379813824287863837264551179409129367809914478569615204879567650275642592778791738810603556190694902618894147608977153005844536678678528 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G002082E2LogY) * q11EdgeS004G002082E2LogP6) / ((1 : Rat) - (q11EdgeS004G002082E2LogY ^ 2)))) = N3.frac (25989325014097545797687757212192528834821148685078032196052503991272752577382015415453609496064801352818732061660180973384988154364876415267155522003) (2672384272801384899176665189906912143931918632275589704564683904957239284807602439783825137821296389395869405301778095347451309447073804488576502922268339339264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge61 : (q11EdgeS004G002082E2LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS004G002082E2LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge62 : (q11EdgeS004G002082E2LogK : Rat) = N3.frac (-1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-1 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hBridge66 : (q11EdgeS004G002082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((419291211007 : Int) * 1099511627776 - (838582422013 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G002082E2LogUp - q11EdgeS004G002082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (838582422013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (838582422013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (838582422013 : Int) = (1 : Int) * 1099511627776 * (838582422013 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G002082E2LogUp - q11EdgeS004G002082E2LogDown) / q11EdgeS004G002082E2LogDown) = N3.frac (1) (838582422013) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (557935582874014135535711610740297102669633100199103828354858188825842884117939827863770760182193767294998772927023183264500400215244517765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2672384272801384899176665189906912143931918632275589704564683904957239284807602439783825137821296389395869405301778095347451309447073804488576502922268339339264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (146981135004076169454716585444880167916255524775157433751057614772648160664418134188110382580171301416772817291597795244109822019589059246871707660724758663659520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-151149498572724841334844955287640689667587280892039984767809371642400271387031847169104426557916120372940560701882087516898563785021220232 : Int) * 2672384272801384899176665189906912143931918632275589704564683904957239284807602439783825137821296389395869405301778095347451309447073804488576502922268339339264 - (25989325014097545797687757212192528834821148685078032196052503991272752577382015415453609496064801352818732061660180973384988154364876415267155522003 : Int) * 557935582874014135535711610740297102669633100199103828354858188825842884117939827863770760182193767294998772927023183264500400215244517765) * (146981135004076169454716585444880167916255524775157433751057614772648160664418134188110382580171301416772817291597795244109822019589059246871707660724758663659520 : Int) = (-39818440583901903879581794371295113594002895111440741926665805151154563040477057674105044684486162164063462307537451594096997068104556032224935965516999154349141 : Int) * 557935582874014135535711610740297102669633100199103828354858188825842884117939827863770760182193767294998772927023183264500400215244517765 * 2672384272801384899176665189906912143931918632275589704564683904957239284807602439783825137821296389395869405301778095347451309447073804488576502922268339339264 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G002082E2LogY * q11EdgeS004G002082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G002082E2LogY) * q11EdgeS004G002082E2LogP6) / ((1 : Rat) - (q11EdgeS004G002082E2LogY ^ 2))))) = N3.frac (-39818440583901903879581794371295113594002895111440741926665805151154563040477057674105044684486162164063462307537451594096997068104556032224935965516999154349141) (146981135004076169454716585444880167916255524775157433751057614772648160664418134188110382580171301416772817291597795244109822019589059246871707660724758663659520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G002082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (146981135004076169454716585444880167916255524775157433751057614772648160664418134188110382580171301416772817291597795244109822019589059246871707660724758663659520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (14017213344962708421203287643898026267648270108714812636476289250626388613168538492976225145356302396466523865852145695124609186133294987380190626213527552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-39818440583901903879581794371295113594002895111440741926665805151154563040477057674105044684486162164063462307537451594096997068104556032224935965516999154349141 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 146981135004076169454716585444880167916255524775157433751057614772648160664418134188110382580171301416772817291597795244109822019589059246871707660724758663659520) * (14017213344962708421203287643898026267648270108714812636476289250626388613168538492976225145356302396466523865852145695124609186133294987380190626213527552000000000000000000000 : Int) = (-13513374319789694439009379832096512432051825435310435039465494820570065424520581796068337870554422001707260310852269937050289154134206804349774302437770345008837864323597537861 : Int) * 146981135004076169454716585444880167916255524775157433751057614772648160664418134188110382580171301416772817291597795244109822019589059246871707660724758663659520 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G002082E2LogY * q11EdgeS004G002082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G002082E2LogY) * q11EdgeS004G002082E2LogP6) / ((1 : Rat) - (q11EdgeS004G002082E2LogY ^ 2))))) + ((q11EdgeS004G002082E2LogK : Rat) * L2.hi)) = N3.frac (-13513374319789694439009379832096512432051825435310435039465494820570065424520581796068337870554422001707260310852269937050289154134206804349774302437770345008837864323597537861) (14017213344962708421203287643898026267648270108714812636476289250626388613168538492976225145356302396466523865852145695124609186133294987380190626213527552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (557935582874014135535711610740297102669633100199103828354858188825842884117939827863770760182193767294998772927023183264500400215244517765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2672384272801384899176665189906912143931918632275589704564683904957239284807602439783825137821296389395869405301778095347451309447073804488576502922268339339264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (146981135004076169454716585444880167916255524775157433751057614772648160664418134188110382580171301416772817291597795244109822019589059246871707660724758663659520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-151149498572724841334844955287640689667587280892039984767809371642400271387031847169104426557916120372940560701882087516898563785021220232 : Int) * 2672384272801384899176665189906912143931918632275589704564683904957239284807602439783825137821296389395869405301778095347451309447073804488576502922268339339264 + (25989325014097545797687757212192528834821148685078032196052503991272752577382015415453609496064801352818732061660180973384988154364876415267155522003 : Int) * 557935582874014135535711610740297102669633100199103828354858188825842884117939827863770760182193767294998772927023183264500400215244517765) * (146981135004076169454716585444880167916255524775157433751057614772648160664418134188110382580171301416772817291597795244109822019589059246871707660724758663659520 : Int) = (-39818440581043078128031064333549460300661716939610415571307221609588787601437054890593022988786265119496334158727391067314377161032207335244799559837612046928811 : Int) * 557935582874014135535711610740297102669633100199103828354858188825842884117939827863770760182193767294998772927023183264500400215244517765 * 2672384272801384899176665189906912143931918632275589704564683904957239284807602439783825137821296389395869405301778095347451309447073804488576502922268339339264 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G002082E2LogY * q11EdgeS004G002082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082E2LogY) * q11EdgeS004G002082E2LogP6) / ((1 : Rat) - (q11EdgeS004G002082E2LogY ^ 2))))) = N3.frac (-39818440581043078128031064333549460300661716939610415571307221609588787601437054890593022988786265119496334158727391067314377161032207335244799559837612046928811) (146981135004076169454716585444880167916255524775157433751057614772648160664418134188110382580171301416772817291597795244109822019589059246871707660724758663659520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (146981135004076169454716585444880167916255524775157433751057614772648160664418134188110382580171301416772817291597795244109822019589059246871707660724758663659520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (838582422013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (146981135004076169454716585444880167916255524775157433751057614772648160664418134188110382580171301416772817291597795244109822019589059246871707660724758663659520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-39818440581043078128031064333549460300661716939610415571307221609588787601437054890593022988786265119496334158727391067314377161032207335244799559837612046928811 : Int) * 838582422013 + (1 : Int) * 146981135004076169454716585444880167916255524775157433751057614772648160664418134188110382580171301416772817291597795244109822019589059246871707660724758663659520) * (146981135004076169454716585444880167916255524775157433751057614772648160664418134188110382580171301416772817291597795244109822019589059246871707660724758663659520 : Int) = (-39818440580867804796339647581979716369546412096252088461260191335299963763907470409538239400758232025409123645753343680684401772378138764788780428266853389945771 : Int) * 146981135004076169454716585444880167916255524775157433751057614772648160664418134188110382580171301416772817291597795244109822019589059246871707660724758663659520 * 838582422013 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G002082E2LogY * q11EdgeS004G002082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082E2LogY) * q11EdgeS004G002082E2LogP6) / ((1 : Rat) - (q11EdgeS004G002082E2LogY ^ 2))))) + ((q11EdgeS004G002082E2LogUp - q11EdgeS004G002082E2LogDown) / q11EdgeS004G002082E2LogDown)) = N3.frac (-39818440580867804796339647581979716369546412096252088461260191335299963763907470409538239400758232025409123645753343680684401772378138764788780428266853389945771) (146981135004076169454716585444880167916255524775157433751057614772648160664418134188110382580171301416772817291597795244109822019589059246871707660724758663659520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G002082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (146981135004076169454716585444880167916255524775157433751057614772648160664418134188110382580171301416772817291597795244109822019589059246871707660724758663659520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (14017213344962708421203287643898026267648270108714812636476289250626388613168538492976225145356302396466523865852145695124609186133294987380190626213527552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-39818440580867804796339647581979716369546412096252088461260191335299963763907470409538239400758232025409123645753343680684401772378138764788780428266853389945771 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 146981135004076169454716585444880167916255524775157433751057614772648160664418134188110382580171301416772817291597795244109822019589059246871707660724758663659520) * (14017213344962708421203287643898026267648270108714812636476289250626388613168538492976225145356302396466523865852145695124609186133294987380190626213527552000000000000000000000 : Int) = (-13513374319500340202083384203327641754684500644295426720247634661589719058561352815113266092791785028055140765453149681119448841842297103700487521196378703043902398734005104059 : Int) * 146981135004076169454716585444880167916255524775157433751057614772648160664418134188110382580171301416772817291597795244109822019589059246871707660724758663659520 * 1000000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G002082E2LogY * q11EdgeS004G002082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082E2LogY) * q11EdgeS004G002082E2LogP6) / ((1 : Rat) - (q11EdgeS004G002082E2LogY ^ 2))))) + ((q11EdgeS004G002082E2LogUp - q11EdgeS004G002082E2LogDown) / q11EdgeS004G002082E2LogDown)) + ((q11EdgeS004G002082E2LogK : Rat) * L2.lo)) = N3.frac (-13513374319500340202083384203327641754684500644295426720247634661589719058561352815113266092791785028055140765453149681119448841842297103700487521196378703043902398734005104059) (14017213344962708421203287643898026267648270108714812636476289250626388613168538492976225145356302396466523865852145695124609186133294987380190626213527552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (14017213344962708421203287643898026267648270108714812636476289250626388613168538492976225145356302396466523865852145695124609186133294987380190626213527552000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1059990443853 : Int) * 14017213344962708421203287643898026267648270108714812636476289250626388613168538492976225145356302396466523865852145695124609186133294987380190626213527552000000000000000000000 ≤ (-13513374319789694439009379832096512432051825435310435039465494820570065424520581796068337870554422001707260310852269937050289154134206804349774302437770345008837864323597537861 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10852398499435373877597515617219627053870591812821969531588741173542882855532765814648304369460175998094269096845229519012563081272795008259289612596100547497833938146100772864 rfl
  have hInt115 : (-13513374319789694439009379832096512432051825435310435039465494820570065424520581796068337870554422001707260310852269937050289154134206804349774302437770345008837864323597537861 : Int) * 1099511627776 < ((-1059990443853 : Int)+1) * 14017213344962708421203287643898026267648270108714812636476289250626388613168538492976225145356302396466523865852145695124609186133294987380190626213527552000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3164814845527334543605772026678399213777678295892843104887548077083505757635772678327920775896126398372254769006916176112046104860499979120901013617427004502166061853899227135 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G002082E2LogY * q11EdgeS004G002082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G002082E2LogY) * q11EdgeS004G002082E2LogP6) / ((1 : Rat) - (q11EdgeS004G002082E2LogY ^ 2))))) + ((q11EdgeS004G002082E2LogK : Rat) * L2.hi))) = N3.frac (-1059990443853) 1099511627776 := root129_rdn_cert (-1059990443853 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (14017213344962708421203287643898026267648270108714812636476289250626388613168538492976225145356302396466523865852145695124609186133294987380190626213527552000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1059990443829 : Int)-1) * 14017213344962708421203287643898026267648270108714812636476289250626388613168538492976225145356302396466523865852145695124609186133294987380190626213527552000000000000000000000 < (-13513374319500340202083384203327641754684500644295426720247634661589719058561352815113266092791785028055140765453149681119448841842297103700487521196378703043902398734005104059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6604839611676900427043513156948026141351195621792525464652865637253997252481053966910224280669605793696064379137828378744368036709203234677051454072551736703046392196645257215 rfl
  have hInt119 : (-13513374319500340202083384203327641754684500644295426720247634661589719058561352815113266092791785028055140765453149681119448841842297103700487521196378703043902398734005104059 : Int) * 1099511627776 ≤ (-1059990443829 : Int) * 14017213344962708421203287643898026267648270108714812636476289250626388613168538492976225145356302396466523865852145695124609186133294987380190626213527552000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7412373733285807994159774486950000126297074486922287171823423613372391360687484526066000864686696602770459486714317316380241149424091752703139172140975815296953607803354742784 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G002082E2LogY * q11EdgeS004G002082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082E2LogY) * q11EdgeS004G002082E2LogP6) / ((1 : Rat) - (q11EdgeS004G002082E2LogY ^ 2))))) + ((q11EdgeS004G002082E2LogUp - q11EdgeS004G002082E2LogDown) / q11EdgeS004G002082E2LogDown)) + ((q11EdgeS004G002082E2LogK : Rat) * L2.lo))) = N3.frac (-1059990443829) 1099511627776 := root129_rup_cert (-1059990443829 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G002082E2LogPositive.lo = N3.frac (-1059990443853) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G002082E2LogPositive.hi = N3.frac (-1059990443829) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1059990443853 : Int) * 1099511627776 = (-1059990443853 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G002082E2LogY * q11EdgeS004G002082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G002082E2LogY) * q11EdgeS004G002082E2LogP6) / ((1 : Rat) - (q11EdgeS004G002082E2LogY ^ 2))))) + ((q11EdgeS004G002082E2LogK : Rat) * L2.hi))) = q11EdgeS004G002082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1059990443829 : Int) * 1099511627776 = (-1059990443829 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G002082E2LogY * q11EdgeS004G002082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082E2LogY) * q11EdgeS004G002082E2LogP6) / ((1 : Rat) - (q11EdgeS004G002082E2LogY ^ 2))))) + ((q11EdgeS004G002082E2LogUp - q11EdgeS004G002082E2LogDown) / q11EdgeS004G002082E2LogDown)) + ((q11EdgeS004G002082E2LogK : Rat) * L2.lo))) = q11EdgeS004G002082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G002082E2LogValue : QI := ⟨((-1059990443853 : Rat) / 1099511627776), ((-1059990443829 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G002082E2LogValue_exact : logI q11EdgeS004G002082E2LogArgument = q11EdgeS004G002082E2LogValue := by
  refine q11LogI082_exact q11EdgeS004G002082E2LogArgument q11EdgeS004G002082E2LogK q11EdgeS004G002082E2LogPositive q11EdgeS004G002082E2LogValue q11EdgeS004G002082E2LogK_exact q11EdgeS004G002082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082E2LogArgument = N3.frac (17503534885591005411073708541868430411121) (45899698416464698554626229918678025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (45899698416464698554626229918678025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45899698416464698554626229918678024999999 rfl
  have hInt7 : (0 : Int) * 45899698416464698554626229918678025000000 < (17503534885591005411073708541868430411121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17503534885591005411073708541868430411120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G002082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G002082E2LogPositive.lo = N3.frac (-1059990443853) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G002082E2LogPositive.hi = N3.frac (-1059990443829) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G002082E2LogValue.lo = N3.frac (-1059990443853) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G002082E2LogValue.hi = N3.frac (-1059990443829) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1059990443853 : Int) * 1099511627776 = (-1059990443853 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G002082E2LogPositive.lo = q11EdgeS004G002082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1059990443829 : Int) * 1099511627776 = (-1059990443829 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G002082E2LogPositive.hi = q11EdgeS004G002082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G002082E2AtanMagnitude : Rat := ((50656531178416356761 : Rat) / 122218864070000000000)
def q11EdgeS004G002082E2AtanReduced : Rat := ((50656531178416356761 : Rat) / 122218864070000000000)
def q11EdgeS004G002082E2AtanRatio : Rat := ((-20905801713167286478 : Rat) / 295094259318416356761)
def q11EdgeS004G002082E2AtanDown : Rat := ((-4868396145 : Rat) / 68719476736)
def q11EdgeS004G002082E2AtanUp : Rat := ((-77894338319 : Rat) / 1099511627776)
def q11EdgeS004G002082E2AtanIndex : Nat := 2
theorem q11EdgeS004G002082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G002082E2AtanArgument = q11EdgeS004G002082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS004G002082E2AtanArgument = N3.frac (50656531178416356761) (122218864070000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt5 : (0 : Int) * 122218864070000000000 ≤ (50656531178416356761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50656531178416356761 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G002082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G002082E2AtanMagnitude = N3.frac (50656531178416356761) (122218864070000000000) := rfl
  have hInt8 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50656531178416356761 : Int) * 122218864070000000000 = (50656531178416356761 : Int) * 122218864070000000000 := rfl
  have hBridge11 : q11EdgeS004G002082E2AtanArgument = q11EdgeS004G002082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G002082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS004G002082E2AtanMagnitude = q11EdgeS004G002082E2AtanReduced := by
  have hBridge1 : q11EdgeS004G002082E2AtanMagnitude = N3.frac (50656531178416356761) (122218864070000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (50656531178416356761 : Int) * 1 ≤ (1 : Int) * 122218864070000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71562332891583643239 rfl
  have hBridge6 : q11EdgeS004G002082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G002082E2AtanReduced = N3.frac (50656531178416356761) (122218864070000000000) := rfl
  have hInt8 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50656531178416356761 : Int) * 122218864070000000000 = (50656531178416356761 : Int) * 122218864070000000000 := rfl
  have hBridge11 : q11EdgeS004G002082E2AtanMagnitude = q11EdgeS004G002082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G002082E2AtanIndex_exact : atIdx q11EdgeS004G002082E2AtanReduced = q11EdgeS004G002082E2AtanIndex := by
  have hBridge1 : q11EdgeS004G002082E2AtanReduced = N3.frac (50656531178416356761) (122218864070000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt12 : (1 : Int) * 122218864070000000000 ≤ (50656531178416356761 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 283033385357330854088 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G002082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt24 : (3 : Int) * 122218864070000000000 ≤ (50656531178416356761 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38595657217330854088 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G002082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (50656531178416356761 : Int) * 8 < (5 : Int) * 122218864070000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205842070922669145911 rfl
  have hBridge37 : q11EdgeS004G002082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G002082E2AtanIndex]
theorem q11EdgeS004G002082E2AtanRatio_exact : (q11EdgeS004G002082E2AtanReduced - (q11EdgeS004G002082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS004G002082E2AtanReduced * ((q11EdgeS004G002082E2AtanIndex : Rat) / 4)) = q11EdgeS004G002082E2AtanRatio := by
  have hBridge1 : q11EdgeS004G002082E2AtanReduced = N3.frac (50656531178416356761) (122218864070000000000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G002082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G002082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G002082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G002082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((50656531178416356761 : Int) * 2 - (1 : Int) * 122218864070000000000) * (122218864070000000000 : Int) = (-10452900856583643239 : Int) * 122218864070000000000 * 2 := rfl
  have hBridge16 : (q11EdgeS004G002082E2AtanReduced - ((q11EdgeS004G002082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-10452900856583643239) (122218864070000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (244437728140000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50656531178416356761 : Int) * (1 : Int) * (244437728140000000000 : Int) = (50656531178416356761 : Int) * 122218864070000000000 * 2 := rfl
  have hBridge22 : (q11EdgeS004G002082E2AtanReduced * ((q11EdgeS004G002082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (50656531178416356761) (244437728140000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (244437728140000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (244437728140000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 244437728140000000000 + (50656531178416356761 : Int) * 1) * (244437728140000000000 : Int) = (295094259318416356761 : Int) * 1 * 244437728140000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G002082E2AtanReduced * ((q11EdgeS004G002082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (295094259318416356761) (244437728140000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (244437728140000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (295094259318416356761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (295094259318416356761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-10452900856583643239 : Int) * 244437728140000000000 * (295094259318416356761 : Int) = (-20905801713167286478 : Int) * 122218864070000000000 * (295094259318416356761 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G002082E2AtanReduced - ((q11EdgeS004G002082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G002082E2AtanReduced * ((q11EdgeS004G002082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-20905801713167286478) (295094259318416356761) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G002082E2AtanRatio = N3.frac (-20905801713167286478) (295094259318416356761) := rfl
  have hInt35 : (295094259318416356761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (295094259318416356761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-20905801713167286478 : Int) * 295094259318416356761 = (-20905801713167286478 : Int) * 295094259318416356761 := rfl
  have hBridge38 : ((q11EdgeS004G002082E2AtanReduced - ((q11EdgeS004G002082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G002082E2AtanReduced * ((q11EdgeS004G002082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G002082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G002082E2AtanDown_exact : rdn q11EdgeS004G002082E2AtanRatio = q11EdgeS004G002082E2AtanDown := by
  have hBridge1 : q11EdgeS004G002082E2AtanRatio = N3.frac (-20905801713167286478) (295094259318416356761) := rfl
  have hInt2 : 0 < (295094259318416356761 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-77894338320 : Int) * 295094259318416356761 ≤ (-20905801713167286478 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31683692144459368592 rfl
  have hInt4 : (-20905801713167286478 : Int) * 1099511627776 < ((-77894338320 : Int)+1) * 295094259318416356761 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263410567173956988168 rfl
  have hBridge5 : (rdn q11EdgeS004G002082E2AtanRatio) = N3.frac (-77894338320) 1099511627776 := root129_rdn_cert (-77894338320 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G002082E2AtanDown = N3.frac (-4868396145) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-77894338320 : Int) * 68719476736 = (-4868396145 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G002082E2AtanRatio) = q11EdgeS004G002082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G002082E2AtanUp_exact : rup q11EdgeS004G002082E2AtanRatio = q11EdgeS004G002082E2AtanUp := by
  have hBridge1 : q11EdgeS004G002082E2AtanRatio = N3.frac (-20905801713167286478) (295094259318416356761) := rfl
  have hInt2 : 0 < (295094259318416356761 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-77894338319 : Int)-1) * 295094259318416356761 < (-20905801713167286478 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31683692144459368591 rfl
  have hInt4 : (-20905801713167286478 : Int) * 1099511627776 ≤ (-77894338319 : Int) * 295094259318416356761 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 263410567173956988169 rfl
  have hBridge5 : (rup q11EdgeS004G002082E2AtanRatio) = N3.frac (-77894338319) 1099511627776 := root129_rup_cert (-77894338319 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G002082E2AtanUp = N3.frac (-77894338319) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-77894338319 : Int) * 1099511627776 = (-77894338319 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G002082E2AtanRatio) = q11EdgeS004G002082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G002082E2AtanH0 : Rat := ((180536148596224560018140663931785950872394616063406426421660607135692053102189634316322191640262429625900441177 : Rat) / (77 * 2 ^ 360))
def q11EdgeS004G002082E2AtanH1 : Rat := ((38178984129197521273364816074489964969483397685667591806881432986101580404553098883659157 : Rat) / (231 * 2 ^ 288))
def q11EdgeS004G002082E2AtanH2 : Rat := ((8080088880466101091217138269258034626026656595037335762041314246397 : Rat) / (385 * 2 ^ 216))
def q11EdgeS004G002082E2AtanH3 : Rat := ((244354539171823966753418149707393505587463751 : Rat) / (77 * 2 ^ 144))
def q11EdgeS004G002082E2AtanH4 : Rat := ((51732719782344239601431 : Rat) / (99 * 2 ^ 72))
def q11EdgeS004G002082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G002082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G002082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G002082E2AtanP1 : Rat := ((23701281024650861025 : Rat) / (1 * 2 ^ 72))
def q11EdgeS004G002082E2AtanP2 : Rat := ((561750722209474968698610999273864050625 : Rat) / (1 * 2 ^ 144))
def q11EdgeS004G002082E2AtanP3 : Rat := ((13314211732887346079471131995086332673297749251700439390625 : Rat) / (1 * 2 ^ 216))
def q11EdgeS004G002082E2AtanP4 : Rat := ((315563873902866713858624020989753270259615321288471387069637166974732562890625 : Rat) / (1 * 2 ^ 288))
def q11EdgeS004G002082E2AtanP5 : Rat := ((7479268056599331890800033907255422618237176495972385360440069159854664173189727484983869150390625 : Rat) / (1 * 2 ^ 360))
def q11EdgeS004G002082E2AtanP6 : Rat := ((177268234068155066988064882993350822161636206917443141958688106575101992430368233166372466390599595683689121337890625 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS004G002082E2AtanH6_exact : hsum (-q11EdgeS004G002082E2AtanDown ^ 2) 6 0 = q11EdgeS004G002082E2AtanH6 := by
  have hBridge1 : q11EdgeS004G002082E2AtanDown = N3.frac (-4868396145) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4868396145 : Int) * (-4868396145 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (23701281024650861025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G002082E2AtanDown * q11EdgeS004G002082E2AtanDown) = N3.frac (23701281024650861025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082E2AtanDown ^ 2) = (q11EdgeS004G002082E2AtanDown * q11EdgeS004G002082E2AtanDown) := pow_two q11EdgeS004G002082E2AtanDown
  have hBridge8 : (q11EdgeS004G002082E2AtanDown ^ 2) = N3.frac (23701281024650861025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082E2AtanDown ^ 2)) = N3.frac (-23701281024650861025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23701281024650861025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G002082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G002082E2AtanH5_exact : hsum (-q11EdgeS004G002082E2AtanDown ^ 2) 5 1 = q11EdgeS004G002082E2AtanH5 := by
  have hBridge1 : q11EdgeS004G002082E2AtanDown = N3.frac (-4868396145) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4868396145 : Int) * (-4868396145 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (23701281024650861025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G002082E2AtanDown * q11EdgeS004G002082E2AtanDown) = N3.frac (23701281024650861025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082E2AtanDown ^ 2) = (q11EdgeS004G002082E2AtanDown * q11EdgeS004G002082E2AtanDown) := pow_two q11EdgeS004G002082E2AtanDown
  have hBridge8 : (q11EdgeS004G002082E2AtanDown ^ 2) = N3.frac (23701281024650861025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082E2AtanDown ^ 2)) = N3.frac (-23701281024650861025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23701281024650861025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-23701281024650861025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G002082E2AtanDown ^ 2)) * q11EdgeS004G002082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G002082E2AtanDown ^ 2)) * q11EdgeS004G002082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G002082E2AtanDown ^ 2)) * q11EdgeS004G002082E2AtanH6)) = q11EdgeS004G002082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082E2AtanDown ^ 2) 5 0 q11EdgeS004G002082E2AtanH6 q11EdgeS004G002082E2AtanH5 q11EdgeS004G002082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cf4c8b0ffc0291fe : q11EdgeS004G002082E2AtanH4 = N3.frac (51732719782344239601431) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS004G002082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082E2AtanH4_exact : hsum (-q11EdgeS004G002082E2AtanDown ^ 2) 4 2 = q11EdgeS004G002082E2AtanH4 := by
  have hBridge1 : q11EdgeS004G002082E2AtanDown = N3.frac (-4868396145) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4868396145 : Int) * (-4868396145 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (23701281024650861025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G002082E2AtanDown * q11EdgeS004G002082E2AtanDown) = N3.frac (23701281024650861025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082E2AtanDown ^ 2) = (q11EdgeS004G002082E2AtanDown * q11EdgeS004G002082E2AtanDown) := pow_two q11EdgeS004G002082E2AtanDown
  have hBridge8 : (q11EdgeS004G002082E2AtanDown ^ 2) = N3.frac (23701281024650861025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082E2AtanDown ^ 2)) = N3.frac (-23701281024650861025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23701281024650861025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082E2AtanH4 = N3.frac (51732719782344239601431) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_cf4c8b0ffc0291fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-23701281024650861025 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-23701281024650861025 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G002082E2AtanDown ^ 2)) * q11EdgeS004G002082E2AtanH5) = N3.frac (-23701281024650861025) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-23701281024650861025 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51732719782344239601431 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G002082E2AtanDown ^ 2)) * q11EdgeS004G002082E2AtanH5)) = N3.frac (51732719782344239601431) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51732719782344239601431 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51732719782344239601431 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G002082E2AtanDown ^ 2)) * q11EdgeS004G002082E2AtanH5)) = q11EdgeS004G002082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082E2AtanDown ^ 2) 4 1 q11EdgeS004G002082E2AtanH5 q11EdgeS004G002082E2AtanH4 q11EdgeS004G002082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_37f3bae1edd3123f : q11EdgeS004G002082E2AtanH3 = N3.frac (244354539171823966753418149707393505587463751) (((77 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS004G002082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082E2AtanH3_exact : hsum (-q11EdgeS004G002082E2AtanDown ^ 2) 3 3 = q11EdgeS004G002082E2AtanH3 := by
  have hBridge1 : q11EdgeS004G002082E2AtanDown = N3.frac (-4868396145) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4868396145 : Int) * (-4868396145 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (23701281024650861025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G002082E2AtanDown * q11EdgeS004G002082E2AtanDown) = N3.frac (23701281024650861025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082E2AtanDown ^ 2) = (q11EdgeS004G002082E2AtanDown * q11EdgeS004G002082E2AtanDown) := pow_two q11EdgeS004G002082E2AtanDown
  have hBridge8 : (q11EdgeS004G002082E2AtanDown ^ 2) = N3.frac (23701281024650861025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082E2AtanDown ^ 2)) = N3.frac (-23701281024650861025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23701281024650861025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082E2AtanH3 = N3.frac (244354539171823966753418149707393505587463751) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_37f3bae1edd3123f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082E2AtanH4 = N3.frac (51732719782344239601431) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_cf4c8b0ffc0291fe
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-23701281024650861025 : Int) * (51732719782344239601431 : Int) * (((11 * 2 ^ 144 : Nat) : Int) : Int) = (-136236858858983971924964470248352996902975 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082E2AtanDown ^ 2)) * q11EdgeS004G002082E2AtanH4) = N3.frac (-136236858858983971924964470248352996902975) (((11 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 144 : Nat) : Int) + (-136236858858983971924964470248352996902975 : Int) * 7) * (((77 * 2 ^ 144 : Nat) : Int) : Int) = (244354539171823966753418149707393505587463751 : Int) * 7 * ((11 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G002082E2AtanDown ^ 2)) * q11EdgeS004G002082E2AtanH4)) = N3.frac (244354539171823966753418149707393505587463751) (((77 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (244354539171823966753418149707393505587463751 : Int) * ((77 * 2 ^ 144 : Nat) : Int) = (244354539171823966753418149707393505587463751 : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G002082E2AtanDown ^ 2)) * q11EdgeS004G002082E2AtanH4)) = q11EdgeS004G002082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082E2AtanDown ^ 2) 3 2 q11EdgeS004G002082E2AtanH4 q11EdgeS004G002082E2AtanH3 q11EdgeS004G002082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a2786281527976ff : q11EdgeS004G002082E2AtanH2 = N3.frac (8080088880466101091217138269258034626026656595037335762041314246397) (((385 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS004G002082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082E2AtanH2_exact : hsum (-q11EdgeS004G002082E2AtanDown ^ 2) 2 4 = q11EdgeS004G002082E2AtanH2 := by
  have hBridge1 : q11EdgeS004G002082E2AtanDown = N3.frac (-4868396145) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4868396145 : Int) * (-4868396145 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (23701281024650861025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G002082E2AtanDown * q11EdgeS004G002082E2AtanDown) = N3.frac (23701281024650861025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082E2AtanDown ^ 2) = (q11EdgeS004G002082E2AtanDown * q11EdgeS004G002082E2AtanDown) := pow_two q11EdgeS004G002082E2AtanDown
  have hBridge8 : (q11EdgeS004G002082E2AtanDown ^ 2) = N3.frac (23701281024650861025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082E2AtanDown ^ 2)) = N3.frac (-23701281024650861025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23701281024650861025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082E2AtanH2 = N3.frac (8080088880466101091217138269258034626026656595037335762041314246397) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_a2786281527976ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082E2AtanH3 = N3.frac (244354539171823966753418149707393505587463751) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_37f3bae1edd3123f
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-23701281024650861025 : Int) * (244354539171823966753418149707393505587463751 : Int) * (((77 * 2 ^ 216 : Nat) : Int) : Int) = (-5791515602560456904509972476917732505653150160989160908126204775 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082E2AtanDown ^ 2)) * q11EdgeS004G002082E2AtanH3) = N3.frac (-5791515602560456904509972476917732505653150160989160908126204775) (((77 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 216 : Nat) : Int) + (-5791515602560456904509972476917732505653150160989160908126204775 : Int) * 5) * (((385 * 2 ^ 216 : Nat) : Int) : Int) = (8080088880466101091217138269258034626026656595037335762041314246397 : Int) * 5 * ((77 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G002082E2AtanDown ^ 2)) * q11EdgeS004G002082E2AtanH3)) = N3.frac (8080088880466101091217138269258034626026656595037335762041314246397) (((385 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (8080088880466101091217138269258034626026656595037335762041314246397 : Int) * ((385 * 2 ^ 216 : Nat) : Int) = (8080088880466101091217138269258034626026656595037335762041314246397 : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G002082E2AtanDown ^ 2)) * q11EdgeS004G002082E2AtanH3)) = q11EdgeS004G002082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082E2AtanDown ^ 2) 2 3 q11EdgeS004G002082E2AtanH3 q11EdgeS004G002082E2AtanH2 q11EdgeS004G002082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f2668ab7e91d33b3 : q11EdgeS004G002082E2AtanH1 = N3.frac (38178984129197521273364816074489964969483397685667591806881432986101580404553098883659157) (((231 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS004G002082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082E2AtanH1_exact : hsum (-q11EdgeS004G002082E2AtanDown ^ 2) 1 5 = q11EdgeS004G002082E2AtanH1 := by
  have hBridge1 : q11EdgeS004G002082E2AtanDown = N3.frac (-4868396145) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4868396145 : Int) * (-4868396145 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (23701281024650861025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G002082E2AtanDown * q11EdgeS004G002082E2AtanDown) = N3.frac (23701281024650861025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082E2AtanDown ^ 2) = (q11EdgeS004G002082E2AtanDown * q11EdgeS004G002082E2AtanDown) := pow_two q11EdgeS004G002082E2AtanDown
  have hBridge8 : (q11EdgeS004G002082E2AtanDown ^ 2) = N3.frac (23701281024650861025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082E2AtanDown ^ 2)) = N3.frac (-23701281024650861025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23701281024650861025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082E2AtanH1 = N3.frac (38178984129197521273364816074489964969483397685667591806881432986101580404553098883659157) (((231 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_f2668ab7e91d33b3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082E2AtanH2 = N3.frac (8080088880466101091217138269258034626026656595037335762041314246397) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_a2786281527976ff
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-23701281024650861025 : Int) * (8080088880466101091217138269258034626026656595037335762041314246397 : Int) * (((77 * 2 ^ 288 : Nat) : Int) : Int) = (-38301691452016724199872344271746572750575308576060812011431078223900288470657010795385 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082E2AtanDown ^ 2)) * q11EdgeS004G002082E2AtanH2) = N3.frac (-38301691452016724199872344271746572750575308576060812011431078223900288470657010795385) (((77 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 288 : Nat) : Int) + (-38301691452016724199872344271746572750575308576060812011431078223900288470657010795385 : Int) * 3) * (((231 * 2 ^ 288 : Nat) : Int) : Int) = (38178984129197521273364816074489964969483397685667591806881432986101580404553098883659157 : Int) * 3 * ((77 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G002082E2AtanDown ^ 2)) * q11EdgeS004G002082E2AtanH2)) = N3.frac (38178984129197521273364816074489964969483397685667591806881432986101580404553098883659157) (((231 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (38178984129197521273364816074489964969483397685667591806881432986101580404553098883659157 : Int) * ((231 * 2 ^ 288 : Nat) : Int) = (38178984129197521273364816074489964969483397685667591806881432986101580404553098883659157 : Int) * ((231 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G002082E2AtanDown ^ 2)) * q11EdgeS004G002082E2AtanH2)) = q11EdgeS004G002082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082E2AtanDown ^ 2) 1 4 q11EdgeS004G002082E2AtanH2 q11EdgeS004G002082E2AtanH1 q11EdgeS004G002082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_54dff5d4a7498d16 : q11EdgeS004G002082E2AtanH0 = N3.frac (180536148596224560018140663931785950872394616063406426421660607135692053102189634316322191640262429625900441177) (((77 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS004G002082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082E2AtanH0_exact : hsum (-q11EdgeS004G002082E2AtanDown ^ 2) 0 6 = q11EdgeS004G002082E2AtanH0 := by
  have hBridge1 : q11EdgeS004G002082E2AtanDown = N3.frac (-4868396145) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4868396145 : Int) * (-4868396145 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (23701281024650861025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G002082E2AtanDown * q11EdgeS004G002082E2AtanDown) = N3.frac (23701281024650861025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082E2AtanDown ^ 2) = (q11EdgeS004G002082E2AtanDown * q11EdgeS004G002082E2AtanDown) := pow_two q11EdgeS004G002082E2AtanDown
  have hBridge8 : (q11EdgeS004G002082E2AtanDown ^ 2) = N3.frac (23701281024650861025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082E2AtanDown ^ 2)) = N3.frac (-23701281024650861025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23701281024650861025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082E2AtanH0 = N3.frac (180536148596224560018140663931785950872394616063406426421660607135692053102189634316322191640262429625900441177) (((77 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_54dff5d4a7498d16
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082E2AtanH1 = N3.frac (38178984129197521273364816074489964969483397685667591806881432986101580404553098883659157) (((231 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_f2668ab7e91d33b3
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-23701281024650861025 : Int) * (38178984129197521273364816074489964969483397685667591806881432986101580404553098883659157 : Int) * (((77 * 2 ^ 360 : Nat) : Int) : Int) = (-301630277360598529349342020993000235532940202534203622800797672288041831635215830382631235364760507558551975 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((231 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082E2AtanDown ^ 2)) * q11EdgeS004G002082E2AtanH1) = N3.frac (-301630277360598529349342020993000235532940202534203622800797672288041831635215830382631235364760507558551975) (((77 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 360 : Nat) : Int) + (-301630277360598529349342020993000235532940202534203622800797672288041831635215830382631235364760507558551975 : Int) * 1) * (((77 * 2 ^ 360 : Nat) : Int) : Int) = (180536148596224560018140663931785950872394616063406426421660607135692053102189634316322191640262429625900441177 : Int) * 1 * ((77 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G002082E2AtanDown ^ 2)) * q11EdgeS004G002082E2AtanH1)) = N3.frac (180536148596224560018140663931785950872394616063406426421660607135692053102189634316322191640262429625900441177) (((77 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (180536148596224560018140663931785950872394616063406426421660607135692053102189634316322191640262429625900441177 : Int) * ((77 * 2 ^ 360 : Nat) : Int) = (180536148596224560018140663931785950872394616063406426421660607135692053102189634316322191640262429625900441177 : Int) * ((77 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G002082E2AtanDown ^ 2)) * q11EdgeS004G002082E2AtanH1)) = q11EdgeS004G002082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082E2AtanDown ^ 2) 0 5 q11EdgeS004G002082E2AtanH1 q11EdgeS004G002082E2AtanH0 q11EdgeS004G002082E2AtanH1_exact hBridge33
theorem q11EdgeS004G002082E2AtanP0_exact : (q11EdgeS004G002082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G002082E2AtanP0 := by
  have hBridge1 : q11EdgeS004G002082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G002082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0aa602ff1e64dd77 : q11EdgeS004G002082E2AtanP1 = N3.frac (23701281024650861025) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS004G002082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082E2AtanP1_exact : (q11EdgeS004G002082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G002082E2AtanP1 := by
  have hBridge1 : q11EdgeS004G002082E2AtanP1 = N3.frac (23701281024650861025) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_0aa602ff1e64dd77
  have hBridge2 : q11EdgeS004G002082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G002082E2AtanDown = N3.frac (-4868396145) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4868396145 : Int) * (-4868396145 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (23701281024650861025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G002082E2AtanDown * q11EdgeS004G002082E2AtanDown) = N3.frac (23701281024650861025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082E2AtanDown ^ 2) = (q11EdgeS004G002082E2AtanDown * q11EdgeS004G002082E2AtanDown) := pow_two q11EdgeS004G002082E2AtanDown
  have hBridge10 : (q11EdgeS004G002082E2AtanDown ^ 2) = N3.frac (23701281024650861025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (23701281024650861025 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (23701281024650861025 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082E2AtanP0 * (q11EdgeS004G002082E2AtanDown ^ 2)) = N3.frac (23701281024650861025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23701281024650861025 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (23701281024650861025 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082E2AtanP0 * (q11EdgeS004G002082E2AtanDown ^ 2)) = q11EdgeS004G002082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082E2AtanDown ^ 2) 0 q11EdgeS004G002082E2AtanP0 q11EdgeS004G002082E2AtanP1 q11EdgeS004G002082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ce1f30375f7c5423 : q11EdgeS004G002082E2AtanP2 = N3.frac (561750722209474968698610999273864050625) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS004G002082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082E2AtanP2_exact : (q11EdgeS004G002082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G002082E2AtanP2 := by
  have hBridge1 : q11EdgeS004G002082E2AtanP2 = N3.frac (561750722209474968698610999273864050625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_ce1f30375f7c5423
  have hBridge2 : q11EdgeS004G002082E2AtanP1 = N3.frac (23701281024650861025) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_0aa602ff1e64dd77
  have hBridge3 : q11EdgeS004G002082E2AtanDown = N3.frac (-4868396145) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4868396145 : Int) * (-4868396145 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (23701281024650861025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G002082E2AtanDown * q11EdgeS004G002082E2AtanDown) = N3.frac (23701281024650861025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082E2AtanDown ^ 2) = (q11EdgeS004G002082E2AtanDown * q11EdgeS004G002082E2AtanDown) := pow_two q11EdgeS004G002082E2AtanDown
  have hBridge10 : (q11EdgeS004G002082E2AtanDown ^ 2) = N3.frac (23701281024650861025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23701281024650861025 : Int) * (23701281024650861025 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (561750722209474968698610999273864050625 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082E2AtanP1 * (q11EdgeS004G002082E2AtanDown ^ 2)) = N3.frac (561750722209474968698610999273864050625) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (561750722209474968698610999273864050625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (561750722209474968698610999273864050625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082E2AtanP1 * (q11EdgeS004G002082E2AtanDown ^ 2)) = q11EdgeS004G002082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082E2AtanDown ^ 2) 1 q11EdgeS004G002082E2AtanP1 q11EdgeS004G002082E2AtanP2 q11EdgeS004G002082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_51cb51e28984bfb9 : q11EdgeS004G002082E2AtanP3 = N3.frac (13314211732887346079471131995086332673297749251700439390625) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS004G002082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082E2AtanP3_exact : (q11EdgeS004G002082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G002082E2AtanP3 := by
  have hBridge1 : q11EdgeS004G002082E2AtanP3 = N3.frac (13314211732887346079471131995086332673297749251700439390625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_51cb51e28984bfb9
  have hBridge2 : q11EdgeS004G002082E2AtanP2 = N3.frac (561750722209474968698610999273864050625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_ce1f30375f7c5423
  have hBridge3 : q11EdgeS004G002082E2AtanDown = N3.frac (-4868396145) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4868396145 : Int) * (-4868396145 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (23701281024650861025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G002082E2AtanDown * q11EdgeS004G002082E2AtanDown) = N3.frac (23701281024650861025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082E2AtanDown ^ 2) = (q11EdgeS004G002082E2AtanDown * q11EdgeS004G002082E2AtanDown) := pow_two q11EdgeS004G002082E2AtanDown
  have hBridge10 : (q11EdgeS004G002082E2AtanDown ^ 2) = N3.frac (23701281024650861025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (561750722209474968698610999273864050625 : Int) * (23701281024650861025 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (13314211732887346079471131995086332673297749251700439390625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082E2AtanP2 * (q11EdgeS004G002082E2AtanDown ^ 2)) = N3.frac (13314211732887346079471131995086332673297749251700439390625) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13314211732887346079471131995086332673297749251700439390625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (13314211732887346079471131995086332673297749251700439390625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082E2AtanP2 * (q11EdgeS004G002082E2AtanDown ^ 2)) = q11EdgeS004G002082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082E2AtanDown ^ 2) 2 q11EdgeS004G002082E2AtanP2 q11EdgeS004G002082E2AtanP3 q11EdgeS004G002082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_83ef866846371bc0 : q11EdgeS004G002082E2AtanP4 = N3.frac (315563873902866713858624020989753270259615321288471387069637166974732562890625) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS004G002082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082E2AtanP4_exact : (q11EdgeS004G002082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G002082E2AtanP4 := by
  have hBridge1 : q11EdgeS004G002082E2AtanP4 = N3.frac (315563873902866713858624020989753270259615321288471387069637166974732562890625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_83ef866846371bc0
  have hBridge2 : q11EdgeS004G002082E2AtanP3 = N3.frac (13314211732887346079471131995086332673297749251700439390625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_51cb51e28984bfb9
  have hBridge3 : q11EdgeS004G002082E2AtanDown = N3.frac (-4868396145) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4868396145 : Int) * (-4868396145 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (23701281024650861025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G002082E2AtanDown * q11EdgeS004G002082E2AtanDown) = N3.frac (23701281024650861025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082E2AtanDown ^ 2) = (q11EdgeS004G002082E2AtanDown * q11EdgeS004G002082E2AtanDown) := pow_two q11EdgeS004G002082E2AtanDown
  have hBridge10 : (q11EdgeS004G002082E2AtanDown ^ 2) = N3.frac (23701281024650861025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13314211732887346079471131995086332673297749251700439390625 : Int) * (23701281024650861025 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (315563873902866713858624020989753270259615321288471387069637166974732562890625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082E2AtanP3 * (q11EdgeS004G002082E2AtanDown ^ 2)) = N3.frac (315563873902866713858624020989753270259615321288471387069637166974732562890625) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (315563873902866713858624020989753270259615321288471387069637166974732562890625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (315563873902866713858624020989753270259615321288471387069637166974732562890625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082E2AtanP3 * (q11EdgeS004G002082E2AtanDown ^ 2)) = q11EdgeS004G002082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082E2AtanDown ^ 2) 3 q11EdgeS004G002082E2AtanP3 q11EdgeS004G002082E2AtanP4 q11EdgeS004G002082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_50e911c6c602f620 : q11EdgeS004G002082E2AtanP5 = N3.frac (7479268056599331890800033907255422618237176495972385360440069159854664173189727484983869150390625) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS004G002082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082E2AtanP5_exact : (q11EdgeS004G002082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G002082E2AtanP5 := by
  have hBridge1 : q11EdgeS004G002082E2AtanP5 = N3.frac (7479268056599331890800033907255422618237176495972385360440069159854664173189727484983869150390625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_50e911c6c602f620
  have hBridge2 : q11EdgeS004G002082E2AtanP4 = N3.frac (315563873902866713858624020989753270259615321288471387069637166974732562890625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_83ef866846371bc0
  have hBridge3 : q11EdgeS004G002082E2AtanDown = N3.frac (-4868396145) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4868396145 : Int) * (-4868396145 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (23701281024650861025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G002082E2AtanDown * q11EdgeS004G002082E2AtanDown) = N3.frac (23701281024650861025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082E2AtanDown ^ 2) = (q11EdgeS004G002082E2AtanDown * q11EdgeS004G002082E2AtanDown) := pow_two q11EdgeS004G002082E2AtanDown
  have hBridge10 : (q11EdgeS004G002082E2AtanDown ^ 2) = N3.frac (23701281024650861025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (315563873902866713858624020989753270259615321288471387069637166974732562890625 : Int) * (23701281024650861025 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (7479268056599331890800033907255422618237176495972385360440069159854664173189727484983869150390625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082E2AtanP4 * (q11EdgeS004G002082E2AtanDown ^ 2)) = N3.frac (7479268056599331890800033907255422618237176495972385360440069159854664173189727484983869150390625) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7479268056599331890800033907255422618237176495972385360440069159854664173189727484983869150390625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (7479268056599331890800033907255422618237176495972385360440069159854664173189727484983869150390625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082E2AtanP4 * (q11EdgeS004G002082E2AtanDown ^ 2)) = q11EdgeS004G002082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082E2AtanDown ^ 2) 4 q11EdgeS004G002082E2AtanP4 q11EdgeS004G002082E2AtanP5 q11EdgeS004G002082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f74ab943fd721e22 : q11EdgeS004G002082E2AtanP6 = N3.frac (177268234068155066988064882993350822161636206917443141958688106575101992430368233166372466390599595683689121337890625) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS004G002082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082E2AtanP6_exact : (q11EdgeS004G002082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G002082E2AtanP6 := by
  have hBridge1 : q11EdgeS004G002082E2AtanP6 = N3.frac (177268234068155066988064882993350822161636206917443141958688106575101992430368233166372466390599595683689121337890625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_f74ab943fd721e22
  have hBridge2 : q11EdgeS004G002082E2AtanP5 = N3.frac (7479268056599331890800033907255422618237176495972385360440069159854664173189727484983869150390625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_50e911c6c602f620
  have hBridge3 : q11EdgeS004G002082E2AtanDown = N3.frac (-4868396145) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4868396145 : Int) * (-4868396145 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (23701281024650861025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G002082E2AtanDown * q11EdgeS004G002082E2AtanDown) = N3.frac (23701281024650861025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082E2AtanDown ^ 2) = (q11EdgeS004G002082E2AtanDown * q11EdgeS004G002082E2AtanDown) := pow_two q11EdgeS004G002082E2AtanDown
  have hBridge10 : (q11EdgeS004G002082E2AtanDown ^ 2) = N3.frac (23701281024650861025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7479268056599331890800033907255422618237176495972385360440069159854664173189727484983869150390625 : Int) * (23701281024650861025 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (177268234068155066988064882993350822161636206917443141958688106575101992430368233166372466390599595683689121337890625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082E2AtanP5 * (q11EdgeS004G002082E2AtanDown ^ 2)) = N3.frac (177268234068155066988064882993350822161636206917443141958688106575101992430368233166372466390599595683689121337890625) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (177268234068155066988064882993350822161636206917443141958688106575101992430368233166372466390599595683689121337890625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (177268234068155066988064882993350822161636206917443141958688106575101992430368233166372466390599595683689121337890625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082E2AtanP5 * (q11EdgeS004G002082E2AtanDown ^ 2)) = q11EdgeS004G002082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082E2AtanDown ^ 2) 5 q11EdgeS004G002082E2AtanP5 q11EdgeS004G002082E2AtanP6 q11EdgeS004G002082E2AtanP5_exact hBridge19
def q11EdgeS004G002082E2AtanSeries : QI := ⟨((-53957662002192411343005141017077832698431409230898831467182751525633841397166614430010587967833933324878538461818171137250022101775039585706045 : Rat) / (1001 * 2 ^ 468)), ((-53957662001498417848205352370443844964426646829512563468367349435108491353919000081075518962789538974906689971280375771970245085034816830054339 : Rat) / (1001 * 2 ^ 468))⟩
def q11EdgeS004G002082E2AtanShifted : QI := ⟨((142937998630341388085951222314993490521147269895687873011843625827467452907187724054736604123682497822629535713636904948504024347978807237168287883753445617567 : Rat) / (477313995361328125 * 2 ^ 468)), ((28587599726134461994437358304479253163200885216389563987370138543044840157514788228677480876581989208115154110218361514254651284230264881768253525200373606829 : Rat) / (95462799072265625 * 2 ^ 468))⟩
def q11EdgeS004G002082E2AtanPositive : QI := ⟨((142937998630341388085951222314993490521147269895687873011843625827467452907187724054736604123682497822629535713636904948504024347978807237168287883753445617567 : Rat) / (477313995361328125 * 2 ^ 468)), ((28587599726134461994437358304479253163200885216389563987370138543044840157514788228677480876581989208115154110218361514254651284230264881768253525200373606829 : Rat) / (95462799072265625 * 2 ^ 468))⟩
def q11EdgeS004G002082E2AtanValue : QI := ⟨((6750336307 : Rat) / 17179869184), ((216010761825 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_0cdc2a3c8ee5bdf7 : q11EdgeS004G002082E2AtanSeries.lo = N3.frac (-53957662002192411343005141017077832698431409230898831467182751525633841397166614430010587967833933324878538461818171137250022101775039585706045) (((1001 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G002082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f558d596574329df : q11EdgeS004G002082E2AtanSeries.hi = N3.frac (-53957662001498417848205352370443844964426646829512563468367349435108491353919000081075518962789538974906689971280375771970245085034816830054339) (((1001 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G002082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082E2AtanSeries_exact : atser q11EdgeS004G002082E2AtanRatio = q11EdgeS004G002082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G002082E2AtanRatio q11EdgeS004G002082E2AtanDown q11EdgeS004G002082E2AtanUp q11EdgeS004G002082E2AtanH0 q11EdgeS004G002082E2AtanP6 q11EdgeS004G002082E2AtanSeries
    q11EdgeS004G002082E2AtanDown_exact q11EdgeS004G002082E2AtanUp_exact q11EdgeS004G002082E2AtanH0_exact q11EdgeS004G002082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082E2AtanDown = N3.frac (-4868396145) (68719476736) := rfl
  have hBridge5 : q11EdgeS004G002082E2AtanUp = N3.frac (-77894338319) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G002082E2AtanH0 = N3.frac (180536148596224560018140663931785950872394616063406426421660607135692053102189634316322191640262429625900441177) (((77 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_54dff5d4a7498d16
  have hBridge7 : q11EdgeS004G002082E2AtanP6 = N3.frac (177268234068155066988064882993350822161636206917443141958688106575101992430368233166372466390599595683689121337890625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_f74ab943fd721e22
  have hInt8 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-4868396145 : Int) * 1 < (0 : Int) * 68719476736 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4868396144 rfl
  have hBridge11 : q11EdgeS004G002082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-4868396145 : Int) * (180536148596224560018140663931785950872394616063406426421660607135692053102189634316322191640262429625900441177 : Int) * (((77 * 2 ^ 396 : Nat) : Int) : Int) = (-878921489859006809546637138353247266192325335761842921959438644277762683229835306764542668359404839179067499979906062665 : Int) * 68719476736 * ((77 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G002082E2AtanDown * q11EdgeS004G002082E2AtanH0) = N3.frac (-878921489859006809546637138353247266192325335761842921959438644277762683229835306764542668359404839179067499979906062665) (((77 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G002082E2AtanDown) = N3.frac (4868396145) (68719476736) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-4868396145) (68719476736))
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (4868396145 : Int) * (177268234068155066988064882993350822161636206917443141958688106575101992430368233166372466390599595683689121337890625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (863011987368363795386911837374705203244290276649302525568364927307575692929823887277628859010137135865030757699823961181640625 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G002082E2AtanDown) * q11EdgeS004G002082E2AtanP6) = N3.frac (863011987368363795386911837374705203244290276649302525568364927307575692929823887277628859010137135865030757699823961181640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (863011987368363795386911837374705203244290276649302525568364927307575692929823887277628859010137135865030757699823961181640625 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (863011987368363795386911837374705203244290276649302525568364927307575692929823887277628859010137135865030757699823961181640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G002082E2AtanDown) * q11EdgeS004G002082E2AtanP6) / (13 : Rat)) = N3.frac (863011987368363795386911837374705203244290276649302525568364927307575692929823887277628859010137135865030757699823961181640625) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-878921489859006809546637138353247266192325335761842921959438644277762683229835306764542668359404839179067499979906062665 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (863011987368363795386911837374705203244290276649302525568364927307575692929823887277628859010137135865030757699823961181640625 : Int) * ((77 * 2 ^ 396 : Nat) : Int)) * (((1001 * 2 ^ 468 : Nat) : Int) : Int) = (-53957662002192411343005141017077832698431409230898831467182751525633841397166614430010587967833933324878538461818171137250022101775039585706045 : Int) * ((77 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G002082E2AtanDown * q11EdgeS004G002082E2AtanH0) - (((-q11EdgeS004G002082E2AtanDown) * q11EdgeS004G002082E2AtanP6) / (13 : Rat))) = N3.frac (-53957662002192411343005141017077832698431409230898831467182751525633841397166614430010587967833933324878538461818171137250022101775039585706045) (((1001 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-878921489859006809546637138353247266192325335761842921959438644277762683229835306764542668359404839179067499979906062665 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (863011987368363795386911837374705203244290276649302525568364927307575692929823887277628859010137135865030757699823961181640625 : Int) * ((77 * 2 ^ 396 : Nat) : Int)) * (((1001 * 2 ^ 468 : Nat) : Int) : Int) = (-53957662002192278439159086289053343114008453526297531846480147533044903868967809063353876774955292570034250900699247922513336328885017613049795 : Int) * ((77 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G002082E2AtanDown * q11EdgeS004G002082E2AtanH0) + (((-q11EdgeS004G002082E2AtanDown) * q11EdgeS004G002082E2AtanP6) / (13 : Rat))) = N3.frac (-53957662002192278439159086289053343114008453526297531846480147533044903868967809063353876774955292570034250900699247922513336328885017613049795) (((1001 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-77894338319 : Int) * 68719476736 - (-4868396145 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge44 : (q11EdgeS004G002082E2AtanUp - q11EdgeS004G002082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-53957662002192278439159086289053343114008453526297531846480147533044903868967809063353876774955292570034250900699247922513336328885017613049795 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 468 : Nat) : Int)) * (((1001 * 2 ^ 468 : Nat) : Int) : Int) = (-53957662001498417848205352370443844964426646829512563468367349435108491353919000081075518962789538974906689971280375771970245085034816830054339 : Int) * ((1001 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G002082E2AtanDown * q11EdgeS004G002082E2AtanH0) + (((-q11EdgeS004G002082E2AtanDown) * q11EdgeS004G002082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G002082E2AtanUp - q11EdgeS004G002082E2AtanDown)) = N3.frac (-53957662001498417848205352370443844964426646829512563468367349435108491353919000081075518962789538974906689971280375771970245085034816830054339) (((1001 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G002082E2AtanSeries.lo = N3.frac (-53957662002192411343005141017077832698431409230898831467182751525633841397166614430010587967833933324878538461818171137250022101775039585706045) (((1001 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0cdc2a3c8ee5bdf7
  have hBridge53 : q11EdgeS004G002082E2AtanSeries.hi = N3.frac (-53957662001498417848205352370443844964426646829512563468367349435108491353919000081075518962789538974906689971280375771970245085034816830054339) (((1001 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f558d596574329df
  have hInt54 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-53957662002192411343005141017077832698431409230898831467182751525633841397166614430010587967833933324878538461818171137250022101775039585706045 : Int) * ((1001 * 2 ^ 468 : Nat) : Int) = (-53957662002192411343005141017077832698431409230898831467182751525633841397166614430010587967833933324878538461818171137250022101775039585706045 : Int) * ((1001 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G002082E2AtanDown * q11EdgeS004G002082E2AtanH0) - (((-q11EdgeS004G002082E2AtanDown) * q11EdgeS004G002082E2AtanP6) / (13 : Rat))) = q11EdgeS004G002082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-53957662001498417848205352370443844964426646829512563468367349435108491353919000081075518962789538974906689971280375771970245085034816830054339 : Int) * ((1001 * 2 ^ 468 : Nat) : Int) = (-53957662001498417848205352370443844964426646829512563468367349435108491353919000081075518962789538974906689971280375771970245085034816830054339 : Int) * ((1001 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G002082E2AtanDown * q11EdgeS004G002082E2AtanH0) + (((-q11EdgeS004G002082E2AtanDown) * q11EdgeS004G002082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G002082E2AtanUp - q11EdgeS004G002082E2AtanDown)) = q11EdgeS004G002082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_9a4df1ba8e29871f : q11EdgeS004G002082E2AtanShifted.lo = N3.frac (142937998630341388085951222314993490521147269895687873011843625827467452907187724054736604123682497822629535713636904948504024347978807237168287883753445617567) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G002082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_493b33bdba178504 : q11EdgeS004G002082E2AtanShifted.hi = N3.frac (28587599726134461994437358304479253163200885216389563987370138543044840157514788228677480876581989208115154110218361514254651284230264881768253525200373606829) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G002082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082E2AtanShifted_exact : atanS q11EdgeS004G002082E2AtanReduced = q11EdgeS004G002082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G002082E2AtanReduced q11EdgeS004G002082E2AtanRatio q11EdgeS004G002082E2AtanIndex q11EdgeS004G002082E2AtanSeries q11EdgeS004G002082E2AtanShifted
    q11EdgeS004G002082E2AtanIndex_exact q11EdgeS004G002082E2AtanRatio_exact q11EdgeS004G002082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G002082E2AtanSeries.lo = N3.frac (-53957662002192411343005141017077832698431409230898831467182751525633841397166614430010587967833933324878538461818171137250022101775039585706045) (((1001 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0cdc2a3c8ee5bdf7
  have hBridge9 : q11EdgeS004G002082E2AtanSeries.hi = N3.frac (-53957662001498417848205352370443844964426646829512563468367349435108491353919000081075518962789538974906689971280375771970245085034816830054339) (((1001 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f558d596574329df
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((1001 * 2 ^ 468 : Nat) : Int) + (-53957662002192411343005141017077832698431409230898831467182751525633841397166614430010587967833933324878538461818171137250022101775039585706045 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) = (142937998630341388085951222314993490521147269895687873011843625827467452907187724054736604123682497822629535713636904948504024347978807237168287883753445617567 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G002082E2AtanSeries.lo) = N3.frac (142937998630341388085951222314993490521147269895687873011843625827467452907187724054736604123682497822629535713636904948504024347978807237168287883753445617567) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((1001 * 2 ^ 468 : Nat) : Int) + (-53957662001498417848205352370443844964426646829512563468367349435108491353919000081075518962789538974906689971280375771970245085034816830054339 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) = (28587599726134461994437358304479253163200885216389563987370138543044840157514788228677480876581989208115154110218361514254651284230264881768253525200373606829 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G002082E2AtanSeries.hi) = N3.frac (28587599726134461994437358304479253163200885216389563987370138543044840157514788228677480876581989208115154110218361514254651284230264881768253525200373606829) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G002082E2AtanShifted.lo = N3.frac (142937998630341388085951222314993490521147269895687873011843625827467452907187724054736604123682497822629535713636904948504024347978807237168287883753445617567) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9a4df1ba8e29871f
  have hBridge21 : q11EdgeS004G002082E2AtanShifted.hi = N3.frac (28587599726134461994437358304479253163200885216389563987370138543044840157514788228677480876581989208115154110218361514254651284230264881768253525200373606829) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_493b33bdba178504
  have hInt22 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (142937998630341388085951222314993490521147269895687873011843625827467452907187724054736604123682497822629535713636904948504024347978807237168287883753445617567 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) = (142937998630341388085951222314993490521147269895687873011843625827467452907187724054736604123682497822629535713636904948504024347978807237168287883753445617567 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G002082E2AtanSeries.lo) = q11EdgeS004G002082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (28587599726134461994437358304479253163200885216389563987370138543044840157514788228677480876581989208115154110218361514254651284230264881768253525200373606829 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) = (28587599726134461994437358304479253163200885216389563987370138543044840157514788228677480876581989208115154110218361514254651284230264881768253525200373606829 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G002082E2AtanSeries.hi) = q11EdgeS004G002082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G002082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_bbd4230a4b9314da : q11EdgeS004G002082E2AtanPositive.lo = N3.frac (142937998630341388085951222314993490521147269895687873011843625827467452907187724054736604123682497822629535713636904948504024347978807237168287883753445617567) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G002082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a17888d577f86dca : q11EdgeS004G002082E2AtanPositive.hi = N3.frac (28587599726134461994437358304479253163200885216389563987370138543044840157514788228677480876581989208115154110218361514254651284230264881768253525200373606829) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G002082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082E2AtanPositive_exact : atanP q11EdgeS004G002082E2AtanMagnitude = q11EdgeS004G002082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G002082E2AtanMagnitude q11EdgeS004G002082E2AtanReduced q11EdgeS004G002082E2AtanShifted q11EdgeS004G002082E2AtanPositive
    q11EdgeS004G002082E2AtanReduced_exact q11EdgeS004G002082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082E2AtanMagnitude = N3.frac (50656531178416356761) (122218864070000000000) := rfl
  have hInt5 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (50656531178416356761 : Int) * 1 ≤ (1 : Int) * 122218864070000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71562332891583643239 rfl
  have hBridge8 : q11EdgeS004G002082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G002082E2AtanShifted.lo = N3.frac (142937998630341388085951222314993490521147269895687873011843625827467452907187724054736604123682497822629535713636904948504024347978807237168287883753445617567) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9a4df1ba8e29871f
  have hBridge10 : q11EdgeS004G002082E2AtanShifted.hi = N3.frac (28587599726134461994437358304479253163200885216389563987370138543044840157514788228677480876581989208115154110218361514254651284230264881768253525200373606829) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_493b33bdba178504
  have hBridge11 : q11EdgeS004G002082E2AtanPositive.lo = N3.frac (142937998630341388085951222314993490521147269895687873011843625827467452907187724054736604123682497822629535713636904948504024347978807237168287883753445617567) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bbd4230a4b9314da
  have hBridge12 : q11EdgeS004G002082E2AtanPositive.hi = N3.frac (28587599726134461994437358304479253163200885216389563987370138543044840157514788228677480876581989208115154110218361514254651284230264881768253525200373606829) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a17888d577f86dca
  have hInt13 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (142937998630341388085951222314993490521147269895687873011843625827467452907187724054736604123682497822629535713636904948504024347978807237168287883753445617567 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) = (142937998630341388085951222314993490521147269895687873011843625827467452907187724054736604123682497822629535713636904948504024347978807237168287883753445617567 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G002082E2AtanShifted.lo = q11EdgeS004G002082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt19 : (28587599726134461994437358304479253163200885216389563987370138543044840157514788228677480876581989208115154110218361514254651284230264881768253525200373606829 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) = (28587599726134461994437358304479253163200885216389563987370138543044840157514788228677480876581989208115154110218361514254651284230264881768253525200373606829 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G002082E2AtanShifted.hi = q11EdgeS004G002082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G002082E2AtanValue_exact : atanI q11EdgeS004G002082E2AtanArgument = q11EdgeS004G002082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G002082E2AtanArgument q11EdgeS004G002082E2AtanMagnitude q11EdgeS004G002082E2AtanPositive q11EdgeS004G002082E2AtanValue
    q11EdgeS004G002082E2AtanMagnitude_exact q11EdgeS004G002082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082E2AtanArgument = N3.frac (50656531178416356761) (122218864070000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt7 : (0 : Int) * 122218864070000000000 ≤ (50656531178416356761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50656531178416356761 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G002082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G002082E2AtanPositive.lo = N3.frac (142937998630341388085951222314993490521147269895687873011843625827467452907187724054736604123682497822629535713636904948504024347978807237168287883753445617567) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bbd4230a4b9314da
  have hBridge10 : q11EdgeS004G002082E2AtanPositive.hi = N3.frac (28587599726134461994437358304479253163200885216389563987370138543044840157514788228677480876581989208115154110218361514254651284230264881768253525200373606829) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a17888d577f86dca
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (432021523648 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) ≤ (142937998630341388085951222314993490521147269895687873011843625827467452907187724054736604123682497822629535713636904948504024347978807237168287883753445617567 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 253697570780356633356919356917315073732092983219912295518221467705764693759135537192719366607099604544705076141154384736651037637849263368729255619785750740992 rfl
  have hInt13 : (142937998630341388085951222314993490521147269895687873011843625827467452907187724054736604123682497822629535713636904948504024347978807237168287883753445617567 : Int) * 1099511627776 < ((432021523648 : Int)+1) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 110085210729594615363017208930631195711904517804090393652664376984145269941620123432039254275139060018456565922781837319083030477272371959270744380214249259007 rfl
  have hBridge14 : (rdn q11EdgeS004G002082E2AtanPositive.lo) = N3.frac (432021523648) 1099511627776 := root129_rdn_cert (432021523648 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((432021523650 : Int)-1) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) < (28587599726134461994437358304479253163200885216389563987370138543044840157514788228677480876581989208115154110218361514254651284230264881768253525200373606829 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 50753450214396074571662080955543792809007594236359104081613554021468404951145793047235020011535204352388437965957640052867693083239444319313021007902019682303 rfl
  have hInt17 : (28587599726134461994437358304479253163200885216389563987370138543044840157514788228677480876581989208115154110218361514254651284230264881768253525200373606829 : Int) * 1099511627776 ≤ (432021523650 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 22003106087594175172325232214045461079791905968441433752563614916513587789005339077716704164912528560243890446829604358279120539784882746286978992097980317696 rfl
  have hBridge18 : (rup q11EdgeS004G002082E2AtanPositive.hi) = N3.frac (432021523650) 1099511627776 := root129_rup_cert (432021523650 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G002082E2AtanValue.lo = N3.frac (6750336307) (17179869184) := rfl
  have hBridge20 : q11EdgeS004G002082E2AtanValue.hi = N3.frac (216010761825) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (432021523648 : Int) * 17179869184 = (6750336307 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G002082E2AtanPositive.lo) = q11EdgeS004G002082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (432021523650 : Int) * 549755813888 = (216010761825 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G002082E2AtanPositive.hi) = q11EdgeS004G002082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G002082E2 : EV := ⟨⟨((-69416743623 : Rat) / 549755813888), ((-138833487241 : Rat) / 1099511627776)⟩, ⟨((-1059990443853 : Rat) / 2199023255552), ((-1059990443829 : Rat) / 2199023255552)⟩, ⟨((6750336307 : Rat) / 17179869184), ((216010761825 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G002082E2AtU_exact : edge q11EdgeS004G002082E2U q11EdgeS004G002082Y = q11EdgeS004G002082E2 := by
  refine q11Edge082_exact q11EdgeS004G002082E2U q11EdgeS004G002082Y q11EdgeS004G002082E2LogArgument q11EdgeS004G002082E2AtanArgument q11EdgeS004G002082E2LogValue q11EdgeS004G002082E2AtanValue q11EdgeS004G002082E2
    q11EdgeS004G002082E2LogArgument_exact q11EdgeS004G002082E2AtanArgument_exact q11EdgeS004G002082E2LogValue_exact q11EdgeS004G002082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082E2U = N3.frac (50656531178416356761) (214242149019432445000) := rfl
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
  have hInt18 : (0 : Int) * 214242149019432445000 ≤ (50656531178416356761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50656531178416356761 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G002082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42848429803886489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42848429803886488 rfl
  have hInt22 : (0 : Int) * 42848429803886489 ≤ (24443772814000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24443772814000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G002082E2LogValue.lo = N3.frac (-1059990443853) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G002082E2LogValue.hi = N3.frac (-1059990443829) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1059990443853 : Int) * (2199023255552 : Int) = (-1059990443853 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082E2LogValue.lo) = N3.frac (-1059990443853) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1059990443829 : Int) * (2199023255552 : Int) = (-1059990443829 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082E2LogValue.hi) = N3.frac (-1059990443829) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G002082E2AtanValue.lo = N3.frac (6750336307) (17179869184) := rfl
  have hBridge37 : q11EdgeS004G002082E2AtanValue.hi = N3.frac (216010761825) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1059990443853 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3259013699405 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082E2LogValue.lo) - (1 : Rat)) = N3.frac (-3259013699405) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (94224693602633811943047036928000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (50656531178416356761 : Int) * (-3259013699405 : Int) * (94224693602633811943047036928000 : Int) = (-33018065814959082987405778685441 : Int) * 214242149019432445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082E2LogValue.lo) - (1 : Rat))) = N3.frac (-33018065814959082987405778685441) (94224693602633811943047036928000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (5751018896645130123476992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (24443772814000000 : Int) * (6750336307 : Int) * (5751018896645130123476992 : Int) = (1289091305518779358578125 : Int) * 42848429803886489 * 17179869184 := rfl
  have hBridge52 : (q11EdgeS004G002082Y * q11EdgeS004G002082E2AtanValue.lo) = N3.frac (1289091305518779358578125) (5751018896645130123476992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (94224693602633811943047036928000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (5751018896645130123476992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (94224693602633811943047036928000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-33018065814959082987405778685441 : Int) * 5751018896645130123476992 + (1289091305518779358578125 : Int) * 94224693602633811943047036928000) * (94224693602633811943047036928000 : Int) = (-11897593865339401976461778685441 : Int) * 94224693602633811943047036928000 * 5751018896645130123476992 := rfl
  have hBridge57 : ((q11EdgeS004G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082E2AtanValue.lo)) = N3.frac (-11897593865339401976461778685441) (94224693602633811943047036928000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1059990443829 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3259013699381 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082E2LogValue.hi) - (1 : Rat)) = N3.frac (-3259013699381) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (471123468013169059715235184640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (50656531178416356761 : Int) * (-3259013699381 : Int) * (471123468013169059715235184640000 : Int) = (-165090329073579658188746900864941 : Int) * 214242149019432445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082E2LogValue.hi) - (1 : Rat))) = N3.frac (-165090329073579658188746900864941) (471123468013169059715235184640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (184032604692644163951263744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (24443772814000000 : Int) * (216010761825 : Int) * (184032604692644163951263744 : Int) = (41250921776791906449609375 : Int) * 42848429803886489 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G002082Y * q11EdgeS004G002082E2AtanValue.hi) = N3.frac (41250921776791906449609375) (184032604692644163951263744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (471123468013169059715235184640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (184032604692644163951263744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (471123468013169059715235184640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-165090329073579658188746900864941 : Int) * 184032604692644163951263744 + (41250921776791906449609375 : Int) * 471123468013169059715235184640000) * (471123468013169059715235184640000 : Int) = (-59487969324992377677746900864941 : Int) * 471123468013169059715235184640000 * 184032604692644163951263744 := rfl
  have hBridge77 : ((q11EdgeS004G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082E2AtanValue.hi)) = N3.frac (-59487969324992377677746900864941) (471123468013169059715235184640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (94224693602633811943047036928000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-138833487246 : Int) * 94224693602633811943047036928000 ≤ (-11897593865339401976461778685441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42441508553501360244083637878784 rfl
  have hInt80 : (-11897593865339401976461778685441 : Int) * 1099511627776 < ((-138833487246 : Int)+1) * 94224693602633811943047036928000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51783185049132451698963399049215 rfl
  have hBridge81 : (rdn ((q11EdgeS004G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082E2AtanValue.lo))) = N3.frac (-138833487246) 1099511627776 := root129_rdn_cert (-138833487246 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (471123468013169059715235184640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-138833487241 : Int)-1) * 471123468013169059715235184640000 < (-59487969324992377677746900864941 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201976600712178417596373122678783 rfl
  have hInt84 : (-59487969324992377677746900864941 : Int) * 1099511627776 ≤ (-138833487241 : Int) * 471123468013169059715235184640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 269146867300990642118862061961216 rfl
  have hBridge85 : (rup ((q11EdgeS004G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082E2AtanValue.hi))) = N3.frac (-138833487241) 1099511627776 := root129_rup_cert (-138833487241 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G002082E2.g.lo = N3.frac (-69416743623) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-138833487246 : Int) * 549755813888 = (-69416743623 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082E2AtanValue.lo))) = q11EdgeS004G002082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G002082E2.g.hi = N3.frac (-138833487241) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-138833487241 : Int) * 1099511627776 = (-138833487241 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G002082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082E2AtanValue.hi))) = q11EdgeS004G002082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G002082E2.l.lo = N3.frac (-1059990443853) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1059990443853 : Int) * 2199023255552 = (-1059990443853 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082E2LogValue.lo) = q11EdgeS004G002082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G002082E2.l.hi = N3.frac (-1059990443829) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1059990443829 : Int) * 2199023255552 = (-1059990443829 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082E2LogValue.hi) = q11EdgeS004G002082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G002082E2.a.lo = N3.frac (6750336307) (17179869184) := rfl
  have hInt107 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (6750336307 : Int) * 17179869184 = (6750336307 : Int) * 17179869184 := rfl
  have hBridge110 : q11EdgeS004G002082E2AtanValue.lo = q11EdgeS004G002082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G002082E2.a.hi = N3.frac (216010761825) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (216010761825 : Int) * 549755813888 = (216010761825 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G002082E2AtanValue.hi = q11EdgeS004G002082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G002082E2_exact : edge (q11EdgeS004G002082X - 2) q11EdgeS004G002082Y = q11EdgeS004G002082E2 := by
  rw [q11EdgeS004G002082E2U_exact]
  exact q11EdgeS004G002082E2AtU_exact

end Li2Lean.P0.Q11Data
end
