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
def q11EdgeS004G002082E0U : Rat := ((479140829217281246761 : Rat) / 214242149019432445000)
def q11EdgeS004G002082E0LogArgument : Rat := ((244513384957585011410549349932014572991121 : Rat) / 45899698416464698554626229918678025000000)
def q11EdgeS004G002082E0AtanArgument : Rat := ((479140829217281246761 : Rat) / 122218864070000000000)
theorem q11EdgeS004G002082E0U_exact : q11EdgeS004G002082X = q11EdgeS004G002082E0U := by
  have hBridge1 : q11EdgeS004G002082X = N3.frac (479140829217281246761) (214242149019432445000) := rfl
  have hBridge2 : q11EdgeS004G002082E0U = N3.frac (479140829217281246761) (214242149019432445000) := rfl
  have hInt3 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479140829217281246761 : Int) * 214242149019432445000 = (479140829217281246761 : Int) * 214242149019432445000 := rfl
  have hBridge6 : q11EdgeS004G002082X = q11EdgeS004G002082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS004G002082E0LogArgument_exact : q11EdgeS004G002082E0U ^ 2 + q11EdgeS004G002082Y ^ 2 = q11EdgeS004G002082E0LogArgument := by
  have hBridge1 : q11EdgeS004G002082E0U = N3.frac (479140829217281246761) (214242149019432445000) := rfl
  have hInt2 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479140829217281246761 : Int) * (479140829217281246761 : Int) * (45899698416464698554626229918678025000000 : Int) = (229575934223023874445649349932014572991121 : Int) * 214242149019432445000 * 214242149019432445000 := rfl
  have hBridge6 : (q11EdgeS004G002082E0U * q11EdgeS004G002082E0U) = N3.frac (229575934223023874445649349932014572991121) (45899698416464698554626229918678025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082E0U ^ 2) = (q11EdgeS004G002082E0U * q11EdgeS004G002082E0U) := pow_two q11EdgeS004G002082E0U
  have hBridge8 : (q11EdgeS004G002082E0U ^ 2) = N3.frac (229575934223023874445649349932014572991121) (45899698416464698554626229918678025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((229575934223023874445649349932014572991121 : Int) * 1835987936658587942185049196747121 + (597498029382445478596000000000000 : Int) * 45899698416464698554626229918678025000000) * (45899698416464698554626229918678025000000 : Int) = (244513384957585011410549349932014572991121 : Int) * 45899698416464698554626229918678025000000 * 1835987936658587942185049196747121 := rfl
  have hBridge21 : ((q11EdgeS004G002082E0U ^ 2) + (q11EdgeS004G002082Y ^ 2)) = N3.frac (244513384957585011410549349932014572991121) (45899698416464698554626229918678025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G002082E0LogArgument = N3.frac (244513384957585011410549349932014572991121) (45899698416464698554626229918678025000000) := rfl
  have hInt23 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (244513384957585011410549349932014572991121 : Int) * 45899698416464698554626229918678025000000 = (244513384957585011410549349932014572991121 : Int) * 45899698416464698554626229918678025000000 := rfl
  have hBridge26 : ((q11EdgeS004G002082E0U ^ 2) + (q11EdgeS004G002082Y ^ 2)) = q11EdgeS004G002082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G002082E0AtanArgument_exact : q11EdgeS004G002082E0U / q11EdgeS004G002082Y = q11EdgeS004G002082E0AtanArgument := by
  have hBridge1 : q11EdgeS004G002082E0U = N3.frac (479140829217281246761) (214242149019432445000) := rfl
  have hBridge2 : q11EdgeS004G002082Y = N3.frac (24443772814000000) (42848429803886489) := rfl
  have hInt3 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (24443772814000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (479140829217281246761 : Int) * 42848429803886489 * (122218864070000000000 : Int) = (479140829217281246761 : Int) * 214242149019432445000 * (24443772814000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G002082E0U / q11EdgeS004G002082Y) = N3.frac (479140829217281246761) (122218864070000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G002082E0AtanArgument = N3.frac (479140829217281246761) (122218864070000000000) := rfl
  have hInt10 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (479140829217281246761 : Int) * 122218864070000000000 = (479140829217281246761 : Int) * 122218864070000000000 := rfl
  have hBridge13 : (q11EdgeS004G002082E0U / q11EdgeS004G002082Y) = q11EdgeS004G002082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G002082E0LogK : Int := 2
def q11EdgeS004G002082E0LogDown : Rat := ((732154347367 : Rat) / 549755813888)
def q11EdgeS004G002082E0LogUp : Rat := ((1464308694735 : Rat) / 1099511627776)
def q11EdgeS004G002082E0LogY : Rat := ((182398533479 : Rat) / 1281910161255)
theorem q11EdgeS004G002082E0LogK_exact : logRed q11EdgeS004G002082E0LogArgument = q11EdgeS004G002082E0LogK := by
  have hBridge1 : q11EdgeS004G002082E0LogArgument = N3.frac (244513384957585011410549349932014572991121) (45899698416464698554626229918678025000000) := rfl
  have hInt2 : (45899698416464698554626229918678025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7012664105916623801330731330889001904719 : Int) * 244513384957585011410549349932014572991121 + (37357331251944630371084417297510922985123 : Int) * 45899698416464698554626229918678025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G002082E0LogArgument.num = (244513384957585011410549349932014572991121 : Int) ∧ q11EdgeS004G002082E0LogArgument.den = (45899698416464698554626229918678025000000 : Nat) := N3.canonical hInt2 (-7012664105916623801330731330889001904719) (37357331251944630371084417297510922985123) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 244513384957585011410549349932014572991121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (244513384957585011410549349932014572991121 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 244513384957585011410549349932014572991121 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 45899698416464698554626229918678025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (45899698416464698554626229918678025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 45899698416464698554626229918678025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (183598793665858794218504919674712100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (244513384957585011410549349932014572991121 : Int) * 1 * (183598793665858794218504919674712100000000 : Int) = (244513384957585011410549349932014572991121 : Int) * 45899698416464698554626229918678025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G002082E0LogArgument / pow2z (2 : Int)) = N3.frac (244513384957585011410549349932014572991121) (183598793665858794218504919674712100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (183598793665858794218504919674712100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183598793665858794218504919674712099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (244513384957585011410549349932014572991121 : Int) * 3 ≤ (4 : Int) * 183598793665858794218504919674712100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 855019790680142642371628902804681026637 rfl
  have hBridge42 : (q11EdgeS004G002082E0LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (183598793665858794218504919674712100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183598793665858794218504919674712099999999 rfl
  have hInt45 : (2 : Int) * 183598793665858794218504919674712100000000 ≤ (244513384957585011410549349932014572991121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 366342567541037445794638210446619518973363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G002082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 135 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G002082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G002082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 244513384957585011410549349932014572991121 : Int) - (Nat.log2 45899698416464698554626229918678025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G002082E0LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G002082E0LogDown_exact : rdn (q11EdgeS004G002082E0LogArgument / pow2z q11EdgeS004G002082E0LogK) = q11EdgeS004G002082E0LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G002082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G002082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G002082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082E0LogArgument = N3.frac (244513384957585011410549349932014572991121) (45899698416464698554626229918678025000000) := rfl
  have hInt10 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (183598793665858794218504919674712100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (244513384957585011410549349932014572991121 : Int) * 1 * (183598793665858794218504919674712100000000 : Int) = (244513384957585011410549349932014572991121 : Int) * 45899698416464698554626229918678025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082E0LogArgument / pow2z q11EdgeS004G002082E0LogK) = N3.frac (244513384957585011410549349932014572991121) (183598793665858794218504919674712100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (183598793665858794218504919674712100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1464308694734 : Int) * 183598793665858794218504919674712100000000 ≤ (244513384957585011410549349932014572991121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143330712658605044292787066184934504976896 rfl
  have hInt18 : (244513384957585011410549349932014572991121 : Int) * 1099511627776 < ((1464308694734 : Int)+1) * 183598793665858794218504919674712100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40268081007253749925717853489777595023103 rfl
  have hBridge19 : (rdn (q11EdgeS004G002082E0LogArgument / pow2z q11EdgeS004G002082E0LogK)) = N3.frac (1464308694734) 1099511627776 := root129_rdn_cert (1464308694734 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G002082E0LogDown = N3.frac (732154347367) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1464308694734 : Int) * 549755813888 = (732154347367 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G002082E0LogArgument / pow2z q11EdgeS004G002082E0LogK)) = q11EdgeS004G002082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G002082E0LogUp_exact : rup (q11EdgeS004G002082E0LogArgument / pow2z q11EdgeS004G002082E0LogK) = q11EdgeS004G002082E0LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G002082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G002082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G002082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082E0LogArgument = N3.frac (244513384957585011410549349932014572991121) (45899698416464698554626229918678025000000) := rfl
  have hInt10 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (183598793665858794218504919674712100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (244513384957585011410549349932014572991121 : Int) * 1 * (183598793665858794218504919674712100000000 : Int) = (244513384957585011410549349932014572991121 : Int) * 45899698416464698554626229918678025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082E0LogArgument / pow2z q11EdgeS004G002082E0LogK) = N3.frac (244513384957585011410549349932014572991121) (183598793665858794218504919674712100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (183598793665858794218504919674712100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1464308694735 : Int)-1) * 183598793665858794218504919674712100000000 < (244513384957585011410549349932014572991121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143330712658605044292787066184934504976895 rfl
  have hInt18 : (244513384957585011410549349932014572991121 : Int) * 1099511627776 ≤ (1464308694735 : Int) * 183598793665858794218504919674712100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40268081007253749925717853489777595023104 rfl
  have hBridge19 : (rup (q11EdgeS004G002082E0LogArgument / pow2z q11EdgeS004G002082E0LogK)) = N3.frac (1464308694735) 1099511627776 := root129_rup_cert (1464308694735 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G002082E0LogUp = N3.frac (1464308694735) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1464308694735 : Int) * 1099511627776 = (1464308694735 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G002082E0LogArgument / pow2z q11EdgeS004G002082E0LogK)) = q11EdgeS004G002082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G002082E0LogY_exact : logCoordinate q11EdgeS004G002082E0LogDown = q11EdgeS004G002082E0LogY := by
  have hBridge1 : q11EdgeS004G002082E0LogDown = N3.frac (732154347367) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((732154347367 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (182398533479 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G002082E0LogDown - (1 : Rat)) = N3.frac (182398533479) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((732154347367 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1281910161255 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G002082E0LogDown + (1 : Rat)) = N3.frac (1281910161255) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1281910161255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1281910161255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (182398533479 : Int) * 549755813888 * (1281910161255 : Int) = (182398533479 : Int) * 549755813888 * (1281910161255 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G002082E0LogDown - (1 : Rat)) / (q11EdgeS004G002082E0LogDown + (1 : Rat))) = N3.frac (182398533479) (1281910161255) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G002082E0LogDown = ((q11EdgeS004G002082E0LogDown - (1 : Rat)) / (q11EdgeS004G002082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G002082E0LogDown = N3.frac (182398533479) (1281910161255) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G002082E0LogY = N3.frac (182398533479) (1281910161255) := rfl
  have hInt23 : (1281910161255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1281910161255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (182398533479 : Int) * 1281910161255 = (182398533479 : Int) * 1281910161255 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G002082E0LogDown = q11EdgeS004G002082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G002082E0LogH0 : Rat := ((309672212125465874117036844450986904079440326889246369470661600956400732211647580133196036137469380921914041652237794400244 : Rat) / 307570990302263930866425591228353578623133489095075081142422213381548343527127285246135245284072498112898694397444912109375)
def q11EdgeS004G002082E0LogH1 : Rat := ((63158123528163426653188836154412909672751599012936704836778988642571523294556471245605501543083909 : Rat) / 187167392842079520972896069171346393307462426967172112371687453383595636700476474123863166155859375)
def q11EdgeS004G002082E0LogH2 : Rat := ((23114231859929782212283479348209871714369302390466532315334220820342200224 : Rat) / 113897714829588282374146892483271290343518167793799681616507346626755609375)
def q11EdgeS004G002082E0LogH3 : Rat := ((10060014739096245272621013685766922255752979548189 : Rat) / 69310627489200440111831108547914081542868449599375)
def q11EdgeS004G002082E0LogH4 : Rat := ((680579751924245558870972 : Rat) / 6025410092272340378308425)
def q11EdgeS004G002082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G002082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G002082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G002082E0LogP1 : Rat := ((33269225015289883843441 : Rat) / 1643293661528820103175025)
def q11EdgeS004G002082E0LogP2 : Rat := ((1106841333117990171856387354395918126198720481 : Rat) / 2700414058020796367993419813555094086085783750625)
def q11EdgeS004G002082E0LogP3 : Rat := ((36823753367725841991772274349757343214199956800702476183368724215121 : Rat) / 4437573305048894118473255551296284039357850693264922660383403115328140625)
def q11EdgeS004G002082E0LogP4 : Rat := ((1225097736698409687210767408462542679629531263762495434217456286471100504910167041568871361 : Rat) / 7292236084756344972969976720961547791199834816902809572922887794166063767551031459371292187890625)
def q11EdgeS004G002082E0LogP5 : Rat := ((40758052267941751116975793876969831487040153473746283779635425738593513405033109412327994843145604259631192593201 : Rat) / 11983285336451841462328269788117671894407798276431496667886579742138247150407556568031243322756071355048001080419931640625)
def q11EdgeS004G002082E0LogP6 : Rat := ((1355988812087100289666395394365269348018589131304468310154799733593521560590329174395297228130675450494264502993171699473102597485044641 : Rat) / 19692056837682565494819243016572173147266377103612836706945090190915156723768161192430384666018320296491656786592439773301448500673770019775390625)
theorem q11EdgeS004G002082E0LogH6_exact : hsum (q11EdgeS004G002082E0LogY ^ 2) 6 0 = q11EdgeS004G002082E0LogH6 := by
  have hBridge1 : q11EdgeS004G002082E0LogY = N3.frac (182398533479) (1281910161255) := rfl
  have hInt2 : (1281910161255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1281910161255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1643293661528820103175025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182398533479 : Int) * (182398533479 : Int) * (1643293661528820103175025 : Int) = (33269225015289883843441 : Int) * 1281910161255 * 1281910161255 := rfl
  have hBridge6 : (q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogY) = N3.frac (33269225015289883843441) (1643293661528820103175025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082E0LogY ^ 2) = (q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogY) := pow_two q11EdgeS004G002082E0LogY
  have hBridge8 : (q11EdgeS004G002082E0LogY ^ 2) = N3.frac (33269225015289883843441) (1643293661528820103175025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G002082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G002082E0LogH5_exact : hsum (q11EdgeS004G002082E0LogY ^ 2) 5 1 = q11EdgeS004G002082E0LogH5 := by
  have hBridge1 : q11EdgeS004G002082E0LogY = N3.frac (182398533479) (1281910161255) := rfl
  have hInt2 : (1281910161255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1281910161255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1643293661528820103175025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182398533479 : Int) * (182398533479 : Int) * (1643293661528820103175025 : Int) = (33269225015289883843441 : Int) * 1281910161255 * 1281910161255 := rfl
  have hBridge6 : (q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogY) = N3.frac (33269225015289883843441) (1643293661528820103175025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082E0LogY ^ 2) = (q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogY) := pow_two q11EdgeS004G002082E0LogY
  have hBridge8 : (q11EdgeS004G002082E0LogY ^ 2) = N3.frac (33269225015289883843441) (1643293661528820103175025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1643293661528820103175025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33269225015289883843441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1643293661528820103175025 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G002082E0LogY ^ 2) * q11EdgeS004G002082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G002082E0LogY ^ 2) * q11EdgeS004G002082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G002082E0LogY ^ 2) * q11EdgeS004G002082E0LogH6)) = q11EdgeS004G002082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082E0LogY ^ 2) 5 0 q11EdgeS004G002082E0LogH6 q11EdgeS004G002082E0LogH5 q11EdgeS004G002082E0LogH6_exact hBridge32
theorem q11EdgeS004G002082E0LogH4_exact : hsum (q11EdgeS004G002082E0LogY ^ 2) 4 2 = q11EdgeS004G002082E0LogH4 := by
  have hBridge1 : q11EdgeS004G002082E0LogY = N3.frac (182398533479) (1281910161255) := rfl
  have hInt2 : (1281910161255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1281910161255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1643293661528820103175025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182398533479 : Int) * (182398533479 : Int) * (1643293661528820103175025 : Int) = (33269225015289883843441 : Int) * 1281910161255 * 1281910161255 := rfl
  have hBridge6 : (q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogY) = N3.frac (33269225015289883843441) (1643293661528820103175025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082E0LogY ^ 2) = (q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogY) := pow_two q11EdgeS004G002082E0LogY
  have hBridge8 : (q11EdgeS004G002082E0LogY ^ 2) = N3.frac (33269225015289883843441) (1643293661528820103175025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082E0LogH4 = N3.frac (680579751924245558870972) (6025410092272340378308425) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1643293661528820103175025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18076230276817021134925275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33269225015289883843441 : Int) * (1 : Int) * (18076230276817021134925275 : Int) = (33269225015289883843441 : Int) * 1643293661528820103175025 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G002082E0LogY ^ 2) * q11EdgeS004G002082E0LogH5) = N3.frac (33269225015289883843441) (18076230276817021134925275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18076230276817021134925275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6025410092272340378308425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18076230276817021134925275 + (33269225015289883843441 : Int) * 9) * (6025410092272340378308425 : Int) = (680579751924245558870972 : Int) * 9 * 18076230276817021134925275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G002082E0LogY ^ 2) * q11EdgeS004G002082E0LogH5)) = N3.frac (680579751924245558870972) (6025410092272340378308425) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6025410092272340378308425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6025410092272340378308425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (680579751924245558870972 : Int) * 6025410092272340378308425 = (680579751924245558870972 : Int) * 6025410092272340378308425 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G002082E0LogY ^ 2) * q11EdgeS004G002082E0LogH5)) = q11EdgeS004G002082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082E0LogY ^ 2) 4 1 q11EdgeS004G002082E0LogH5 q11EdgeS004G002082E0LogH4 q11EdgeS004G002082E0LogH5_exact hBridge32
theorem q11EdgeS004G002082E0LogH3_exact : hsum (q11EdgeS004G002082E0LogY ^ 2) 3 3 = q11EdgeS004G002082E0LogH3 := by
  have hBridge1 : q11EdgeS004G002082E0LogY = N3.frac (182398533479) (1281910161255) := rfl
  have hInt2 : (1281910161255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1281910161255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1643293661528820103175025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182398533479 : Int) * (182398533479 : Int) * (1643293661528820103175025 : Int) = (33269225015289883843441 : Int) * 1281910161255 * 1281910161255 := rfl
  have hBridge6 : (q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogY) = N3.frac (33269225015289883843441) (1643293661528820103175025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082E0LogY ^ 2) = (q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogY) := pow_two q11EdgeS004G002082E0LogY
  have hBridge8 : (q11EdgeS004G002082E0LogY ^ 2) = N3.frac (33269225015289883843441) (1643293661528820103175025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082E0LogH3 = N3.frac (10060014739096245272621013685766922255752979548189) (69310627489200440111831108547914081542868449599375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082E0LogH4 = N3.frac (680579751924245558870972) (6025410092272340378308425) := rfl
  have hInt19 : (1643293661528820103175025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6025410092272340378308425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9901518212742920015975872649702011648981207085625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33269225015289883843441 : Int) * (680579751924245558870972 : Int) * (9901518212742920015975872649702011648981207085625 : Int) = (22642360907617893806448719437844372395967494652 : Int) * 1643293661528820103175025 * 6025410092272340378308425 := rfl
  have hBridge23 : ((q11EdgeS004G002082E0LogY ^ 2) * q11EdgeS004G002082E0LogH4) = N3.frac (22642360907617893806448719437844372395967494652) (9901518212742920015975872649702011648981207085625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9901518212742920015975872649702011648981207085625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (69310627489200440111831108547914081542868449599375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9901518212742920015975872649702011648981207085625 + (22642360907617893806448719437844372395967494652 : Int) * 7) * (69310627489200440111831108547914081542868449599375 : Int) = (10060014739096245272621013685766922255752979548189 : Int) * 7 * 9901518212742920015975872649702011648981207085625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G002082E0LogY ^ 2) * q11EdgeS004G002082E0LogH4)) = N3.frac (10060014739096245272621013685766922255752979548189) (69310627489200440111831108547914081542868449599375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (69310627489200440111831108547914081542868449599375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (69310627489200440111831108547914081542868449599375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10060014739096245272621013685766922255752979548189 : Int) * 69310627489200440111831108547914081542868449599375 = (10060014739096245272621013685766922255752979548189 : Int) * 69310627489200440111831108547914081542868449599375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G002082E0LogY ^ 2) * q11EdgeS004G002082E0LogH4)) = q11EdgeS004G002082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082E0LogY ^ 2) 3 2 q11EdgeS004G002082E0LogH4 q11EdgeS004G002082E0LogH3 q11EdgeS004G002082E0LogH4_exact hBridge32
theorem q11EdgeS004G002082E0LogH2_exact : hsum (q11EdgeS004G002082E0LogY ^ 2) 2 4 = q11EdgeS004G002082E0LogH2 := by
  have hBridge1 : q11EdgeS004G002082E0LogY = N3.frac (182398533479) (1281910161255) := rfl
  have hInt2 : (1281910161255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1281910161255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1643293661528820103175025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182398533479 : Int) * (182398533479 : Int) * (1643293661528820103175025 : Int) = (33269225015289883843441 : Int) * 1281910161255 * 1281910161255 := rfl
  have hBridge6 : (q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogY) = N3.frac (33269225015289883843441) (1643293661528820103175025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082E0LogY ^ 2) = (q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogY) := pow_two q11EdgeS004G002082E0LogY
  have hBridge8 : (q11EdgeS004G002082E0LogY ^ 2) = N3.frac (33269225015289883843441) (1643293661528820103175025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082E0LogH2 = N3.frac (23114231859929782212283479348209871714369302390466532315334220820342200224) (113897714829588282374146892483271290343518167793799681616507346626755609375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082E0LogH3 = N3.frac (10060014739096245272621013685766922255752979548189) (69310627489200440111831108547914081542868449599375) := rfl
  have hInt19 : (1643293661528820103175025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (69310627489200440111831108547914081542868449599375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (113897714829588282374146892483271290343518167793799681616507346626755609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33269225015289883843441 : Int) * (10060014739096245272621013685766922255752979548189 : Int) * (113897714829588282374146892483271290343518167793799681616507346626755609375 : Int) = (334688894012125737454100851555613645665668831706595992032751494991078349 : Int) * 1643293661528820103175025 * 69310627489200440111831108547914081542868449599375 := rfl
  have hBridge23 : ((q11EdgeS004G002082E0LogY ^ 2) * q11EdgeS004G002082E0LogH3) = N3.frac (334688894012125737454100851555613645665668831706595992032751494991078349) (113897714829588282374146892483271290343518167793799681616507346626755609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (113897714829588282374146892483271290343518167793799681616507346626755609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (113897714829588282374146892483271290343518167793799681616507346626755609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 113897714829588282374146892483271290343518167793799681616507346626755609375 + (334688894012125737454100851555613645665668831706595992032751494991078349 : Int) * 5) * (113897714829588282374146892483271290343518167793799681616507346626755609375 : Int) = (23114231859929782212283479348209871714369302390466532315334220820342200224 : Int) * 5 * 113897714829588282374146892483271290343518167793799681616507346626755609375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G002082E0LogY ^ 2) * q11EdgeS004G002082E0LogH3)) = N3.frac (23114231859929782212283479348209871714369302390466532315334220820342200224) (113897714829588282374146892483271290343518167793799681616507346626755609375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (113897714829588282374146892483271290343518167793799681616507346626755609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (113897714829588282374146892483271290343518167793799681616507346626755609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23114231859929782212283479348209871714369302390466532315334220820342200224 : Int) * 113897714829588282374146892483271290343518167793799681616507346626755609375 = (23114231859929782212283479348209871714369302390466532315334220820342200224 : Int) * 113897714829588282374146892483271290343518167793799681616507346626755609375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G002082E0LogY ^ 2) * q11EdgeS004G002082E0LogH3)) = q11EdgeS004G002082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082E0LogY ^ 2) 2 3 q11EdgeS004G002082E0LogH3 q11EdgeS004G002082E0LogH2 q11EdgeS004G002082E0LogH3_exact hBridge32
theorem q11EdgeS004G002082E0LogH1_exact : hsum (q11EdgeS004G002082E0LogY ^ 2) 1 5 = q11EdgeS004G002082E0LogH1 := by
  have hBridge1 : q11EdgeS004G002082E0LogY = N3.frac (182398533479) (1281910161255) := rfl
  have hInt2 : (1281910161255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1281910161255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1643293661528820103175025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182398533479 : Int) * (182398533479 : Int) * (1643293661528820103175025 : Int) = (33269225015289883843441 : Int) * 1281910161255 * 1281910161255 := rfl
  have hBridge6 : (q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogY) = N3.frac (33269225015289883843441) (1643293661528820103175025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082E0LogY ^ 2) = (q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogY) := pow_two q11EdgeS004G002082E0LogY
  have hBridge8 : (q11EdgeS004G002082E0LogY ^ 2) = N3.frac (33269225015289883843441) (1643293661528820103175025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082E0LogH1 = N3.frac (63158123528163426653188836154412909672751599012936704836778988642571523294556471245605501543083909) (187167392842079520972896069171346393307462426967172112371687453383595636700476474123863166155859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082E0LogH2 = N3.frac (23114231859929782212283479348209871714369302390466532315334220820342200224) (113897714829588282374146892483271290343518167793799681616507346626755609375) := rfl
  have hInt19 : (1643293661528820103175025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (113897714829588282374146892483271290343518167793799681616507346626755609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (187167392842079520972896069171346393307462426967172112371687453383595636700476474123863166155859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33269225015289883843441 : Int) * (23114231859929782212283479348209871714369302390466532315334220820342200224 : Int) * (187167392842079520972896069171346393307462426967172112371687453383595636700476474123863166155859375 : Int) = (768992580803586328890146430630778570264123357212667379549837514706311061064313204317779491130784 : Int) * 1643293661528820103175025 * 113897714829588282374146892483271290343518167793799681616507346626755609375 := rfl
  have hBridge23 : ((q11EdgeS004G002082E0LogY ^ 2) * q11EdgeS004G002082E0LogH2) = N3.frac (768992580803586328890146430630778570264123357212667379549837514706311061064313204317779491130784) (187167392842079520972896069171346393307462426967172112371687453383595636700476474123863166155859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (187167392842079520972896069171346393307462426967172112371687453383595636700476474123863166155859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (187167392842079520972896069171346393307462426967172112371687453383595636700476474123863166155859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 187167392842079520972896069171346393307462426967172112371687453383595636700476474123863166155859375 + (768992580803586328890146430630778570264123357212667379549837514706311061064313204317779491130784 : Int) * 3) * (187167392842079520972896069171346393307462426967172112371687453383595636700476474123863166155859375 : Int) = (63158123528163426653188836154412909672751599012936704836778988642571523294556471245605501543083909 : Int) * 3 * 187167392842079520972896069171346393307462426967172112371687453383595636700476474123863166155859375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G002082E0LogY ^ 2) * q11EdgeS004G002082E0LogH2)) = N3.frac (63158123528163426653188836154412909672751599012936704836778988642571523294556471245605501543083909) (187167392842079520972896069171346393307462426967172112371687453383595636700476474123863166155859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (187167392842079520972896069171346393307462426967172112371687453383595636700476474123863166155859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (187167392842079520972896069171346393307462426967172112371687453383595636700476474123863166155859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63158123528163426653188836154412909672751599012936704836778988642571523294556471245605501543083909 : Int) * 187167392842079520972896069171346393307462426967172112371687453383595636700476474123863166155859375 = (63158123528163426653188836154412909672751599012936704836778988642571523294556471245605501543083909 : Int) * 187167392842079520972896069171346393307462426967172112371687453383595636700476474123863166155859375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G002082E0LogY ^ 2) * q11EdgeS004G002082E0LogH2)) = q11EdgeS004G002082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082E0LogY ^ 2) 1 4 q11EdgeS004G002082E0LogH2 q11EdgeS004G002082E0LogH1 q11EdgeS004G002082E0LogH2_exact hBridge32
theorem q11EdgeS004G002082E0LogH0_exact : hsum (q11EdgeS004G002082E0LogY ^ 2) 0 6 = q11EdgeS004G002082E0LogH0 := by
  have hBridge1 : q11EdgeS004G002082E0LogY = N3.frac (182398533479) (1281910161255) := rfl
  have hInt2 : (1281910161255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1281910161255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1643293661528820103175025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182398533479 : Int) * (182398533479 : Int) * (1643293661528820103175025 : Int) = (33269225015289883843441 : Int) * 1281910161255 * 1281910161255 := rfl
  have hBridge6 : (q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogY) = N3.frac (33269225015289883843441) (1643293661528820103175025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082E0LogY ^ 2) = (q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogY) := pow_two q11EdgeS004G002082E0LogY
  have hBridge8 : (q11EdgeS004G002082E0LogY ^ 2) = N3.frac (33269225015289883843441) (1643293661528820103175025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082E0LogH0 = N3.frac (309672212125465874117036844450986904079440326889246369470661600956400732211647580133196036137469380921914041652237794400244) (307570990302263930866425591228353578623133489095075081142422213381548343527127285246135245284072498112898694397444912109375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082E0LogH1 = N3.frac (63158123528163426653188836154412909672751599012936704836778988642571523294556471245605501543083909) (187167392842079520972896069171346393307462426967172112371687453383595636700476474123863166155859375) := rfl
  have hInt19 : (1643293661528820103175025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (187167392842079520972896069171346393307462426967172112371687453383595636700476474123863166155859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (307570990302263930866425591228353578623133489095075081142422213381548343527127285246135245284072498112898694397444912109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33269225015289883843441 : Int) * (63158123528163426653188836154412909672751599012936704836778988642571523294556471245605501543083909 : Int) * (307570990302263930866425591228353578623133489095075081142422213381548343527127285246135245284072498112898694397444912109375 : Int) = (2101221823201943250611253222633325456306837794171288328239387574852388684520294887060790853396882809015347254792882290869 : Int) * 1643293661528820103175025 * 187167392842079520972896069171346393307462426967172112371687453383595636700476474123863166155859375 := rfl
  have hBridge23 : ((q11EdgeS004G002082E0LogY ^ 2) * q11EdgeS004G002082E0LogH1) = N3.frac (2101221823201943250611253222633325456306837794171288328239387574852388684520294887060790853396882809015347254792882290869) (307570990302263930866425591228353578623133489095075081142422213381548343527127285246135245284072498112898694397444912109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (307570990302263930866425591228353578623133489095075081142422213381548343527127285246135245284072498112898694397444912109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (307570990302263930866425591228353578623133489095075081142422213381548343527127285246135245284072498112898694397444912109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 307570990302263930866425591228353578623133489095075081142422213381548343527127285246135245284072498112898694397444912109375 + (2101221823201943250611253222633325456306837794171288328239387574852388684520294887060790853396882809015347254792882290869 : Int) * 1) * (307570990302263930866425591228353578623133489095075081142422213381548343527127285246135245284072498112898694397444912109375 : Int) = (309672212125465874117036844450986904079440326889246369470661600956400732211647580133196036137469380921914041652237794400244 : Int) * 1 * 307570990302263930866425591228353578623133489095075081142422213381548343527127285246135245284072498112898694397444912109375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G002082E0LogY ^ 2) * q11EdgeS004G002082E0LogH1)) = N3.frac (309672212125465874117036844450986904079440326889246369470661600956400732211647580133196036137469380921914041652237794400244) (307570990302263930866425591228353578623133489095075081142422213381548343527127285246135245284072498112898694397444912109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (307570990302263930866425591228353578623133489095075081142422213381548343527127285246135245284072498112898694397444912109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (307570990302263930866425591228353578623133489095075081142422213381548343527127285246135245284072498112898694397444912109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (309672212125465874117036844450986904079440326889246369470661600956400732211647580133196036137469380921914041652237794400244 : Int) * 307570990302263930866425591228353578623133489095075081142422213381548343527127285246135245284072498112898694397444912109375 = (309672212125465874117036844450986904079440326889246369470661600956400732211647580133196036137469380921914041652237794400244 : Int) * 307570990302263930866425591228353578623133489095075081142422213381548343527127285246135245284072498112898694397444912109375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G002082E0LogY ^ 2) * q11EdgeS004G002082E0LogH1)) = q11EdgeS004G002082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082E0LogY ^ 2) 0 5 q11EdgeS004G002082E0LogH1 q11EdgeS004G002082E0LogH0 q11EdgeS004G002082E0LogH1_exact hBridge32
theorem q11EdgeS004G002082E0LogP0_exact : (q11EdgeS004G002082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G002082E0LogP0 := by
  have hBridge1 : q11EdgeS004G002082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G002082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G002082E0LogP1_exact : (q11EdgeS004G002082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G002082E0LogP1 := by
  have hBridge1 : q11EdgeS004G002082E0LogP1 = N3.frac (33269225015289883843441) (1643293661528820103175025) := rfl
  have hBridge2 : q11EdgeS004G002082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G002082E0LogY = N3.frac (182398533479) (1281910161255) := rfl
  have hInt4 : (1281910161255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1281910161255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1643293661528820103175025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182398533479 : Int) * (182398533479 : Int) * (1643293661528820103175025 : Int) = (33269225015289883843441 : Int) * 1281910161255 * 1281910161255 := rfl
  have hBridge8 : (q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogY) = N3.frac (33269225015289883843441) (1643293661528820103175025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082E0LogY ^ 2) = (q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogY) := pow_two q11EdgeS004G002082E0LogY
  have hBridge10 : (q11EdgeS004G002082E0LogY ^ 2) = N3.frac (33269225015289883843441) (1643293661528820103175025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1643293661528820103175025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1643293661528820103175025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33269225015289883843441 : Int) * (1643293661528820103175025 : Int) = (33269225015289883843441 : Int) * 1 * 1643293661528820103175025 := rfl
  have hBridge15 : (q11EdgeS004G002082E0LogP0 * (q11EdgeS004G002082E0LogY ^ 2)) = N3.frac (33269225015289883843441) (1643293661528820103175025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1643293661528820103175025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1643293661528820103175025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33269225015289883843441 : Int) * 1643293661528820103175025 = (33269225015289883843441 : Int) * 1643293661528820103175025 := rfl
  have hBridge19 : (q11EdgeS004G002082E0LogP0 * (q11EdgeS004G002082E0LogY ^ 2)) = q11EdgeS004G002082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082E0LogY ^ 2) 0 q11EdgeS004G002082E0LogP0 q11EdgeS004G002082E0LogP1 q11EdgeS004G002082E0LogP0_exact hBridge19
theorem q11EdgeS004G002082E0LogP2_exact : (q11EdgeS004G002082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G002082E0LogP2 := by
  have hBridge1 : q11EdgeS004G002082E0LogP2 = N3.frac (1106841333117990171856387354395918126198720481) (2700414058020796367993419813555094086085783750625) := rfl
  have hBridge2 : q11EdgeS004G002082E0LogP1 = N3.frac (33269225015289883843441) (1643293661528820103175025) := rfl
  have hBridge3 : q11EdgeS004G002082E0LogY = N3.frac (182398533479) (1281910161255) := rfl
  have hInt4 : (1281910161255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1281910161255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1643293661528820103175025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182398533479 : Int) * (182398533479 : Int) * (1643293661528820103175025 : Int) = (33269225015289883843441 : Int) * 1281910161255 * 1281910161255 := rfl
  have hBridge8 : (q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogY) = N3.frac (33269225015289883843441) (1643293661528820103175025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082E0LogY ^ 2) = (q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogY) := pow_two q11EdgeS004G002082E0LogY
  have hBridge10 : (q11EdgeS004G002082E0LogY ^ 2) = N3.frac (33269225015289883843441) (1643293661528820103175025) := hBridge9.trans hBridge8
  have hInt11 : (1643293661528820103175025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1643293661528820103175025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2700414058020796367993419813555094086085783750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33269225015289883843441 : Int) * (33269225015289883843441 : Int) * (2700414058020796367993419813555094086085783750625 : Int) = (1106841333117990171856387354395918126198720481 : Int) * 1643293661528820103175025 * 1643293661528820103175025 := rfl
  have hBridge15 : (q11EdgeS004G002082E0LogP1 * (q11EdgeS004G002082E0LogY ^ 2)) = N3.frac (1106841333117990171856387354395918126198720481) (2700414058020796367993419813555094086085783750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2700414058020796367993419813555094086085783750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2700414058020796367993419813555094086085783750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1106841333117990171856387354395918126198720481 : Int) * 2700414058020796367993419813555094086085783750625 = (1106841333117990171856387354395918126198720481 : Int) * 2700414058020796367993419813555094086085783750625 := rfl
  have hBridge19 : (q11EdgeS004G002082E0LogP1 * (q11EdgeS004G002082E0LogY ^ 2)) = q11EdgeS004G002082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082E0LogY ^ 2) 1 q11EdgeS004G002082E0LogP1 q11EdgeS004G002082E0LogP2 q11EdgeS004G002082E0LogP1_exact hBridge19
theorem q11EdgeS004G002082E0LogP3_exact : (q11EdgeS004G002082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G002082E0LogP3 := by
  have hBridge1 : q11EdgeS004G002082E0LogP3 = N3.frac (36823753367725841991772274349757343214199956800702476183368724215121) (4437573305048894118473255551296284039357850693264922660383403115328140625) := rfl
  have hBridge2 : q11EdgeS004G002082E0LogP2 = N3.frac (1106841333117990171856387354395918126198720481) (2700414058020796367993419813555094086085783750625) := rfl
  have hBridge3 : q11EdgeS004G002082E0LogY = N3.frac (182398533479) (1281910161255) := rfl
  have hInt4 : (1281910161255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1281910161255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1643293661528820103175025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182398533479 : Int) * (182398533479 : Int) * (1643293661528820103175025 : Int) = (33269225015289883843441 : Int) * 1281910161255 * 1281910161255 := rfl
  have hBridge8 : (q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogY) = N3.frac (33269225015289883843441) (1643293661528820103175025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082E0LogY ^ 2) = (q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogY) := pow_two q11EdgeS004G002082E0LogY
  have hBridge10 : (q11EdgeS004G002082E0LogY ^ 2) = N3.frac (33269225015289883843441) (1643293661528820103175025) := hBridge9.trans hBridge8
  have hInt11 : (2700414058020796367993419813555094086085783750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1643293661528820103175025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4437573305048894118473255551296284039357850693264922660383403115328140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1106841333117990171856387354395918126198720481 : Int) * (33269225015289883843441 : Int) * (4437573305048894118473255551296284039357850693264922660383403115328140625 : Int) = (36823753367725841991772274349757343214199956800702476183368724215121 : Int) * 2700414058020796367993419813555094086085783750625 * 1643293661528820103175025 := rfl
  have hBridge15 : (q11EdgeS004G002082E0LogP2 * (q11EdgeS004G002082E0LogY ^ 2)) = N3.frac (36823753367725841991772274349757343214199956800702476183368724215121) (4437573305048894118473255551296284039357850693264922660383403115328140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4437573305048894118473255551296284039357850693264922660383403115328140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4437573305048894118473255551296284039357850693264922660383403115328140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36823753367725841991772274349757343214199956800702476183368724215121 : Int) * 4437573305048894118473255551296284039357850693264922660383403115328140625 = (36823753367725841991772274349757343214199956800702476183368724215121 : Int) * 4437573305048894118473255551296284039357850693264922660383403115328140625 := rfl
  have hBridge19 : (q11EdgeS004G002082E0LogP2 * (q11EdgeS004G002082E0LogY ^ 2)) = q11EdgeS004G002082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082E0LogY ^ 2) 2 q11EdgeS004G002082E0LogP2 q11EdgeS004G002082E0LogP3 q11EdgeS004G002082E0LogP2_exact hBridge19
theorem q11EdgeS004G002082E0LogP4_exact : (q11EdgeS004G002082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G002082E0LogP4 := by
  have hBridge1 : q11EdgeS004G002082E0LogP4 = N3.frac (1225097736698409687210767408462542679629531263762495434217456286471100504910167041568871361) (7292236084756344972969976720961547791199834816902809572922887794166063767551031459371292187890625) := rfl
  have hBridge2 : q11EdgeS004G002082E0LogP3 = N3.frac (36823753367725841991772274349757343214199956800702476183368724215121) (4437573305048894118473255551296284039357850693264922660383403115328140625) := rfl
  have hBridge3 : q11EdgeS004G002082E0LogY = N3.frac (182398533479) (1281910161255) := rfl
  have hInt4 : (1281910161255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1281910161255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1643293661528820103175025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182398533479 : Int) * (182398533479 : Int) * (1643293661528820103175025 : Int) = (33269225015289883843441 : Int) * 1281910161255 * 1281910161255 := rfl
  have hBridge8 : (q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogY) = N3.frac (33269225015289883843441) (1643293661528820103175025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082E0LogY ^ 2) = (q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogY) := pow_two q11EdgeS004G002082E0LogY
  have hBridge10 : (q11EdgeS004G002082E0LogY ^ 2) = N3.frac (33269225015289883843441) (1643293661528820103175025) := hBridge9.trans hBridge8
  have hInt11 : (4437573305048894118473255551296284039357850693264922660383403115328140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1643293661528820103175025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7292236084756344972969976720961547791199834816902809572922887794166063767551031459371292187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36823753367725841991772274349757343214199956800702476183368724215121 : Int) * (33269225015289883843441 : Int) * (7292236084756344972969976720961547791199834816902809572922887794166063767551031459371292187890625 : Int) = (1225097736698409687210767408462542679629531263762495434217456286471100504910167041568871361 : Int) * 4437573305048894118473255551296284039357850693264922660383403115328140625 * 1643293661528820103175025 := rfl
  have hBridge15 : (q11EdgeS004G002082E0LogP3 * (q11EdgeS004G002082E0LogY ^ 2)) = N3.frac (1225097736698409687210767408462542679629531263762495434217456286471100504910167041568871361) (7292236084756344972969976720961547791199834816902809572922887794166063767551031459371292187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7292236084756344972969976720961547791199834816902809572922887794166063767551031459371292187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7292236084756344972969976720961547791199834816902809572922887794166063767551031459371292187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1225097736698409687210767408462542679629531263762495434217456286471100504910167041568871361 : Int) * 7292236084756344972969976720961547791199834816902809572922887794166063767551031459371292187890625 = (1225097736698409687210767408462542679629531263762495434217456286471100504910167041568871361 : Int) * 7292236084756344972969976720961547791199834816902809572922887794166063767551031459371292187890625 := rfl
  have hBridge19 : (q11EdgeS004G002082E0LogP3 * (q11EdgeS004G002082E0LogY ^ 2)) = q11EdgeS004G002082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082E0LogY ^ 2) 3 q11EdgeS004G002082E0LogP3 q11EdgeS004G002082E0LogP4 q11EdgeS004G002082E0LogP3_exact hBridge19
theorem q11EdgeS004G002082E0LogP5_exact : (q11EdgeS004G002082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G002082E0LogP5 := by
  have hBridge1 : q11EdgeS004G002082E0LogP5 = N3.frac (40758052267941751116975793876969831487040153473746283779635425738593513405033109412327994843145604259631192593201) (11983285336451841462328269788117671894407798276431496667886579742138247150407556568031243322756071355048001080419931640625) := rfl
  have hBridge2 : q11EdgeS004G002082E0LogP4 = N3.frac (1225097736698409687210767408462542679629531263762495434217456286471100504910167041568871361) (7292236084756344972969976720961547791199834816902809572922887794166063767551031459371292187890625) := rfl
  have hBridge3 : q11EdgeS004G002082E0LogY = N3.frac (182398533479) (1281910161255) := rfl
  have hInt4 : (1281910161255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1281910161255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1643293661528820103175025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182398533479 : Int) * (182398533479 : Int) * (1643293661528820103175025 : Int) = (33269225015289883843441 : Int) * 1281910161255 * 1281910161255 := rfl
  have hBridge8 : (q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogY) = N3.frac (33269225015289883843441) (1643293661528820103175025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082E0LogY ^ 2) = (q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogY) := pow_two q11EdgeS004G002082E0LogY
  have hBridge10 : (q11EdgeS004G002082E0LogY ^ 2) = N3.frac (33269225015289883843441) (1643293661528820103175025) := hBridge9.trans hBridge8
  have hInt11 : (7292236084756344972969976720961547791199834816902809572922887794166063767551031459371292187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1643293661528820103175025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11983285336451841462328269788117671894407798276431496667886579742138247150407556568031243322756071355048001080419931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1225097736698409687210767408462542679629531263762495434217456286471100504910167041568871361 : Int) * (33269225015289883843441 : Int) * (11983285336451841462328269788117671894407798276431496667886579742138247150407556568031243322756071355048001080419931640625 : Int) = (40758052267941751116975793876969831487040153473746283779635425738593513405033109412327994843145604259631192593201 : Int) * 7292236084756344972969976720961547791199834816902809572922887794166063767551031459371292187890625 * 1643293661528820103175025 := rfl
  have hBridge15 : (q11EdgeS004G002082E0LogP4 * (q11EdgeS004G002082E0LogY ^ 2)) = N3.frac (40758052267941751116975793876969831487040153473746283779635425738593513405033109412327994843145604259631192593201) (11983285336451841462328269788117671894407798276431496667886579742138247150407556568031243322756071355048001080419931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11983285336451841462328269788117671894407798276431496667886579742138247150407556568031243322756071355048001080419931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11983285336451841462328269788117671894407798276431496667886579742138247150407556568031243322756071355048001080419931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40758052267941751116975793876969831487040153473746283779635425738593513405033109412327994843145604259631192593201 : Int) * 11983285336451841462328269788117671894407798276431496667886579742138247150407556568031243322756071355048001080419931640625 = (40758052267941751116975793876969831487040153473746283779635425738593513405033109412327994843145604259631192593201 : Int) * 11983285336451841462328269788117671894407798276431496667886579742138247150407556568031243322756071355048001080419931640625 := rfl
  have hBridge19 : (q11EdgeS004G002082E0LogP4 * (q11EdgeS004G002082E0LogY ^ 2)) = q11EdgeS004G002082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082E0LogY ^ 2) 4 q11EdgeS004G002082E0LogP4 q11EdgeS004G002082E0LogP5 q11EdgeS004G002082E0LogP4_exact hBridge19
theorem q11EdgeS004G002082E0LogP6_exact : (q11EdgeS004G002082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G002082E0LogP6 := by
  have hBridge1 : q11EdgeS004G002082E0LogP6 = N3.frac (1355988812087100289666395394365269348018589131304468310154799733593521560590329174395297228130675450494264502993171699473102597485044641) (19692056837682565494819243016572173147266377103612836706945090190915156723768161192430384666018320296491656786592439773301448500673770019775390625) := rfl
  have hBridge2 : q11EdgeS004G002082E0LogP5 = N3.frac (40758052267941751116975793876969831487040153473746283779635425738593513405033109412327994843145604259631192593201) (11983285336451841462328269788117671894407798276431496667886579742138247150407556568031243322756071355048001080419931640625) := rfl
  have hBridge3 : q11EdgeS004G002082E0LogY = N3.frac (182398533479) (1281910161255) := rfl
  have hInt4 : (1281910161255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1281910161255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1643293661528820103175025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182398533479 : Int) * (182398533479 : Int) * (1643293661528820103175025 : Int) = (33269225015289883843441 : Int) * 1281910161255 * 1281910161255 := rfl
  have hBridge8 : (q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogY) = N3.frac (33269225015289883843441) (1643293661528820103175025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082E0LogY ^ 2) = (q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogY) := pow_two q11EdgeS004G002082E0LogY
  have hBridge10 : (q11EdgeS004G002082E0LogY ^ 2) = N3.frac (33269225015289883843441) (1643293661528820103175025) := hBridge9.trans hBridge8
  have hInt11 : (11983285336451841462328269788117671894407798276431496667886579742138247150407556568031243322756071355048001080419931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1643293661528820103175025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19692056837682565494819243016572173147266377103612836706945090190915156723768161192430384666018320296491656786592439773301448500673770019775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40758052267941751116975793876969831487040153473746283779635425738593513405033109412327994843145604259631192593201 : Int) * (33269225015289883843441 : Int) * (19692056837682565494819243016572173147266377103612836706945090190915156723768161192430384666018320296491656786592439773301448500673770019775390625 : Int) = (1355988812087100289666395394365269348018589131304468310154799733593521560590329174395297228130675450494264502993171699473102597485044641 : Int) * 11983285336451841462328269788117671894407798276431496667886579742138247150407556568031243322756071355048001080419931640625 * 1643293661528820103175025 := rfl
  have hBridge15 : (q11EdgeS004G002082E0LogP5 * (q11EdgeS004G002082E0LogY ^ 2)) = N3.frac (1355988812087100289666395394365269348018589131304468310154799733593521560590329174395297228130675450494264502993171699473102597485044641) (19692056837682565494819243016572173147266377103612836706945090190915156723768161192430384666018320296491656786592439773301448500673770019775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19692056837682565494819243016572173147266377103612836706945090190915156723768161192430384666018320296491656786592439773301448500673770019775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19692056837682565494819243016572173147266377103612836706945090190915156723768161192430384666018320296491656786592439773301448500673770019775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1355988812087100289666395394365269348018589131304468310154799733593521560590329174395297228130675450494264502993171699473102597485044641 : Int) * 19692056837682565494819243016572173147266377103612836706945090190915156723768161192430384666018320296491656786592439773301448500673770019775390625 = (1355988812087100289666395394365269348018589131304468310154799733593521560590329174395297228130675450494264502993171699473102597485044641 : Int) * 19692056837682565494819243016572173147266377103612836706945090190915156723768161192430384666018320296491656786592439773301448500673770019775390625 := rfl
  have hBridge19 : (q11EdgeS004G002082E0LogP5 * (q11EdgeS004G002082E0LogY ^ 2)) = q11EdgeS004G002082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082E0LogY ^ 2) 5 q11EdgeS004G002082E0LogP5 q11EdgeS004G002082E0LogP6 q11EdgeS004G002082E0LogP5_exact hBridge19
def q11EdgeS004G002082E0LogPositive : QI := ⟨((229909462603 : Rat) / 137438953472), ((919637850435 : Rat) / 549755813888)⟩
theorem q11EdgeS004G002082E0LogPositive_exact : logPos q11EdgeS004G002082E0LogArgument q11EdgeS004G002082E0LogK = q11EdgeS004G002082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G002082E0LogArgument q11EdgeS004G002082E0LogK q11EdgeS004G002082E0LogDown q11EdgeS004G002082E0LogUp q11EdgeS004G002082E0LogY q11EdgeS004G002082E0LogH0 q11EdgeS004G002082E0LogP6 q11EdgeS004G002082E0LogPositive
    q11EdgeS004G002082E0LogDown_exact q11EdgeS004G002082E0LogUp_exact q11EdgeS004G002082E0LogY_exact q11EdgeS004G002082E0LogH0_exact q11EdgeS004G002082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082E0LogDown = N3.frac (732154347367) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G002082E0LogUp = N3.frac (1464308694735) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G002082E0LogY = N3.frac (182398533479) (1281910161255) := rfl
  have hBridge7 : q11EdgeS004G002082E0LogH0 = N3.frac (309672212125465874117036844450986904079440326889246369470661600956400732211647580133196036137469380921914041652237794400244) (307570990302263930866425591228353578623133489095075081142422213381548343527127285246135245284072498112898694397444912109375) := rfl
  have hBridge8 : q11EdgeS004G002082E0LogP6 = N3.frac (1355988812087100289666395394365269348018589131304468310154799733593521560590329174395297228130675450494264502993171699473102597485044641) (19692056837682565494819243016572173147266377103612836706945090190915156723768161192430384666018320296491656786592439773301448500673770019775390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (732154347367 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 732154347366 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G002082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1281910161255 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1281910161254 rfl
  have hInt15 : (0 : Int) * 1281910161255 ≤ (182398533479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182398533479 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G002082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1281910161255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (307570990302263930866425591228353578623133489095075081142422213381548343527127285246135245284072498112898694397444912109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (394278377775735196808549801516997449500937371879258481293614669177234655892437873696783614647644354339016648530507572342108208447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (182398533479 : Int) * (309672212125465874117036844450986904079440326889246369470661600956400732211647580133196036137469380921914041652237794400244 : Int) * (394278377775735196808549801516997449500937371879258481293614669177234655892437873696783614647644354339016648530507572342108208447265625 : Int) = (56483757350882776988608344436869850198324358139690907846973673530325797373646314858674092476690302722423142211065895817182023959768876 : Int) * 1281910161255 * 307570990302263930866425591228353578623133489095075081142422213381548343527127285246135245284072498112898694397444912109375 := rfl
  have hBridge21 : (q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogH0) = N3.frac (56483757350882776988608344436869850198324358139690907846973673530325797373646314858674092476690302722423142211065895817182023959768876) (394278377775735196808549801516997449500937371879258481293614669177234655892437873696783614647644354339016648530507572342108208447265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (394278377775735196808549801516997449500937371879258481293614669177234655892437873696783614647644354339016648530507572342108208447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (394278377775735196808549801516997449500937371879258481293614669177234655892437873696783614647644354339016648530507572342108208447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (56483757350882776988608344436869850198324358139690907846973673530325797373646314858674092476690302722423142211065895817182023959768876 : Int) * (394278377775735196808549801516997449500937371879258481293614669177234655892437873696783614647644354339016648530507572342108208447265625 : Int) = (112967514701765553977216688873739700396648716279381815693947347060651594747292629717348184953380605444846284422131791634364047919537752 : Int) * 1 * 394278377775735196808549801516997449500937371879258481293614669177234655892437873696783614647644354339016648530507572342108208447265625 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogH0)) = N3.frac (112967514701765553977216688873739700396648716279381815693947347060651594747292629717348184953380605444846284422131791634364047919537752) (394278377775735196808549801516997449500937371879258481293614669177234655892437873696783614647644354339016648530507572342108208447265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1281910161255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (19692056837682565494819243016572173147266377103612836706945090190915156723768161192430384666018320296491656786592439773301448500673770019775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (25243447756236282893965834682451067116558022335331971346087963745066567291789241005423267492577224290059859162062829591756735491223790502199055534974365234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (182398533479 : Int) * (1355988812087100289666395394365269348018589131304468310154799733593521560590329174395297228130675450494264502993171699473102597485044641 : Int) * (25243447756236282893965834682451067116558022335331971346087963745066567291789241005423267492577224290059859162062829591756735491223790502199055534974365234375 : Int) = (247330370738618402048746618080384989129421131980583590012064794880398223346843482919571051045348906743861511046681323934740030787377776153248036039 : Int) * 1281910161255 * 19692056837682565494819243016572173147266377103612836706945090190915156723768161192430384666018320296491656786592439773301448500673770019775390625 := rfl
  have hBridge31 : (q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogP6) = N3.frac (247330370738618402048746618080384989129421131980583590012064794880398223346843482919571051045348906743861511046681323934740030787377776153248036039) (25243447756236282893965834682451067116558022335331971346087963745066567291789241005423267492577224290059859162062829591756735491223790502199055534974365234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1281910161255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1281910161255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1643293661528820103175025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (182398533479 : Int) * (182398533479 : Int) * (1643293661528820103175025 : Int) = (33269225015289883843441 : Int) * 1281910161255 * 1281910161255 := rfl
  have hBridge36 : (q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogY) = N3.frac (33269225015289883843441) (1643293661528820103175025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G002082E0LogY ^ 2) = (q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogY) := pow_two q11EdgeS004G002082E0LogY
  have hBridge38 : (q11EdgeS004G002082E0LogY ^ 2) = N3.frac (33269225015289883843441) (1643293661528820103175025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1643293661528820103175025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1643293661528820103175025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1643293661528820103175025 - (33269225015289883843441 : Int) * 1) * (1643293661528820103175025 : Int) = (1610024436513530219331584 : Int) * 1 * 1643293661528820103175025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G002082E0LogY ^ 2)) = N3.frac (1610024436513530219331584) (1643293661528820103175025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (25243447756236282893965834682451067116558022335331971346087963745066567291789241005423267492577224290059859162062829591756735491223790502199055534974365234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1643293661528820103175025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24732382714591435969243200946161343760656425330471244987976391238322072708506603378558469300647663225743512086055610713279144631764426014516366540800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1610024436513530219331584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (247330370738618402048746618080384989129421131980583590012064794880398223346843482919571051045348906743861511046681323934740030787377776153248036039 : Int) * 1643293661528820103175025 * (24732382714591435969243200946161343760656425330471244987976391238322072708506603378558469300647663225743512086055610713279144631764426014516366540800000000000 : Int) = (247330370738618402048746618080384989129421131980583590012064794880398223346843482919571051045348906743861511046681323934740030787377776153248036039 : Int) * 25243447756236282893965834682451067116558022335331971346087963745066567291789241005423267492577224290059859162062829591756735491223790502199055534974365234375 * (1610024436513530219331584 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogP6) / ((1 : Rat) - (q11EdgeS004G002082E0LogY ^ 2))) = N3.frac (247330370738618402048746618080384989129421131980583590012064794880398223346843482919571051045348906743861511046681323934740030787377776153248036039) (24732382714591435969243200946161343760656425330471244987976391238322072708506603378558469300647663225743512086055610713279144631764426014516366540800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (24732382714591435969243200946161343760656425330471244987976391238322072708506603378558469300647663225743512086055610713279144631764426014516366540800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (12366191357295717984621600473080671880328212665235622493988195619161036354253301689279234650323831612871756043027805356639572315882213007258183270400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (247330370738618402048746618080384989129421131980583590012064794880398223346843482919571051045348906743861511046681323934740030787377776153248036039 : Int) * (12366191357295717984621600473080671880328212665235622493988195619161036354253301689279234650323831612871756043027805356639572315882213007258183270400000000000 : Int) = (247330370738618402048746618080384989129421131980583590012064794880398223346843482919571051045348906743861511046681323934740030787377776153248036039 : Int) * 1 * 24732382714591435969243200946161343760656425330471244987976391238322072708506603378558469300647663225743512086055610713279144631764426014516366540800000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogP6) / ((1 : Rat) - (q11EdgeS004G002082E0LogY ^ 2)))) = N3.frac (247330370738618402048746618080384989129421131980583590012064794880398223346843482919571051045348906743861511046681323934740030787377776153248036039) (12366191357295717984621600473080671880328212665235622493988195619161036354253301689279234650323831612871756043027805356639572315882213007258183270400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G002082E0LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G002082E0LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G002082E0LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G002082E0LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1464308694735 : Int) * 549755813888 - (732154347367 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G002082E0LogUp - q11EdgeS004G002082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1464308694734 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (732154347367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1464308694734 : Int) = (1 : Int) * 1099511627776 * (732154347367 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G002082E0LogUp - q11EdgeS004G002082E0LogDown) / q11EdgeS004G002082E0LogDown) = N3.frac (1) (1464308694734) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (394278377775735196808549801516997449500937371879258481293614669177234655892437873696783614647644354339016648530507572342108208447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (12366191357295717984621600473080671880328212665235622493988195619161036354253301689279234650323831612871756043027805356639572315882213007258183270400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (952196734511770284815863236427211734785272375223142932037091062675399799277504230074501068074935034191125215313141012461247068322930401558880111820800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((112967514701765553977216688873739700396648716279381815693947347060651594747292629717348184953380605444846284422131791634364047919537752 : Int) * 12366191357295717984621600473080671880328212665235622493988195619161036354253301689279234650323831612871756043027805356639572315882213007258183270400000000000 - (247330370738618402048746618080384989129421131980583590012064794880398223346843482919571051045348906743861511046681323934740030787377776153248036039 : Int) * 394278377775735196808549801516997449500937371879258481293614669177234655892437873696783614647644354339016648530507572342108208447265625) * (952196734511770284815863236427211734785272375223142932037091062675399799277504230074501068074935034191125215313141012461247068322930401558880111820800000000000 : Int) = (272820688784021601725932575096011819967347089799581422629463618071673210360855790125291876440761473707362727951919538569771586430549359622837246179219442163749 : Int) * 394278377775735196808549801516997449500937371879258481293614669177234655892437873696783614647644354339016648530507572342108208447265625 * 12366191357295717984621600473080671880328212665235622493988195619161036354253301689279234650323831612871756043027805356639572315882213007258183270400000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogP6) / ((1 : Rat) - (q11EdgeS004G002082E0LogY ^ 2))))) = N3.frac (272820688784021601725932575096011819967347089799581422629463618071673210360855790125291876440761473707362727951919538569771586430549359622837246179219442163749) (952196734511770284815863236427211734785272375223142932037091062675399799277504230074501068074935034191125215313141012461247068322930401558880111820800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G002082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (952196734511770284815863236427211734785272375223142932037091062675399799277504230074501068074935034191125215313141012461247068322930401558880111820800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (9298796235466506687654914418234489597512425539288505195674717408939451164819377246821299492919287443272707180792392699816865901591117202723438592000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((272820688784021601725932575096011819967347089799581422629463618071673210360855790125291876440761473707362727951919538569771586430549359622837246179219442163749 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 952196734511770284815863236427211734785272375223142932037091062675399799277504230074501068074935034191125215313141012461247068322930401558880111820800000000000) * (9298796235466506687654914418234489597512425539288505195674717408939451164819377246821299492919287443272707180792392699816865901591117202723438592000000000000000000000 : Int) = (15555133325336545814900955541071206171956701127939976320158563047484741965480040430028893410548883633038669262880456289426788060065368347304519131510255659831638969853 : Int) * 952196734511770284815863236427211734785272375223142932037091062675399799277504230074501068074935034191125215313141012461247068322930401558880111820800000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogP6) / ((1 : Rat) - (q11EdgeS004G002082E0LogY ^ 2))))) + ((q11EdgeS004G002082E0LogK : Rat) * L2.lo)) = N3.frac (15555133325336545814900955541071206171956701127939976320158563047484741965480040430028893410548883633038669262880456289426788060065368347304519131510255659831638969853) (9298796235466506687654914418234489597512425539288505195674717408939451164819377246821299492919287443272707180792392699816865901591117202723438592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (394278377775735196808549801516997449500937371879258481293614669177234655892437873696783614647644354339016648530507572342108208447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (12366191357295717984621600473080671880328212665235622493988195619161036354253301689279234650323831612871756043027805356639572315882213007258183270400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (190439346902354056963172647285442346957054475044628586407418212535079959855500846014900213614987006838225043062628202492249413664586080311776022364160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((112967514701765553977216688873739700396648716279381815693947347060651594747292629717348184953380605444846284422131791634364047919537752 : Int) * 12366191357295717984621600473080671880328212665235622493988195619161036354253301689279234650323831612871756043027805356639572315882213007258183270400000000000 + (247330370738618402048746618080384989129421131980583590012064794880398223346843482919571051045348906743861511046681323934740030787377776153248036039 : Int) * 394278377775735196808549801516997449500937371879258481293614669177234655892437873696783614647644354339016648530507572342108208447265625) * (190439346902354056963172647285442346957054475044628586407418212535079959855500846014900213614987006838225043062628202492249413664586080311776022364160000000000 : Int) = (54564137764422095763935961802303759830345275625102455390894698186706237754487423304141154562075083113669291918094842254192102063299864872818684741363927942751 : Int) * 394278377775735196808549801516997449500937371879258481293614669177234655892437873696783614647644354339016648530507572342108208447265625 * 12366191357295717984621600473080671880328212665235622493988195619161036354253301689279234650323831612871756043027805356639572315882213007258183270400000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogP6) / ((1 : Rat) - (q11EdgeS004G002082E0LogY ^ 2))))) = N3.frac (54564137764422095763935961802303759830345275625102455390894698186706237754487423304141154562075083113669291918094842254192102063299864872818684741363927942751) (190439346902354056963172647285442346957054475044628586407418212535079959855500846014900213614987006838225043062628202492249413664586080311776022364160000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (190439346902354056963172647285442346957054475044628586407418212535079959855500846014900213614987006838225043062628202492249413664586080311776022364160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1464308694734 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (190439346902354056963172647285442346957054475044628586407418212535079959855500846014900213614987006838225043062628202492249413664586080311776022364160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((54564137764422095763935961802303759830345275625102455390894698186706237754487423304141154562075083113669291918094842254192102063299864872818684741363927942751 : Int) * 1464308694734 + (1 : Int) * 190439346902354056963172647285442346957054475044628586407418212535079959855500846014900213614987006838225043062628202492249413664586080311776022364160000000000) * (190439346902354056963172647285442346957054475044628586407418212535079959855500846014900213614987006838225043062628202492249413664586080311776022364160000000000 : Int) = (54564137764552149862219485582859191124095250299052300193472536668975936527818015207483938641018273967708354886311810871323984801078274514723899983603927942751 : Int) * 190439346902354056963172647285442346957054475044628586407418212535079959855500846014900213614987006838225043062628202492249413664586080311776022364160000000000 * 1464308694734 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogP6) / ((1 : Rat) - (q11EdgeS004G002082E0LogY ^ 2))))) + ((q11EdgeS004G002082E0LogUp - q11EdgeS004G002082E0LogDown) / q11EdgeS004G002082E0LogDown)) = N3.frac (54564137764552149862219485582859191124095250299052300193472536668975936527818015207483938641018273967708354886311810871323984801078274514723899983603927942751) (190439346902354056963172647285442346957054475044628586407418212535079959855500846014900213614987006838225043062628202492249413664586080311776022364160000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G002082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (190439346902354056963172647285442346957054475044628586407418212535079959855500846014900213614987006838225043062628202492249413664586080311776022364160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (9298796235466506687654914418234489597512425539288505195674717408939451164819377246821299492919287443272707180792392699816865901591117202723438592000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((54564137764552149862219485582859191124095250299052300193472536668975936527818015207483938641018273967708354886311810871323984801078274514723899983603927942751 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 190439346902354056963172647285442346957054475044628586407418212535079959855500846014900213614987006838225043062628202492249413664586080311776022364160000000000) * (9298796235466506687654914418234489597512425539288505195674717408939451164819377246821299492919287443272707180792392699816865901591117202723438592000000000000000000000 : Int) = (15555133325714857803055928649345695197569600426460821064372133457871975931713521563207395523467681529438357237644024510669274271056269665426635809981408573436363190787 : Int) * 190439346902354056963172647285442346957054475044628586407418212535079959855500846014900213614987006838225043062628202492249413664586080311776022364160000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogP6) / ((1 : Rat) - (q11EdgeS004G002082E0LogY ^ 2))))) + ((q11EdgeS004G002082E0LogUp - q11EdgeS004G002082E0LogDown) / q11EdgeS004G002082E0LogDown)) + ((q11EdgeS004G002082E0LogK : Rat) * L2.hi)) = N3.frac (15555133325714857803055928649345695197569600426460821064372133457871975931713521563207395523467681529438357237644024510669274271056269665426635809981408573436363190787) (9298796235466506687654914418234489597512425539288505195674717408939451164819377246821299492919287443272707180792392699816865901591117202723438592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (9298796235466506687654914418234489597512425539288505195674717408939451164819377246821299492919287443272707180792392699816865901591117202723438592000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1839275700824 : Int) * 9298796235466506687654914418234489597512425539288505195674717408939451164819377246821299492919287443272707180792392699816865901591117202723438592000000000000000000000 ≤ (15555133325336545814900955541071206171956701127939976320158563047484741965480040430028893410548883633038669262880456289426788060065368347304519131510255659831638969853 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6257259447374437515025621619206049349437057298455062899809377233213635436874373415085055089840250278923194681777230297603702777543734495847213971402301849027821436928 rfl
  have hInt114 : (15555133325336545814900955541071206171956701127939976320158563047484741965480040430028893410548883633038669262880456289426788060065368347304519131510255659831638969853 : Int) * 1099511627776 < ((1839275700824 : Int)+1) * 9298796235466506687654914418234489597512425539288505195674717408939451164819377246821299492919287443272707180792392699816865901591117202723438592000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3041536788092069172629292799028440248075368240833442295865340175725815727945003831736244403079037164349512499015162402213163124047382706876224620597698150972178563071 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogP6) / ((1 : Rat) - (q11EdgeS004G002082E0LogY ^ 2))))) + ((q11EdgeS004G002082E0LogK : Rat) * L2.lo))) = N3.frac (1839275700824) 1099511627776 := root129_rdn_cert (1839275700824 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (9298796235466506687654914418234489597512425539288505195674717408939451164819377246821299492919287443272707180792392699816865901591117202723438592000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1839275700870 : Int)-1) * 9298796235466506687654914418234489597512425539288505195674717408939451164819377246821299492919287443272707180792392699816865901591117202723438592000000000000000000000 < (15555133325714857803055928649345695197569600426460821064372133457871975931713521563207395523467681529438357237644024510669274271056269665426635809981408573436363190787 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3769858754830949798944195964941081240800461807309488008103050534469793432082296252929411488057850362435075226470473861685227419775977065708232428337725851743616499711 rfl
  have hInt118 : (15555133325714857803055928649345695197569600426460821064372133457871975931713521563207395523467681529438357237644024510669274271056269665426635809981408573436363190787 : Int) * 1099511627776 ≤ (1839275700870 : Int) * 9298796235466506687654914418234489597512425539288505195674717408939451164819377246821299492919287443272707180792392699816865901591117202723438592000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5528937480635556888710718453293408356711963731979017187571666874469657732737080993891888004861437080837631954321918838131638481815140137015206163662274148256383500288 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogP6) / ((1 : Rat) - (q11EdgeS004G002082E0LogY ^ 2))))) + ((q11EdgeS004G002082E0LogUp - q11EdgeS004G002082E0LogDown) / q11EdgeS004G002082E0LogDown)) + ((q11EdgeS004G002082E0LogK : Rat) * L2.hi))) = N3.frac (1839275700870) 1099511627776 := root129_rup_cert (1839275700870 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G002082E0LogPositive.lo = N3.frac (229909462603) (137438953472) := rfl
  have hBridge121 : q11EdgeS004G002082E0LogPositive.hi = N3.frac (919637850435) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1839275700824 : Int) * 137438953472 = (229909462603 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogP6) / ((1 : Rat) - (q11EdgeS004G002082E0LogY ^ 2))))) + ((q11EdgeS004G002082E0LogK : Rat) * L2.lo))) = q11EdgeS004G002082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1839275700870 : Int) * 549755813888 = (919637850435 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G002082E0LogY * q11EdgeS004G002082E0LogP6) / ((1 : Rat) - (q11EdgeS004G002082E0LogY ^ 2))))) + ((q11EdgeS004G002082E0LogUp - q11EdgeS004G002082E0LogDown) / q11EdgeS004G002082E0LogDown)) + ((q11EdgeS004G002082E0LogK : Rat) * L2.hi))) = q11EdgeS004G002082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G002082E0LogValue : QI := ⟨((229909462603 : Rat) / 137438953472), ((919637850435 : Rat) / 549755813888)⟩
theorem q11EdgeS004G002082E0LogValue_exact : logI q11EdgeS004G002082E0LogArgument = q11EdgeS004G002082E0LogValue := by
  refine q11LogI082_exact q11EdgeS004G002082E0LogArgument q11EdgeS004G002082E0LogK q11EdgeS004G002082E0LogPositive q11EdgeS004G002082E0LogValue q11EdgeS004G002082E0LogK_exact q11EdgeS004G002082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082E0LogArgument = N3.frac (244513384957585011410549349932014572991121) (45899698416464698554626229918678025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (45899698416464698554626229918678025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45899698416464698554626229918678024999999 rfl
  have hInt7 : (0 : Int) * 45899698416464698554626229918678025000000 < (244513384957585011410549349932014572991121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 244513384957585011410549349932014572991120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G002082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G002082E0LogPositive.lo = N3.frac (229909462603) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G002082E0LogPositive.hi = N3.frac (919637850435) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G002082E0LogValue.lo = N3.frac (229909462603) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G002082E0LogValue.hi = N3.frac (919637850435) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (229909462603 : Int) * 137438953472 = (229909462603 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G002082E0LogPositive.lo = q11EdgeS004G002082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (919637850435 : Int) * 549755813888 = (919637850435 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G002082E0LogPositive.hi = q11EdgeS004G002082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G002082E0AtanMagnitude : Rat := ((479140829217281246761 : Rat) / 122218864070000000000)
def q11EdgeS004G002082E0AtanReduced : Rat := ((122218864070000000000 : Rat) / 479140829217281246761)
def q11EdgeS004G002082E0AtanRatio : Rat := ((9734627062718753239 : Rat) / 2038782180939124987044)
def q11EdgeS004G002082E0AtanDown : Rat := ((2624933587 : Rat) / 549755813888)
def q11EdgeS004G002082E0AtanUp : Rat := ((5249867175 : Rat) / 1099511627776)
def q11EdgeS004G002082E0AtanIndex : Nat := 1
theorem q11EdgeS004G002082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G002082E0AtanArgument = q11EdgeS004G002082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS004G002082E0AtanArgument = N3.frac (479140829217281246761) (122218864070000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt5 : (0 : Int) * 122218864070000000000 ≤ (479140829217281246761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 479140829217281246761 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G002082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G002082E0AtanMagnitude = N3.frac (479140829217281246761) (122218864070000000000) := rfl
  have hInt8 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (479140829217281246761 : Int) * 122218864070000000000 = (479140829217281246761 : Int) * 122218864070000000000 := rfl
  have hBridge11 : q11EdgeS004G002082E0AtanArgument = q11EdgeS004G002082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G002082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS004G002082E0AtanMagnitude = q11EdgeS004G002082E0AtanReduced := by
  have hBridge1 : q11EdgeS004G002082E0AtanMagnitude = N3.frac (479140829217281246761) (122218864070000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt5 : (1 : Int) * 122218864070000000000 < (479140829217281246761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 356921965147281246760 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G002082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (479140829217281246761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (479140829217281246761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 122218864070000000000 * (479140829217281246761 : Int) = (122218864070000000000 : Int) * 1 * (479140829217281246761 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G002082E0AtanMagnitude) = N3.frac (122218864070000000000) (479140829217281246761) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G002082E0AtanReduced = N3.frac (122218864070000000000) (479140829217281246761) := rfl
  have hInt14 : (479140829217281246761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (479140829217281246761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (122218864070000000000 : Int) * 479140829217281246761 = (122218864070000000000 : Int) * 479140829217281246761 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G002082E0AtanMagnitude) = q11EdgeS004G002082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G002082E0AtanIndex_exact : atIdx q11EdgeS004G002082E0AtanReduced = q11EdgeS004G002082E0AtanIndex := by
  have hBridge1 : q11EdgeS004G002082E0AtanReduced = N3.frac (122218864070000000000) (479140829217281246761) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (479140829217281246761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 479140829217281246760 rfl
  have hInt12 : (1 : Int) * 479140829217281246761 ≤ (122218864070000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 498610083342718753239 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G002082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (479140829217281246761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 479140829217281246760 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (122218864070000000000 : Int) * 8 < (3 : Int) * 479140829217281246761 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 459671575091843740282 rfl
  have hBridge25 : q11EdgeS004G002082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G002082E0AtanIndex]
theorem q11EdgeS004G002082E0AtanRatio_exact : (q11EdgeS004G002082E0AtanReduced - (q11EdgeS004G002082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS004G002082E0AtanReduced * ((q11EdgeS004G002082E0AtanIndex : Rat) / 4)) = q11EdgeS004G002082E0AtanRatio := by
  have hBridge1 : q11EdgeS004G002082E0AtanReduced = N3.frac (122218864070000000000) (479140829217281246761) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G002082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G002082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G002082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G002082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (479140829217281246761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1916563316869124987044 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((122218864070000000000 : Int) * 4 - (1 : Int) * 479140829217281246761) * (1916563316869124987044 : Int) = (9734627062718753239 : Int) * 479140829217281246761 * 4 := rfl
  have hBridge16 : (q11EdgeS004G002082E0AtanReduced - ((q11EdgeS004G002082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (9734627062718753239) (1916563316869124987044) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (479140829217281246761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (479140829217281246761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (122218864070000000000 : Int) * (1 : Int) * (479140829217281246761 : Int) = (30554716017500000000 : Int) * 479140829217281246761 * 4 := rfl
  have hBridge22 : (q11EdgeS004G002082E0AtanReduced * ((q11EdgeS004G002082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (30554716017500000000) (479140829217281246761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (479140829217281246761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (479140829217281246761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 479140829217281246761 + (30554716017500000000 : Int) * 1) * (479140829217281246761 : Int) = (509695545234781246761 : Int) * 1 * 479140829217281246761 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G002082E0AtanReduced * ((q11EdgeS004G002082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (509695545234781246761) (479140829217281246761) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1916563316869124987044 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (479140829217281246761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2038782180939124987044 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (509695545234781246761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (9734627062718753239 : Int) * 479140829217281246761 * (2038782180939124987044 : Int) = (9734627062718753239 : Int) * 1916563316869124987044 * (509695545234781246761 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G002082E0AtanReduced - ((q11EdgeS004G002082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G002082E0AtanReduced * ((q11EdgeS004G002082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (9734627062718753239) (2038782180939124987044) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G002082E0AtanRatio = N3.frac (9734627062718753239) (2038782180939124987044) := rfl
  have hInt35 : (2038782180939124987044 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2038782180939124987044 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (9734627062718753239 : Int) * 2038782180939124987044 = (9734627062718753239 : Int) * 2038782180939124987044 := rfl
  have hBridge38 : ((q11EdgeS004G002082E0AtanReduced - ((q11EdgeS004G002082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G002082E0AtanReduced * ((q11EdgeS004G002082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G002082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G002082E0AtanDown_exact : rdn q11EdgeS004G002082E0AtanRatio = q11EdgeS004G002082E0AtanDown := by
  have hBridge1 : q11EdgeS004G002082E0AtanRatio = N3.frac (9734627062718753239) (2038782180939124987044) := rfl
  have hInt2 : 0 < (2038782180939124987044 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (5249867174 : Int) * 2038782180939124987044 ≤ (9734627062718753239 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 873757256128691472808 rfl
  have hInt4 : (9734627062718753239 : Int) * 1099511627776 < ((5249867174 : Int)+1) * 2038782180939124987044 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1165024924810433514235 rfl
  have hBridge5 : (rdn q11EdgeS004G002082E0AtanRatio) = N3.frac (5249867174) 1099511627776 := root129_rdn_cert (5249867174 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G002082E0AtanDown = N3.frac (2624933587) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5249867174 : Int) * 549755813888 = (2624933587 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G002082E0AtanRatio) = q11EdgeS004G002082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G002082E0AtanUp_exact : rup q11EdgeS004G002082E0AtanRatio = q11EdgeS004G002082E0AtanUp := by
  have hBridge1 : q11EdgeS004G002082E0AtanRatio = N3.frac (9734627062718753239) (2038782180939124987044) := rfl
  have hInt2 : 0 < (2038782180939124987044 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((5249867175 : Int)-1) * 2038782180939124987044 < (9734627062718753239 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 873757256128691472807 rfl
  have hInt4 : (9734627062718753239 : Int) * 1099511627776 ≤ (5249867175 : Int) * 2038782180939124987044 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1165024924810433514236 rfl
  have hBridge5 : (rup q11EdgeS004G002082E0AtanRatio) = N3.frac (5249867175) 1099511627776 := root129_rup_cert (5249867175 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G002082E0AtanUp = N3.frac (5249867175) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5249867175 : Int) * 1099511627776 = (5249867175 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G002082E0AtanRatio) = q11EdgeS004G002082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G002082E0AtanH0 : Rat := ((8737722493615358408480753010911383673167439057186905908016573808117990722119359021442972480996124201117053022503311349997 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G002082E0AtanH1 : Rat := ((9636840939575507228298567892324696229961511175070136897766363968377646076562221032358983249635227 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G002082E0AtanH2 : Rat := ((19131329333557422569158866122086295705068333588649379345480743850724145437 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G002082E0AtanH3 : Rat := ((9042881034691328021083581349415467751252535500335 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G002082E0AtanH4 : Rat := ((3324483991453204784262863 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G002082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G002082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G002082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G002082E0AtanP1 : Rat := ((6890276336160686569 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G002082E0AtanP2 : Rat := ((47475907988655934623813282541456991761 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G002082E0AtanP3 : Rat := ((327122125351978083549280535834071911360779591963136358009 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G002082E0AtanP4 : Rat := ((2253961839347324391837035841491634945093127749751170025728413130871621881121 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G002082E0AtanP5 : Rat := ((15530419924264084336611970382867964100625156111862934800175202273646347733242140352198659363849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G002082E0AtanP6 : Rat := ((107008884894795262412024953505384811460187705495219575619862720071429680071418790963380734965064832756840618444081 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G002082E0AtanH6_exact : hsum (-q11EdgeS004G002082E0AtanDown ^ 2) 6 0 = q11EdgeS004G002082E0AtanH6 := by
  have hBridge1 : q11EdgeS004G002082E0AtanDown = N3.frac (2624933587) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2624933587 : Int) * (2624933587 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6890276336160686569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G002082E0AtanDown * q11EdgeS004G002082E0AtanDown) = N3.frac (6890276336160686569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082E0AtanDown ^ 2) = (q11EdgeS004G002082E0AtanDown * q11EdgeS004G002082E0AtanDown) := pow_two q11EdgeS004G002082E0AtanDown
  have hBridge8 : (q11EdgeS004G002082E0AtanDown ^ 2) = N3.frac (6890276336160686569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082E0AtanDown ^ 2)) = N3.frac (-6890276336160686569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6890276336160686569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G002082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G002082E0AtanH5_exact : hsum (-q11EdgeS004G002082E0AtanDown ^ 2) 5 1 = q11EdgeS004G002082E0AtanH5 := by
  have hBridge1 : q11EdgeS004G002082E0AtanDown = N3.frac (2624933587) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2624933587 : Int) * (2624933587 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6890276336160686569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G002082E0AtanDown * q11EdgeS004G002082E0AtanDown) = N3.frac (6890276336160686569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082E0AtanDown ^ 2) = (q11EdgeS004G002082E0AtanDown * q11EdgeS004G002082E0AtanDown) := pow_two q11EdgeS004G002082E0AtanDown
  have hBridge8 : (q11EdgeS004G002082E0AtanDown ^ 2) = N3.frac (6890276336160686569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082E0AtanDown ^ 2)) = N3.frac (-6890276336160686569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6890276336160686569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6890276336160686569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G002082E0AtanDown ^ 2)) * q11EdgeS004G002082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G002082E0AtanDown ^ 2)) * q11EdgeS004G002082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G002082E0AtanDown ^ 2)) * q11EdgeS004G002082E0AtanH6)) = q11EdgeS004G002082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082E0AtanDown ^ 2) 5 0 q11EdgeS004G002082E0AtanH6 q11EdgeS004G002082E0AtanH5 q11EdgeS004G002082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8dc81b99f6ae04dd : q11EdgeS004G002082E0AtanH4 = N3.frac (3324483991453204784262863) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G002082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082E0AtanH4_exact : hsum (-q11EdgeS004G002082E0AtanDown ^ 2) 4 2 = q11EdgeS004G002082E0AtanH4 := by
  have hBridge1 : q11EdgeS004G002082E0AtanDown = N3.frac (2624933587) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2624933587 : Int) * (2624933587 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6890276336160686569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G002082E0AtanDown * q11EdgeS004G002082E0AtanDown) = N3.frac (6890276336160686569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082E0AtanDown ^ 2) = (q11EdgeS004G002082E0AtanDown * q11EdgeS004G002082E0AtanDown) := pow_two q11EdgeS004G002082E0AtanDown
  have hBridge8 : (q11EdgeS004G002082E0AtanDown ^ 2) = N3.frac (6890276336160686569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082E0AtanDown ^ 2)) = N3.frac (-6890276336160686569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6890276336160686569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082E0AtanH4 = N3.frac (3324483991453204784262863) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8dc81b99f6ae04dd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6890276336160686569 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-6890276336160686569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G002082E0AtanDown ^ 2)) * q11EdgeS004G002082E0AtanH5) = N3.frac (-6890276336160686569) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-6890276336160686569 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324483991453204784262863 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G002082E0AtanDown ^ 2)) * q11EdgeS004G002082E0AtanH5)) = N3.frac (3324483991453204784262863) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324483991453204784262863 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324483991453204784262863 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G002082E0AtanDown ^ 2)) * q11EdgeS004G002082E0AtanH5)) = q11EdgeS004G002082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082E0AtanDown ^ 2) 4 1 q11EdgeS004G002082E0AtanH5 q11EdgeS004G002082E0AtanH4 q11EdgeS004G002082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d29ccbe5c8e2fb5f : q11EdgeS004G002082E0AtanH3 = N3.frac (9042881034691328021083581349415467751252535500335) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G002082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082E0AtanH3_exact : hsum (-q11EdgeS004G002082E0AtanDown ^ 2) 3 3 = q11EdgeS004G002082E0AtanH3 := by
  have hBridge1 : q11EdgeS004G002082E0AtanDown = N3.frac (2624933587) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2624933587 : Int) * (2624933587 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6890276336160686569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G002082E0AtanDown * q11EdgeS004G002082E0AtanDown) = N3.frac (6890276336160686569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082E0AtanDown ^ 2) = (q11EdgeS004G002082E0AtanDown * q11EdgeS004G002082E0AtanDown) := pow_two q11EdgeS004G002082E0AtanDown
  have hBridge8 : (q11EdgeS004G002082E0AtanDown ^ 2) = N3.frac (6890276336160686569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082E0AtanDown ^ 2)) = N3.frac (-6890276336160686569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6890276336160686569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082E0AtanH3 = N3.frac (9042881034691328021083581349415467751252535500335) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d29ccbe5c8e2fb5f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082E0AtanH4 = N3.frac (3324483991453204784262863) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8dc81b99f6ae04dd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6890276336160686569 : Int) * (3324483991453204784262863 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-22906613376255043102650430933347552649587047 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082E0AtanDown ^ 2)) * q11EdgeS004G002082E0AtanH4) = N3.frac (-22906613376255043102650430933347552649587047) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-22906613376255043102650430933347552649587047 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042881034691328021083581349415467751252535500335 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G002082E0AtanDown ^ 2)) * q11EdgeS004G002082E0AtanH4)) = N3.frac (9042881034691328021083581349415467751252535500335) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042881034691328021083581349415467751252535500335 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042881034691328021083581349415467751252535500335 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G002082E0AtanDown ^ 2)) * q11EdgeS004G002082E0AtanH4)) = q11EdgeS004G002082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082E0AtanDown ^ 2) 3 2 q11EdgeS004G002082E0AtanH4 q11EdgeS004G002082E0AtanH3 q11EdgeS004G002082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_034a60850b008bca : q11EdgeS004G002082E0AtanH2 = N3.frac (19131329333557422569158866122086295705068333588649379345480743850724145437) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G002082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082E0AtanH2_exact : hsum (-q11EdgeS004G002082E0AtanDown ^ 2) 2 4 = q11EdgeS004G002082E0AtanH2 := by
  have hBridge1 : q11EdgeS004G002082E0AtanDown = N3.frac (2624933587) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2624933587 : Int) * (2624933587 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6890276336160686569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G002082E0AtanDown * q11EdgeS004G002082E0AtanDown) = N3.frac (6890276336160686569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082E0AtanDown ^ 2) = (q11EdgeS004G002082E0AtanDown * q11EdgeS004G002082E0AtanDown) := pow_two q11EdgeS004G002082E0AtanDown
  have hBridge8 : (q11EdgeS004G002082E0AtanDown ^ 2) = N3.frac (6890276336160686569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082E0AtanDown ^ 2)) = N3.frac (-6890276336160686569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6890276336160686569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082E0AtanH2 = N3.frac (19131329333557422569158866122086295705068333588649379345480743850724145437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_034a60850b008bca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082E0AtanH3 = N3.frac (9042881034691328021083581349415467751252535500335) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d29ccbe5c8e2fb5f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6890276336160686569 : Int) * (9042881034691328021083581349415467751252535500335 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-62307949204049922055425629123769825228096441386437085954659529500615 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082E0AtanDown ^ 2)) * q11EdgeS004G002082E0AtanH3) = N3.frac (-62307949204049922055425629123769825228096441386437085954659529500615) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-62307949204049922055425629123769825228096441386437085954659529500615 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19131329333557422569158866122086295705068333588649379345480743850724145437 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G002082E0AtanDown ^ 2)) * q11EdgeS004G002082E0AtanH3)) = N3.frac (19131329333557422569158866122086295705068333588649379345480743850724145437) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19131329333557422569158866122086295705068333588649379345480743850724145437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19131329333557422569158866122086295705068333588649379345480743850724145437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G002082E0AtanDown ^ 2)) * q11EdgeS004G002082E0AtanH3)) = q11EdgeS004G002082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082E0AtanDown ^ 2) 2 3 q11EdgeS004G002082E0AtanH3 q11EdgeS004G002082E0AtanH2 q11EdgeS004G002082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c4044c7bb97b27d8 : q11EdgeS004G002082E0AtanH1 = N3.frac (9636840939575507228298567892324696229961511175070136897766363968377646076562221032358983249635227) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G002082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082E0AtanH1_exact : hsum (-q11EdgeS004G002082E0AtanDown ^ 2) 1 5 = q11EdgeS004G002082E0AtanH1 := by
  have hBridge1 : q11EdgeS004G002082E0AtanDown = N3.frac (2624933587) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2624933587 : Int) * (2624933587 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6890276336160686569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G002082E0AtanDown * q11EdgeS004G002082E0AtanDown) = N3.frac (6890276336160686569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082E0AtanDown ^ 2) = (q11EdgeS004G002082E0AtanDown * q11EdgeS004G002082E0AtanDown) := pow_two q11EdgeS004G002082E0AtanDown
  have hBridge8 : (q11EdgeS004G002082E0AtanDown ^ 2) = N3.frac (6890276336160686569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082E0AtanDown ^ 2)) = N3.frac (-6890276336160686569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6890276336160686569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082E0AtanH1 = N3.frac (9636840939575507228298567892324696229961511175070136897766363968377646076562221032358983249635227) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c4044c7bb97b27d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082E0AtanH2 = N3.frac (19131329333557422569158866122086295705068333588649379345480743850724145437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_034a60850b008bca
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6890276336160686569 : Int) * (19131329333557422569158866122086295705068333588649379345480743850724145437 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-131820145786307507096446057462724593659619156167591643140160664009326862153324189927728535653 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082E0AtanDown ^ 2)) * q11EdgeS004G002082E0AtanH2) = N3.frac (-131820145786307507096446057462724593659619156167591643140160664009326862153324189927728535653) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-131820145786307507096446057462724593659619156167591643140160664009326862153324189927728535653 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636840939575507228298567892324696229961511175070136897766363968377646076562221032358983249635227 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G002082E0AtanDown ^ 2)) * q11EdgeS004G002082E0AtanH2)) = N3.frac (9636840939575507228298567892324696229961511175070136897766363968377646076562221032358983249635227) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636840939575507228298567892324696229961511175070136897766363968377646076562221032358983249635227 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636840939575507228298567892324696229961511175070136897766363968377646076562221032358983249635227 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G002082E0AtanDown ^ 2)) * q11EdgeS004G002082E0AtanH2)) = q11EdgeS004G002082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082E0AtanDown ^ 2) 1 4 q11EdgeS004G002082E0AtanH2 q11EdgeS004G002082E0AtanH1 q11EdgeS004G002082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_873013da25a45893 : q11EdgeS004G002082E0AtanH0 = N3.frac (8737722493615358408480753010911383673167439057186905908016573808117990722119359021442972480996124201117053022503311349997) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G002082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082E0AtanH0_exact : hsum (-q11EdgeS004G002082E0AtanDown ^ 2) 0 6 = q11EdgeS004G002082E0AtanH0 := by
  have hBridge1 : q11EdgeS004G002082E0AtanDown = N3.frac (2624933587) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2624933587 : Int) * (2624933587 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6890276336160686569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G002082E0AtanDown * q11EdgeS004G002082E0AtanDown) = N3.frac (6890276336160686569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082E0AtanDown ^ 2) = (q11EdgeS004G002082E0AtanDown * q11EdgeS004G002082E0AtanDown) := pow_two q11EdgeS004G002082E0AtanDown
  have hBridge8 : (q11EdgeS004G002082E0AtanDown ^ 2) = N3.frac (6890276336160686569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082E0AtanDown ^ 2)) = N3.frac (-6890276336160686569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6890276336160686569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082E0AtanH0 = N3.frac (8737722493615358408480753010911383673167439057186905908016573808117990722119359021442972480996124201117053022503311349997) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_873013da25a45893
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082E0AtanH1 = N3.frac (9636840939575507228298567892324696229961511175070136897766363968377646076562221032358983249635227) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c4044c7bb97b27d8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6890276336160686569 : Int) * (9636840939575507228298567892324696229961511175070136897766363968377646076562221032358983249635227 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-66400497081301634246921696464124247043923431511545067639737207540537927862403744255203687154691388224800627128166163 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082E0AtanDown ^ 2)) * q11EdgeS004G002082E0AtanH1) = N3.frac (-66400497081301634246921696464124247043923431511545067639737207540537927862403744255203687154691388224800627128166163) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-66400497081301634246921696464124247043923431511545067639737207540537927862403744255203687154691388224800627128166163 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737722493615358408480753010911383673167439057186905908016573808117990722119359021442972480996124201117053022503311349997 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G002082E0AtanDown ^ 2)) * q11EdgeS004G002082E0AtanH1)) = N3.frac (8737722493615358408480753010911383673167439057186905908016573808117990722119359021442972480996124201117053022503311349997) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737722493615358408480753010911383673167439057186905908016573808117990722119359021442972480996124201117053022503311349997 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737722493615358408480753010911383673167439057186905908016573808117990722119359021442972480996124201117053022503311349997 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G002082E0AtanDown ^ 2)) * q11EdgeS004G002082E0AtanH1)) = q11EdgeS004G002082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082E0AtanDown ^ 2) 0 5 q11EdgeS004G002082E0AtanH1 q11EdgeS004G002082E0AtanH0 q11EdgeS004G002082E0AtanH1_exact hBridge33
theorem q11EdgeS004G002082E0AtanP0_exact : (q11EdgeS004G002082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G002082E0AtanP0 := by
  have hBridge1 : q11EdgeS004G002082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G002082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_98bc08e9cbbfa1ae : q11EdgeS004G002082E0AtanP1 = N3.frac (6890276336160686569) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G002082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082E0AtanP1_exact : (q11EdgeS004G002082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G002082E0AtanP1 := by
  have hBridge1 : q11EdgeS004G002082E0AtanP1 = N3.frac (6890276336160686569) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_98bc08e9cbbfa1ae
  have hBridge2 : q11EdgeS004G002082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G002082E0AtanDown = N3.frac (2624933587) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2624933587 : Int) * (2624933587 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6890276336160686569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G002082E0AtanDown * q11EdgeS004G002082E0AtanDown) = N3.frac (6890276336160686569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082E0AtanDown ^ 2) = (q11EdgeS004G002082E0AtanDown * q11EdgeS004G002082E0AtanDown) := pow_two q11EdgeS004G002082E0AtanDown
  have hBridge10 : (q11EdgeS004G002082E0AtanDown ^ 2) = N3.frac (6890276336160686569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6890276336160686569 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6890276336160686569 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082E0AtanP0 * (q11EdgeS004G002082E0AtanDown ^ 2)) = N3.frac (6890276336160686569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6890276336160686569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (6890276336160686569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082E0AtanP0 * (q11EdgeS004G002082E0AtanDown ^ 2)) = q11EdgeS004G002082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082E0AtanDown ^ 2) 0 q11EdgeS004G002082E0AtanP0 q11EdgeS004G002082E0AtanP1 q11EdgeS004G002082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_917de66a68548d22 : q11EdgeS004G002082E0AtanP2 = N3.frac (47475907988655934623813282541456991761) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G002082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082E0AtanP2_exact : (q11EdgeS004G002082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G002082E0AtanP2 := by
  have hBridge1 : q11EdgeS004G002082E0AtanP2 = N3.frac (47475907988655934623813282541456991761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_917de66a68548d22
  have hBridge2 : q11EdgeS004G002082E0AtanP1 = N3.frac (6890276336160686569) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_98bc08e9cbbfa1ae
  have hBridge3 : q11EdgeS004G002082E0AtanDown = N3.frac (2624933587) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2624933587 : Int) * (2624933587 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6890276336160686569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G002082E0AtanDown * q11EdgeS004G002082E0AtanDown) = N3.frac (6890276336160686569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082E0AtanDown ^ 2) = (q11EdgeS004G002082E0AtanDown * q11EdgeS004G002082E0AtanDown) := pow_two q11EdgeS004G002082E0AtanDown
  have hBridge10 : (q11EdgeS004G002082E0AtanDown ^ 2) = N3.frac (6890276336160686569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6890276336160686569 : Int) * (6890276336160686569 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (47475907988655934623813282541456991761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082E0AtanP1 * (q11EdgeS004G002082E0AtanDown ^ 2)) = N3.frac (47475907988655934623813282541456991761) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47475907988655934623813282541456991761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (47475907988655934623813282541456991761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082E0AtanP1 * (q11EdgeS004G002082E0AtanDown ^ 2)) = q11EdgeS004G002082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082E0AtanDown ^ 2) 1 q11EdgeS004G002082E0AtanP1 q11EdgeS004G002082E0AtanP2 q11EdgeS004G002082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4bd5f92271310175 : q11EdgeS004G002082E0AtanP3 = N3.frac (327122125351978083549280535834071911360779591963136358009) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G002082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082E0AtanP3_exact : (q11EdgeS004G002082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G002082E0AtanP3 := by
  have hBridge1 : q11EdgeS004G002082E0AtanP3 = N3.frac (327122125351978083549280535834071911360779591963136358009) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4bd5f92271310175
  have hBridge2 : q11EdgeS004G002082E0AtanP2 = N3.frac (47475907988655934623813282541456991761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_917de66a68548d22
  have hBridge3 : q11EdgeS004G002082E0AtanDown = N3.frac (2624933587) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2624933587 : Int) * (2624933587 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6890276336160686569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G002082E0AtanDown * q11EdgeS004G002082E0AtanDown) = N3.frac (6890276336160686569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082E0AtanDown ^ 2) = (q11EdgeS004G002082E0AtanDown * q11EdgeS004G002082E0AtanDown) := pow_two q11EdgeS004G002082E0AtanDown
  have hBridge10 : (q11EdgeS004G002082E0AtanDown ^ 2) = N3.frac (6890276336160686569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47475907988655934623813282541456991761 : Int) * (6890276336160686569 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (327122125351978083549280535834071911360779591963136358009 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082E0AtanP2 * (q11EdgeS004G002082E0AtanDown ^ 2)) = N3.frac (327122125351978083549280535834071911360779591963136358009) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (327122125351978083549280535834071911360779591963136358009 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (327122125351978083549280535834071911360779591963136358009 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082E0AtanP2 * (q11EdgeS004G002082E0AtanDown ^ 2)) = q11EdgeS004G002082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082E0AtanDown ^ 2) 2 q11EdgeS004G002082E0AtanP2 q11EdgeS004G002082E0AtanP3 q11EdgeS004G002082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4d55a271fe327547 : q11EdgeS004G002082E0AtanP4 = N3.frac (2253961839347324391837035841491634945093127749751170025728413130871621881121) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G002082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082E0AtanP4_exact : (q11EdgeS004G002082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G002082E0AtanP4 := by
  have hBridge1 : q11EdgeS004G002082E0AtanP4 = N3.frac (2253961839347324391837035841491634945093127749751170025728413130871621881121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4d55a271fe327547
  have hBridge2 : q11EdgeS004G002082E0AtanP3 = N3.frac (327122125351978083549280535834071911360779591963136358009) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4bd5f92271310175
  have hBridge3 : q11EdgeS004G002082E0AtanDown = N3.frac (2624933587) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2624933587 : Int) * (2624933587 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6890276336160686569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G002082E0AtanDown * q11EdgeS004G002082E0AtanDown) = N3.frac (6890276336160686569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082E0AtanDown ^ 2) = (q11EdgeS004G002082E0AtanDown * q11EdgeS004G002082E0AtanDown) := pow_two q11EdgeS004G002082E0AtanDown
  have hBridge10 : (q11EdgeS004G002082E0AtanDown ^ 2) = N3.frac (6890276336160686569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (327122125351978083549280535834071911360779591963136358009 : Int) * (6890276336160686569 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2253961839347324391837035841491634945093127749751170025728413130871621881121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082E0AtanP3 * (q11EdgeS004G002082E0AtanDown ^ 2)) = N3.frac (2253961839347324391837035841491634945093127749751170025728413130871621881121) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2253961839347324391837035841491634945093127749751170025728413130871621881121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2253961839347324391837035841491634945093127749751170025728413130871621881121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082E0AtanP3 * (q11EdgeS004G002082E0AtanDown ^ 2)) = q11EdgeS004G002082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082E0AtanDown ^ 2) 3 q11EdgeS004G002082E0AtanP3 q11EdgeS004G002082E0AtanP4 q11EdgeS004G002082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f80236d9164a9ba3 : q11EdgeS004G002082E0AtanP5 = N3.frac (15530419924264084336611970382867964100625156111862934800175202273646347733242140352198659363849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G002082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082E0AtanP5_exact : (q11EdgeS004G002082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G002082E0AtanP5 := by
  have hBridge1 : q11EdgeS004G002082E0AtanP5 = N3.frac (15530419924264084336611970382867964100625156111862934800175202273646347733242140352198659363849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f80236d9164a9ba3
  have hBridge2 : q11EdgeS004G002082E0AtanP4 = N3.frac (2253961839347324391837035841491634945093127749751170025728413130871621881121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4d55a271fe327547
  have hBridge3 : q11EdgeS004G002082E0AtanDown = N3.frac (2624933587) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2624933587 : Int) * (2624933587 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6890276336160686569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G002082E0AtanDown * q11EdgeS004G002082E0AtanDown) = N3.frac (6890276336160686569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082E0AtanDown ^ 2) = (q11EdgeS004G002082E0AtanDown * q11EdgeS004G002082E0AtanDown) := pow_two q11EdgeS004G002082E0AtanDown
  have hBridge10 : (q11EdgeS004G002082E0AtanDown ^ 2) = N3.frac (6890276336160686569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2253961839347324391837035841491634945093127749751170025728413130871621881121 : Int) * (6890276336160686569 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (15530419924264084336611970382867964100625156111862934800175202273646347733242140352198659363849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082E0AtanP4 * (q11EdgeS004G002082E0AtanDown ^ 2)) = N3.frac (15530419924264084336611970382867964100625156111862934800175202273646347733242140352198659363849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15530419924264084336611970382867964100625156111862934800175202273646347733242140352198659363849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (15530419924264084336611970382867964100625156111862934800175202273646347733242140352198659363849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082E0AtanP4 * (q11EdgeS004G002082E0AtanDown ^ 2)) = q11EdgeS004G002082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082E0AtanDown ^ 2) 4 q11EdgeS004G002082E0AtanP4 q11EdgeS004G002082E0AtanP5 q11EdgeS004G002082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bed76af4c40e0529 : q11EdgeS004G002082E0AtanP6 = N3.frac (107008884894795262412024953505384811460187705495219575619862720071429680071418790963380734965064832756840618444081) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G002082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082E0AtanP6_exact : (q11EdgeS004G002082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G002082E0AtanP6 := by
  have hBridge1 : q11EdgeS004G002082E0AtanP6 = N3.frac (107008884894795262412024953505384811460187705495219575619862720071429680071418790963380734965064832756840618444081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bed76af4c40e0529
  have hBridge2 : q11EdgeS004G002082E0AtanP5 = N3.frac (15530419924264084336611970382867964100625156111862934800175202273646347733242140352198659363849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f80236d9164a9ba3
  have hBridge3 : q11EdgeS004G002082E0AtanDown = N3.frac (2624933587) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2624933587 : Int) * (2624933587 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (6890276336160686569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G002082E0AtanDown * q11EdgeS004G002082E0AtanDown) = N3.frac (6890276336160686569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082E0AtanDown ^ 2) = (q11EdgeS004G002082E0AtanDown * q11EdgeS004G002082E0AtanDown) := pow_two q11EdgeS004G002082E0AtanDown
  have hBridge10 : (q11EdgeS004G002082E0AtanDown ^ 2) = N3.frac (6890276336160686569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15530419924264084336611970382867964100625156111862934800175202273646347733242140352198659363849 : Int) * (6890276336160686569 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (107008884894795262412024953505384811460187705495219575619862720071429680071418790963380734965064832756840618444081 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082E0AtanP5 * (q11EdgeS004G002082E0AtanDown ^ 2)) = N3.frac (107008884894795262412024953505384811460187705495219575619862720071429680071418790963380734965064832756840618444081) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (107008884894795262412024953505384811460187705495219575619862720071429680071418790963380734965064832756840618444081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (107008884894795262412024953505384811460187705495219575619862720071429680071418790963380734965064832756840618444081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082E0AtanP5 * (q11EdgeS004G002082E0AtanDown ^ 2)) = q11EdgeS004G002082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082E0AtanDown ^ 2) 5 q11EdgeS004G002082E0AtanP5 q11EdgeS004G002082E0AtanP6 q11EdgeS004G002082E0AtanP5_exact hBridge19
def q11EdgeS004G002082E0AtanSeries : QI := ⟨((90115517606131650606440351401386326261126563985888094017073316715402842416214304080997179371630603883088124570604025218546715865229087731796827359487534853 : Rat) / (45045 * 2 ^ 507)), ((90115517623297075832146390229331931589652100587522058907240923666748387117733364116036275421253210595201720597567186943514554905625454402634366529206147323 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G002082E0AtanShifted : QI := ⟨((449537377263463174708741073491699850328839765447400094954426865712636693296319093643102916803819853867031471867238485621400155665475067671376873073452383663685244295095797 : Rat) / (4295825958251953125 * 2 ^ 507)), ((449537377265100197229135704695419191914515961913311517785574713750178279903559906336895929884945021659851555748809413435048039257713208557767725824986141903212214107724299 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G002082E0AtanPositive : QI := ⟨((2377778660144628431917955192260806205659877692131113110862836214798725181300627307116303038340138883550924423987256638128700644270086119494857246340372127645553034883016181 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2377778660146265454447349449925260514929559267618850656973500581449792759939256966225860843099672777254676935927227245676165769725515541106260928152032192497023802518231563 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G002082E0AtanValue : QI := ⟨((1452502110233 : Rat) / 1099511627776), ((1452502110235 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e9b1af2380d8aa04 : q11EdgeS004G002082E0AtanSeries.lo = N3.frac (90115517606131650606440351401386326261126563985888094017073316715402842416214304080997179371630603883088124570604025218546715865229087731796827359487534853) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G002082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a10254e244245ecc : q11EdgeS004G002082E0AtanSeries.hi = N3.frac (90115517623297075832146390229331931589652100587522058907240923666748387117733364116036275421253210595201720597567186943514554905625454402634366529206147323) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G002082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082E0AtanSeries_exact : atser q11EdgeS004G002082E0AtanRatio = q11EdgeS004G002082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G002082E0AtanRatio q11EdgeS004G002082E0AtanDown q11EdgeS004G002082E0AtanUp q11EdgeS004G002082E0AtanH0 q11EdgeS004G002082E0AtanP6 q11EdgeS004G002082E0AtanSeries
    q11EdgeS004G002082E0AtanDown_exact q11EdgeS004G002082E0AtanUp_exact q11EdgeS004G002082E0AtanH0_exact q11EdgeS004G002082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082E0AtanDown = N3.frac (2624933587) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G002082E0AtanUp = N3.frac (5249867175) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G002082E0AtanH0 = N3.frac (8737722493615358408480753010911383673167439057186905908016573808117990722119359021442972480996124201117053022503311349997) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_873013da25a45893
  have hBridge7 : q11EdgeS004G002082E0AtanP6 = N3.frac (107008884894795262412024953505384811460187705495219575619862720071429680071418790963380734965064832756840618444081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bed76af4c40e0529
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (2624933587 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2624933587 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G002082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (2624933587 : Int) * (8737722493615358408480753010911383673167439057186905908016573808117990722119359021442972480996124201117053022503311349997 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (22935941247376347345463994221392668484340641455985523054561437141593407105445489318297111670483445632335695397228808781325437649239 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G002082E0AtanDown * q11EdgeS004G002082E0AtanH0) = N3.frac (22935941247376347345463994221392668484340641455985523054561437141593407105445489318297111670483445632335695397228808781325437649239) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2624933587 : Int) * (107008884894795262412024953505384811460187705495219575619862720071429680071418790963380734965064832756840618444081 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (280891216067765045793802933138397976961509221478866331984463998244674806328131743142710178278543951135968743359719898248547 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G002082E0AtanDown * q11EdgeS004G002082E0AtanP6) = N3.frac (280891216067765045793802933138397976961509221478866331984463998244674806328131743142710178278543951135968743359719898248547) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (280891216067765045793802933138397976961509221478866331984463998244674806328131743142710178278543951135968743359719898248547 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (280891216067765045793802933138397976961509221478866331984463998244674806328131743142710178278543951135968743359719898248547 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G002082E0AtanDown * q11EdgeS004G002082E0AtanP6) / (13 : Rat)) = N3.frac (280891216067765045793802933138397976961509221478866331984463998244674806328131743142710178278543951135968743359719898248547) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((22935941247376347345463994221392668484340641455985523054561437141593407105445489318297111670483445632335695397228808781325437649239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (280891216067765045793802933138397976961509221478866331984463998244674806328131743142710178278543951135968743359719898248547 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (90115517606131650606440351401386326261126563985888094017073316715402842416214304080997179371630603883088124570604025218546715865229087731796827359487534853 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G002082E0AtanDown * q11EdgeS004G002082E0AtanH0) - ((q11EdgeS004G002082E0AtanDown * q11EdgeS004G002082E0AtanP6) / (13 : Rat))) = N3.frac (90115517606131650606440351401386326261126563985888094017073316715402842416214304080997179371630603883088124570604025218546715865229087731796827359487534853) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((22935941247376347345463994221392668484340641455985523054561437141593407105445489318297111670483445632335695397228808781325437649239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (280891216067765045793802933138397976961509221478866331984463998244674806328131743142710178278543951135968743359719898248547 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (90115517606131650606440351403332902388476175753239148343722414695746101321062847761649514879466200290942077550583006754017025446601351123279686254349965563 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G002082E0AtanDown * q11EdgeS004G002082E0AtanH0) + ((q11EdgeS004G002082E0AtanDown * q11EdgeS004G002082E0AtanP6) / (13 : Rat))) = N3.frac (90115517606131650606440351403332902388476175753239148343722414695746101321062847761649514879466200290942077550583006754017025446601351123279686254349965563) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5249867175 : Int) * 549755813888 - (2624933587 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G002082E0AtanUp - q11EdgeS004G002082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((90115517606131650606440351403332902388476175753239148343722414695746101321062847761649514879466200290942077550583006754017025446601351123279686254349965563 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (90115517623297075832146390229331931589652100587522058907240923666748387117733364116036275421253210595201720597567186943514554905625454402634366529206147323 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G002082E0AtanDown * q11EdgeS004G002082E0AtanH0) + ((q11EdgeS004G002082E0AtanDown * q11EdgeS004G002082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G002082E0AtanUp - q11EdgeS004G002082E0AtanDown)) = N3.frac (90115517623297075832146390229331931589652100587522058907240923666748387117733364116036275421253210595201720597567186943514554905625454402634366529206147323) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G002082E0AtanSeries.lo = N3.frac (90115517606131650606440351401386326261126563985888094017073316715402842416214304080997179371630603883088124570604025218546715865229087731796827359487534853) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e9b1af2380d8aa04
  have hBridge52 : q11EdgeS004G002082E0AtanSeries.hi = N3.frac (90115517623297075832146390229331931589652100587522058907240923666748387117733364116036275421253210595201720597567186943514554905625454402634366529206147323) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a10254e244245ecc
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (90115517606131650606440351401386326261126563985888094017073316715402842416214304080997179371630603883088124570604025218546715865229087731796827359487534853 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (90115517606131650606440351401386326261126563985888094017073316715402842416214304080997179371630603883088124570604025218546715865229087731796827359487534853 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G002082E0AtanDown * q11EdgeS004G002082E0AtanH0) - ((q11EdgeS004G002082E0AtanDown * q11EdgeS004G002082E0AtanP6) / (13 : Rat))) = q11EdgeS004G002082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (90115517623297075832146390229331931589652100587522058907240923666748387117733364116036275421253210595201720597567186943514554905625454402634366529206147323 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (90115517623297075832146390229331931589652100587522058907240923666748387117733364116036275421253210595201720597567186943514554905625454402634366529206147323 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G002082E0AtanDown * q11EdgeS004G002082E0AtanH0) + ((q11EdgeS004G002082E0AtanDown * q11EdgeS004G002082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G002082E0AtanUp - q11EdgeS004G002082E0AtanDown)) = q11EdgeS004G002082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_429e057a296e0c90 : q11EdgeS004G002082E0AtanShifted.lo = N3.frac (449537377263463174708741073491699850328839765447400094954426865712636693296319093643102916803819853867031471867238485621400155665475067671376873073452383663685244295095797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G002082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_88edf16c69ea87ff : q11EdgeS004G002082E0AtanShifted.hi = N3.frac (449537377265100197229135704695419191914515961913311517785574713750178279903559906336895929884945021659851555748809413435048039257713208557767725824986141903212214107724299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G002082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082E0AtanShifted_exact : atanS q11EdgeS004G002082E0AtanReduced = q11EdgeS004G002082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G002082E0AtanReduced q11EdgeS004G002082E0AtanRatio q11EdgeS004G002082E0AtanIndex q11EdgeS004G002082E0AtanSeries q11EdgeS004G002082E0AtanShifted
    q11EdgeS004G002082E0AtanIndex_exact q11EdgeS004G002082E0AtanRatio_exact q11EdgeS004G002082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G002082E0AtanSeries.lo = N3.frac (90115517606131650606440351401386326261126563985888094017073316715402842416214304080997179371630603883088124570604025218546715865229087731796827359487534853) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e9b1af2380d8aa04
  have hBridge9 : q11EdgeS004G002082E0AtanSeries.hi = N3.frac (90115517623297075832146390229331931589652100587522058907240923666748387117733364116036275421253210595201720597567186943514554905625454402634366529206147323) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a10254e244245ecc
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (90115517606131650606440351401386326261126563985888094017073316715402842416214304080997179371630603883088124570604025218546715865229087731796827359487534853 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (449537377263463174708741073491699850328839765447400094954426865712636693296319093643102916803819853867031471867238485621400155665475067671376873073452383663685244295095797 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G002082E0AtanSeries.lo) = N3.frac (449537377263463174708741073491699850328839765447400094954426865712636693296319093643102916803819853867031471867238485621400155665475067671376873073452383663685244295095797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (90115517623297075832146390229331931589652100587522058907240923666748387117733364116036275421253210595201720597567186943514554905625454402634366529206147323 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (449537377265100197229135704695419191914515961913311517785574713750178279903559906336895929884945021659851555748809413435048039257713208557767725824986141903212214107724299 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G002082E0AtanSeries.hi) = N3.frac (449537377265100197229135704695419191914515961913311517785574713750178279903559906336895929884945021659851555748809413435048039257713208557767725824986141903212214107724299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G002082E0AtanShifted.lo = N3.frac (449537377263463174708741073491699850328839765447400094954426865712636693296319093643102916803819853867031471867238485621400155665475067671376873073452383663685244295095797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_429e057a296e0c90
  have hBridge21 : q11EdgeS004G002082E0AtanShifted.hi = N3.frac (449537377265100197229135704695419191914515961913311517785574713750178279903559906336895929884945021659851555748809413435048039257713208557767725824986141903212214107724299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_88edf16c69ea87ff
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (449537377263463174708741073491699850328839765447400094954426865712636693296319093643102916803819853867031471867238485621400155665475067671376873073452383663685244295095797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (449537377263463174708741073491699850328839765447400094954426865712636693296319093643102916803819853867031471867238485621400155665475067671376873073452383663685244295095797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G002082E0AtanSeries.lo) = q11EdgeS004G002082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (449537377265100197229135704695419191914515961913311517785574713750178279903559906336895929884945021659851555748809413435048039257713208557767725824986141903212214107724299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (449537377265100197229135704695419191914515961913311517785574713750178279903559906336895929884945021659851555748809413435048039257713208557767725824986141903212214107724299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G002082E0AtanSeries.hi) = q11EdgeS004G002082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G002082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_435ec2ff1bbd0251 : q11EdgeS004G002082E0AtanPositive.lo = N3.frac (2377778660144628431917955192260806205659877692131113110862836214798725181300627307116303038340138883550924423987256638128700644270086119494857246340372127645553034883016181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G002082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3ae482b1e4b69770 : q11EdgeS004G002082E0AtanPositive.hi = N3.frac (2377778660146265454447349449925260514929559267618850656973500581449792759939256966225860843099672777254676935927227245676165769725515541106260928152032192497023802518231563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G002082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082E0AtanPositive_exact : atanP q11EdgeS004G002082E0AtanMagnitude = q11EdgeS004G002082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G002082E0AtanMagnitude q11EdgeS004G002082E0AtanReduced q11EdgeS004G002082E0AtanShifted q11EdgeS004G002082E0AtanPositive
    q11EdgeS004G002082E0AtanReduced_exact q11EdgeS004G002082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082E0AtanMagnitude = N3.frac (479140829217281246761) (122218864070000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt7 : (1 : Int) * 122218864070000000000 < (479140829217281246761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 356921965147281246760 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G002082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G002082E0AtanShifted.lo = N3.frac (449537377263463174708741073491699850328839765447400094954426865712636693296319093643102916803819853867031471867238485621400155665475067671376873073452383663685244295095797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_429e057a296e0c90
  have hBridge24 : q11EdgeS004G002082E0AtanShifted.hi = N3.frac (449537377265100197229135704695419191914515961913311517785574713750178279903559906336895929884945021659851555748809413435048039257713208557767725824986141903212214107724299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_88edf16c69ea87ff
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (449537377265100197229135704695419191914515961913311517785574713750178279903559906336895929884945021659851555748809413435048039257713208557767725824986141903212214107724299 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2377778660144628431917955192260806205659877692131113110862836214798725181300627307116303038340138883550924423987256638128700644270086119494857246340372127645553034883016181 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G002082E0AtanShifted.hi) = N3.frac (2377778660144628431917955192260806205659877692131113110862836214798725181300627307116303038340138883550924423987256638128700644270086119494857246340372127645553034883016181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (449537377263463174708741073491699850328839765447400094954426865712636693296319093643102916803819853867031471867238485621400155665475067671376873073452383663685244295095797 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2377778660146265454447349449925260514929559267618850656973500581449792759939256966225860843099672777254676935927227245676165769725515541106260928152032192497023802518231563 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G002082E0AtanShifted.lo) = N3.frac (2377778660146265454447349449925260514929559267618850656973500581449792759939256966225860843099672777254676935927227245676165769725515541106260928152032192497023802518231563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G002082E0AtanPositive.lo = N3.frac (2377778660144628431917955192260806205659877692131113110862836214798725181300627307116303038340138883550924423987256638128700644270086119494857246340372127645553034883016181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_435ec2ff1bbd0251
  have hBridge46 : q11EdgeS004G002082E0AtanPositive.hi = N3.frac (2377778660146265454447349449925260514929559267618850656973500581449792759939256966225860843099672777254676935927227245676165769725515541106260928152032192497023802518231563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3ae482b1e4b69770
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2377778660144628431917955192260806205659877692131113110862836214798725181300627307116303038340138883550924423987256638128700644270086119494857246340372127645553034883016181 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2377778660144628431917955192260806205659877692131113110862836214798725181300627307116303038340138883550924423987256638128700644270086119494857246340372127645553034883016181 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G002082E0AtanShifted.hi) = q11EdgeS004G002082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2377778660146265454447349449925260514929559267618850656973500581449792759939256966225860843099672777254676935927227245676165769725515541106260928152032192497023802518231563 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2377778660146265454447349449925260514929559267618850656973500581449792759939256966225860843099672777254676935927227245676165769725515541106260928152032192497023802518231563 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G002082E0AtanShifted.lo) = q11EdgeS004G002082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G002082E0AtanValue_exact : atanI q11EdgeS004G002082E0AtanArgument = q11EdgeS004G002082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G002082E0AtanArgument q11EdgeS004G002082E0AtanMagnitude q11EdgeS004G002082E0AtanPositive q11EdgeS004G002082E0AtanValue
    q11EdgeS004G002082E0AtanMagnitude_exact q11EdgeS004G002082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082E0AtanArgument = N3.frac (479140829217281246761) (122218864070000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt7 : (0 : Int) * 122218864070000000000 ≤ (479140829217281246761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 479140829217281246761 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G002082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G002082E0AtanPositive.lo = N3.frac (2377778660144628431917955192260806205659877692131113110862836214798725181300627307116303038340138883550924423987256638128700644270086119494857246340372127645553034883016181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_435ec2ff1bbd0251
  have hBridge10 : q11EdgeS004G002082E0AtanPositive.hi = N3.frac (2377778660146265454447349449925260514929559267618850656973500581449792759939256966225860843099672777254676935927227245676165769725515541106260928152032192497023802518231563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3ae482b1e4b69770
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1452502110233 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2377778660144628431917955192260806205659877692131113110862836214798725181300627307116303038340138883550924423987256638128700644270086119494857246340372127645553034883016181 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1399567330626556939023382970504387462525002462163835861849026007070989435310430333461886150806716678766938308142552799069038356544341923700826817233859751962030907857043456 rfl
  have hInt13 : (2377778660144628431917955192260806205659877692131113110862836214798725181300627307116303038340138883550924423987256638128700644270086119494857246340372127645553034883016181 : Int) * 1099511627776 < ((1452502110233 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 400357961520436597777692833860837193378301260541362544428743276081968900371314848724599460873219267996510064495703345933527455480919398687932747283516248037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS004G002082E0AtanPositive.lo) = N3.frac (1452502110233) 1099511627776 := root129_rdn_cert (1452502110233 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1452502110235 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2377778660146265454447349449925260514929559267618850656973500581449792759939256966225860843099672777254676935927227245676165769725515541106260928152032192497023802518231563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1399567344479828454133628766024477636340229191067073064886659921056613661210573781995712260383062654569448237613347926157729237555735714289989814330831142237953751030693887 rfl
  have hInt17 : (2377778660146265454447349449925260514929559267618850656973500581449792759939256966225860843099672777254676935927227245676165769725515541106260928152032192497023802518231563 : Int) * 1099511627776 ≤ (1452502110235 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 400357947667165082667447038340747019563074531638125341391109362096344674471171400190773351296873292194000135024908218844836574469525608098769750186544857762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS004G002082E0AtanPositive.hi) = N3.frac (1452502110235) 1099511627776 := root129_rup_cert (1452502110235 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G002082E0AtanValue.lo = N3.frac (1452502110233) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G002082E0AtanValue.hi = N3.frac (1452502110235) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1452502110233 : Int) * 1099511627776 = (1452502110233 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G002082E0AtanPositive.lo) = q11EdgeS004G002082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1452502110235 : Int) * 1099511627776 = (1452502110235 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G002082E0AtanPositive.hi) = q11EdgeS004G002082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G002082E0 : EV := ⟨⟨((426332015195 : Rat) / 1099511627776), ((426332015249 : Rat) / 1099511627776)⟩, ⟨((229909462603 : Rat) / 274877906944), ((919637850435 : Rat) / 1099511627776)⟩, ⟨((1452502110233 : Rat) / 1099511627776), ((1452502110235 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G002082E0AtU_exact : edge q11EdgeS004G002082E0U q11EdgeS004G002082Y = q11EdgeS004G002082E0 := by
  refine q11Edge082_exact q11EdgeS004G002082E0U q11EdgeS004G002082Y q11EdgeS004G002082E0LogArgument q11EdgeS004G002082E0AtanArgument q11EdgeS004G002082E0LogValue q11EdgeS004G002082E0AtanValue q11EdgeS004G002082E0
    q11EdgeS004G002082E0LogArgument_exact q11EdgeS004G002082E0AtanArgument_exact q11EdgeS004G002082E0LogValue_exact q11EdgeS004G002082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082E0U = N3.frac (479140829217281246761) (214242149019432445000) := rfl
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
  have hInt18 : (0 : Int) * 214242149019432445000 ≤ (479140829217281246761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 479140829217281246761 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G002082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42848429803886489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42848429803886488 rfl
  have hInt22 : (0 : Int) * 42848429803886489 ≤ (24443772814000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24443772814000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G002082E0LogValue.lo = N3.frac (229909462603) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G002082E0LogValue.hi = N3.frac (919637850435) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (229909462603 : Int) * (274877906944 : Int) = (229909462603 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082E0LogValue.lo) = N3.frac (229909462603) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (919637850435 : Int) * (1099511627776 : Int) = (919637850435 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082E0LogValue.hi) = N3.frac (919637850435) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G002082E0AtanValue.lo = N3.frac (1452502110233) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G002082E0AtanValue.hi = N3.frac (1452502110235) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((229909462603 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-44968444341 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082E0LogValue.lo) - (1 : Rat)) = N3.frac (-44968444341) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (58890433501646132464404398080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (479140829217281246761 : Int) * (-44968444341 : Int) * (58890433501646132464404398080000 : Int) = (-21546217710157898340315115029501 : Int) * 214242149019432445000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082E0LogValue.lo) - (1 : Rat))) = N3.frac (-21546217710157898340315115029501) (58890433501646132464404398080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (368065209385288327902527488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (24443772814000000 : Int) * (1452502110233 : Int) * (368065209385288327902527488 : Int) = (277379934331179973481734375 : Int) * 42848429803886489 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G002082Y * q11EdgeS004G002082E0AtanValue.lo) = N3.frac (277379934331179973481734375) (368065209385288327902527488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (58890433501646132464404398080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (368065209385288327902527488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (58890433501646132464404398080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-21546217710157898340315115029501 : Int) * 368065209385288327902527488 + (277379934331179973481734375 : Int) * 58890433501646132464404398080000) * (58890433501646132464404398080000 : Int) = (22834571782830897416762384970499 : Int) * 58890433501646132464404398080000 * 368065209385288327902527488 := rfl
  have hBridge57 : ((q11EdgeS004G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082E0AtanValue.lo)) = N3.frac (22834571782830897416762384970499) (58890433501646132464404398080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((919637850435 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-179873777341 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082E0LogValue.hi) - (1 : Rat)) = N3.frac (-179873777341) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5745408146502061703844331520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (479140829217281246761 : Int) * (-179873777341 : Int) * (5745408146502061703844331520000 : Int) = (-2102070020234423275347877840061 : Int) * 214242149019432445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082E0LogValue.hi) - (1 : Rat))) = N3.frac (-2102070020234423275347877840061) (5745408146502061703844331520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (368065209385288327902527488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (24443772814000000 : Int) * (1452502110235 : Int) * (368065209385288327902527488 : Int) = (277379934331561907431953125 : Int) * 42848429803886489 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G002082Y * q11EdgeS004G002082E0AtanValue.hi) = N3.frac (277379934331561907431953125) (368065209385288327902527488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5745408146502061703844331520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (368065209385288327902527488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (235561734006584529857617592320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2102070020234423275347877840061 : Int) * 368065209385288327902527488 + (277379934331561907431953125 : Int) * 5745408146502061703844331520000) * (235561734006584529857617592320000 : Int) = (91338287142588266467187008557499 : Int) * 5745408146502061703844331520000 * 368065209385288327902527488 := rfl
  have hBridge77 : ((q11EdgeS004G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082E0AtanValue.hi)) = N3.frac (91338287142588266467187008557499) (235561734006584529857617592320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (58890433501646132464404398080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (426332015195 : Int) * 58890433501646132464404398080000 ≤ (22834571782830897416762384970499 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44382384723844727853924403380224 rfl
  have hInt80 : (22834571782830897416762384970499 : Int) * 1099511627776 < ((426332015195 : Int)+1) * 58890433501646132464404398080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14508048777801404610479994699775 rfl
  have hBridge81 : (rdn ((q11EdgeS004G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082E0AtanValue.lo))) = N3.frac (426332015195) 1099511627776 := root129_rdn_cert (426332015195 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (235561734006584529857617592320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((426332015249 : Int)-1) * 235561734006584529857617592320000 < (91338287142588266467187008557499 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78400761436090032932479486132223 rfl
  have hInt84 : (91338287142588266467187008557499 : Int) * 1099511627776 ≤ (426332015249 : Int) * 235561734006584529857617592320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 157160972570494496925138106187776 rfl
  have hBridge85 : (rup ((q11EdgeS004G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082E0AtanValue.hi))) = N3.frac (426332015249) 1099511627776 := root129_rup_cert (426332015249 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G002082E0.g.lo = N3.frac (426332015195) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (426332015195 : Int) * 1099511627776 = (426332015195 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082E0AtanValue.lo))) = q11EdgeS004G002082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G002082E0.g.hi = N3.frac (426332015249) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (426332015249 : Int) * 1099511627776 = (426332015249 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G002082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082E0AtanValue.hi))) = q11EdgeS004G002082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G002082E0.l.lo = N3.frac (229909462603) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (229909462603 : Int) * 274877906944 = (229909462603 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082E0LogValue.lo) = q11EdgeS004G002082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G002082E0.l.hi = N3.frac (919637850435) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (919637850435 : Int) * 1099511627776 = (919637850435 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082E0LogValue.hi) = q11EdgeS004G002082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G002082E0.a.lo = N3.frac (1452502110233) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1452502110233 : Int) * 1099511627776 = (1452502110233 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G002082E0AtanValue.lo = q11EdgeS004G002082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G002082E0.a.hi = N3.frac (1452502110235) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1452502110235 : Int) * 1099511627776 = (1452502110235 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G002082E0AtanValue.hi = q11EdgeS004G002082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G002082E0_exact : edge (q11EdgeS004G002082X) q11EdgeS004G002082Y = q11EdgeS004G002082E0 := by
  rw [q11EdgeS004G002082E0U_exact]
  exact q11EdgeS004G002082E0AtU_exact

end Li2Lean.P0.Q11Data
end
