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
def q11EdgeS004G002082F03U : Rat := ((1228988350785294804261 : Rat) / 214242149019432445000)
def q11EdgeS004G002082F03LogArgument : Rat := ((1525349817100519969086186648299322303756121 : Rat) / 45899698416464698554626229918678025000000)
def q11EdgeS004G002082F03AtanArgument : Rat := ((1228988350785294804261 : Rat) / 122218864070000000000)
theorem q11EdgeS004G002082F03U_exact : q11EdgeS004G002082X + frequencyEdge 3 = q11EdgeS004G002082F03U := by
  have hBridge1 : q11EdgeS004G002082X = N3.frac (479140829217281246761) (214242149019432445000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((479140829217281246761 : Int) * 2 + (7 : Int) * 214242149019432445000) * (214242149019432445000 : Int) = (1228988350785294804261 : Int) * 214242149019432445000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G002082X + frequencyEdge 3) = N3.frac (1228988350785294804261) (214242149019432445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G002082F03U = N3.frac (1228988350785294804261) (214242149019432445000) := rfl
  have hInt9 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1228988350785294804261 : Int) * 214242149019432445000 = (1228988350785294804261 : Int) * 214242149019432445000 := rfl
  have hBridge12 : (q11EdgeS004G002082X + frequencyEdge 3) = q11EdgeS004G002082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G002082F03LogArgument_exact : q11EdgeS004G002082F03U ^ 2 + q11EdgeS004G002082Y ^ 2 = q11EdgeS004G002082F03LogArgument := by
  have hBridge1 : q11EdgeS004G002082F03U = N3.frac (1228988350785294804261) (214242149019432445000) := rfl
  have hInt2 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1228988350785294804261 : Int) * (1228988350785294804261 : Int) * (45899698416464698554626229918678025000000 : Int) = (1510412366365958832121286648299322303756121 : Int) * 214242149019432445000 * 214242149019432445000 := rfl
  have hBridge6 : (q11EdgeS004G002082F03U * q11EdgeS004G002082F03U) = N3.frac (1510412366365958832121286648299322303756121) (45899698416464698554626229918678025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F03U ^ 2) = (q11EdgeS004G002082F03U * q11EdgeS004G002082F03U) := pow_two q11EdgeS004G002082F03U
  have hBridge8 : (q11EdgeS004G002082F03U ^ 2) = N3.frac (1510412366365958832121286648299322303756121) (45899698416464698554626229918678025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1510412366365958832121286648299322303756121 : Int) * 1835987936658587942185049196747121 + (597498029382445478596000000000000 : Int) * 45899698416464698554626229918678025000000) * (45899698416464698554626229918678025000000 : Int) = (1525349817100519969086186648299322303756121 : Int) * 45899698416464698554626229918678025000000 * 1835987936658587942185049196747121 := rfl
  have hBridge21 : ((q11EdgeS004G002082F03U ^ 2) + (q11EdgeS004G002082Y ^ 2)) = N3.frac (1525349817100519969086186648299322303756121) (45899698416464698554626229918678025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G002082F03LogArgument = N3.frac (1525349817100519969086186648299322303756121) (45899698416464698554626229918678025000000) := rfl
  have hInt23 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1525349817100519969086186648299322303756121 : Int) * 45899698416464698554626229918678025000000 = (1525349817100519969086186648299322303756121 : Int) * 45899698416464698554626229918678025000000 := rfl
  have hBridge26 : ((q11EdgeS004G002082F03U ^ 2) + (q11EdgeS004G002082Y ^ 2)) = q11EdgeS004G002082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G002082F03AtanArgument_exact : q11EdgeS004G002082F03U / q11EdgeS004G002082Y = q11EdgeS004G002082F03AtanArgument := by
  have hBridge1 : q11EdgeS004G002082F03U = N3.frac (1228988350785294804261) (214242149019432445000) := rfl
  have hBridge2 : q11EdgeS004G002082Y = N3.frac (24443772814000000) (42848429803886489) := rfl
  have hInt3 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (24443772814000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1228988350785294804261 : Int) * 42848429803886489 * (122218864070000000000 : Int) = (1228988350785294804261 : Int) * 214242149019432445000 * (24443772814000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G002082F03U / q11EdgeS004G002082Y) = N3.frac (1228988350785294804261) (122218864070000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G002082F03AtanArgument = N3.frac (1228988350785294804261) (122218864070000000000) := rfl
  have hInt10 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1228988350785294804261 : Int) * 122218864070000000000 = (1228988350785294804261 : Int) * 122218864070000000000 := rfl
  have hBridge13 : (q11EdgeS004G002082F03U / q11EdgeS004G002082Y) = q11EdgeS004G002082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G002082F03LogK : Int := 5
def q11EdgeS004G002082F03LogDown : Rat := ((1141851089297 : Rat) / 1099511627776)
def q11EdgeS004G002082F03LogUp : Rat := ((570925544649 : Rat) / 549755813888)
def q11EdgeS004G002082F03LogY : Rat := ((42339461521 : Rat) / 2241362717073)
theorem q11EdgeS004G002082F03LogK_exact : logRed q11EdgeS004G002082F03LogArgument = q11EdgeS004G002082F03LogK := by
  have hBridge1 : q11EdgeS004G002082F03LogArgument = N3.frac (1525349817100519969086186648299322303756121) (45899698416464698554626229918678025000000) := rfl
  have hInt2 : (45899698416464698554626229918678025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11569898458512204196833576216779362930281 : Int) * 1525349817100519969086186648299322303756121 + (-384493648246555942178884929236562150943334 : Int) * 45899698416464698554626229918678025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G002082F03LogArgument.num = (1525349817100519969086186648299322303756121 : Int) ∧ q11EdgeS004G002082F03LogArgument.den = (45899698416464698554626229918678025000000 : Nat) := N3.canonical hInt2 (11569898458512204196833576216779362930281) (-384493648246555942178884929236562150943334) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1525349817100519969086186648299322303756121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1525349817100519969086186648299322303756121 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1525349817100519969086186648299322303756121 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 45899698416464698554626229918678025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (45899698416464698554626229918678025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 45899698416464698554626229918678025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1468790349326870353748039357397696800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1525349817100519969086186648299322303756121 : Int) * 1 * (1468790349326870353748039357397696800000000 : Int) = (1525349817100519969086186648299322303756121 : Int) * 45899698416464698554626229918678025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G002082F03LogArgument / pow2z (5 : Int)) = N3.frac (1525349817100519969086186648299322303756121) (1468790349326870353748039357397696800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1468790349326870353748039357397696800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1468790349326870353748039357397696799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1525349817100519969086186648299322303756121 : Int) * 3 ≤ (4 : Int) * 1468790349326870353748039357397696800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1299111946005921507733597484692820288731637 rfl
  have hBridge42 : (q11EdgeS004G002082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1468790349326870353748039357397696800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1468790349326870353748039357397696799999999 rfl
  have hInt45 : (2 : Int) * 1468790349326870353748039357397696800000000 ≤ (1525349817100519969086186648299322303756121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1638468752647819199762481230102573311268363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G002082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 135 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G002082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G002082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1525349817100519969086186648299322303756121 : Int) - (Nat.log2 45899698416464698554626229918678025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G002082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS004G002082F03LogDown_exact : rdn (q11EdgeS004G002082F03LogArgument / pow2z q11EdgeS004G002082F03LogK) = q11EdgeS004G002082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G002082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G002082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G002082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082F03LogArgument = N3.frac (1525349817100519969086186648299322303756121) (45899698416464698554626229918678025000000) := rfl
  have hInt10 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1468790349326870353748039357397696800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1525349817100519969086186648299322303756121 : Int) * 1 * (1468790349326870353748039357397696800000000 : Int) = (1525349817100519969086186648299322303756121 : Int) * 45899698416464698554626229918678025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082F03LogArgument / pow2z q11EdgeS004G002082F03LogK) = N3.frac (1525349817100519969086186648299322303756121) (1468790349326870353748039357397696800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1468790349326870353748039357397696800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1141851089297 : Int) * 1468790349326870353748039357397696800000000 ≤ (1525349817100519969086186648299322303756121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 208527686851813985557501961623770033616896 rfl
  have hInt18 : (1525349817100519969086186648299322303756121 : Int) * 1099511627776 < ((1141851089297 : Int)+1) * 1468790349326870353748039357397696800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1260262662475056368190537395773926766383103 rfl
  have hBridge19 : (rdn (q11EdgeS004G002082F03LogArgument / pow2z q11EdgeS004G002082F03LogK)) = N3.frac (1141851089297) 1099511627776 := root129_rdn_cert (1141851089297 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G002082F03LogDown = N3.frac (1141851089297) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1141851089297 : Int) * 1099511627776 = (1141851089297 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G002082F03LogArgument / pow2z q11EdgeS004G002082F03LogK)) = q11EdgeS004G002082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G002082F03LogUp_exact : rup (q11EdgeS004G002082F03LogArgument / pow2z q11EdgeS004G002082F03LogK) = q11EdgeS004G002082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G002082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G002082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G002082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082F03LogArgument = N3.frac (1525349817100519969086186648299322303756121) (45899698416464698554626229918678025000000) := rfl
  have hInt10 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1468790349326870353748039357397696800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1525349817100519969086186648299322303756121 : Int) * 1 * (1468790349326870353748039357397696800000000 : Int) = (1525349817100519969086186648299322303756121 : Int) * 45899698416464698554626229918678025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082F03LogArgument / pow2z q11EdgeS004G002082F03LogK) = N3.frac (1525349817100519969086186648299322303756121) (1468790349326870353748039357397696800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1468790349326870353748039357397696800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1141851089298 : Int)-1) * 1468790349326870353748039357397696800000000 < (1525349817100519969086186648299322303756121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 208527686851813985557501961623770033616895 rfl
  have hInt18 : (1525349817100519969086186648299322303756121 : Int) * 1099511627776 ≤ (1141851089298 : Int) * 1468790349326870353748039357397696800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1260262662475056368190537395773926766383104 rfl
  have hBridge19 : (rup (q11EdgeS004G002082F03LogArgument / pow2z q11EdgeS004G002082F03LogK)) = N3.frac (1141851089298) 1099511627776 := root129_rup_cert (1141851089298 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G002082F03LogUp = N3.frac (570925544649) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1141851089298 : Int) * 549755813888 = (570925544649 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G002082F03LogArgument / pow2z q11EdgeS004G002082F03LogK)) = q11EdgeS004G002082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G002082F03LogY_exact : logCoordinate q11EdgeS004G002082F03LogDown = q11EdgeS004G002082F03LogY := by
  have hBridge1 : q11EdgeS004G002082F03LogDown = N3.frac (1141851089297) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1141851089297 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (42339461521 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G002082F03LogDown - (1 : Rat)) = N3.frac (42339461521) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1141851089297 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2241362717073 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G002082F03LogDown + (1 : Rat)) = N3.frac (2241362717073) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2241362717073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2241362717073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42339461521 : Int) * 1099511627776 * (2241362717073 : Int) = (42339461521 : Int) * 1099511627776 * (2241362717073 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G002082F03LogDown - (1 : Rat)) / (q11EdgeS004G002082F03LogDown + (1 : Rat))) = N3.frac (42339461521) (2241362717073) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G002082F03LogDown = ((q11EdgeS004G002082F03LogDown - (1 : Rat)) / (q11EdgeS004G002082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G002082F03LogDown = N3.frac (42339461521) (2241362717073) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G002082F03LogY = N3.frac (42339461521) (2241362717073) := rfl
  have hInt23 : (2241362717073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2241362717073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42339461521 : Int) * 2241362717073 = (42339461521 : Int) * 2241362717073 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G002082F03LogDown = q11EdgeS004G002082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G002082F03LogH0 : Rat := ((176009370773159315591603785527427456970505994951111304384789960555416096515076080293184824389774097186729857317357921101789204 : Rat) / 175988433397731078992204039260723184723870497945964449046389128878148773922810976999704845946600374114915965488307455762220695)
def q11EdgeS004G002082F03LogH1 : Rat := ((11679697096546712057402247614995426634759277856080770372353388633762202256335070201165554016724713949 : Rat) / 35031589097681724227505323693213598134380442111102715437683094399558561122066639992779135970275734455)
def q11EdgeS004G002082F03LogH2 : Rat := ((1395006582602028778364459118233406028506649839128492979676177854050228460704 : Rat) / 6973255065776583055553225529447712741133247146466250885468186684678207175895)
def q11EdgeS004G002082F03LogH3 : Rat := ((277691004207609487370387394115761858240272893913335 : Rat) / 1943297533763188274510771365183865894769992398876557)
def q11EdgeS004G002082F03LogH4 : Rat := ((6141878754927829517695732 : Rat) / 55260775124333471502560619)
def q11EdgeS004G002082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G002082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G002082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G002082F03LogP1 : Rat := ((1792630001888239633441 : Rat) / 5023706829484861045687329)
def q11EdgeS004G002082F03LogP2 : Rat := ((3213522323669830031756128573297402045500481 : Rat) / 25237630308612834733906121625764492139870031154241)
def q11EdgeS004G002082F03LogP3 : Rat := ((5760656529148147624327779181424087435573879994103431846829185121 : Rat) / 126786455741392419191876827808140231656968129935750016099421576085058312289)
def q11EdgeS004G002082F03LogP4 : Rat := ((10326725724724343848776908396141102595198614389545591895121389515355096171017771231361 : Rat) / 636937983594213167772824067149338147897826220201867553412419898173792020401211636232347926732286081)
def q11EdgeS004G002082F03LogP5 : Rat := ((18511998355411933310732189397958177391345602896402519840458132909512399103724274677388568427801889843543201 : Rat) / 3199789698140565072585527986558603358615827235381171800843438706875432253142017763630997199029097711180290281605590104767649)
def q11EdgeS004G002082F03LogP6 : Rat := ((33185163646817182999701268473675854397167803471460923960450704758714606691874197820587890775496290769467234560169074696887784641 : Rat) / 16074805359464058736086774824062652303595356013540901228679844842121825267947401996035475706244888565136744913365790523966532174580011417453048419521)
theorem q11EdgeS004G002082F03LogH6_exact : hsum (q11EdgeS004G002082F03LogY ^ 2) 6 0 = q11EdgeS004G002082F03LogH6 := by
  have hBridge1 : q11EdgeS004G002082F03LogY = N3.frac (42339461521) (2241362717073) := rfl
  have hInt2 : (2241362717073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2241362717073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5023706829484861045687329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42339461521 : Int) * (42339461521 : Int) * (5023706829484861045687329 : Int) = (1792630001888239633441 : Int) * 2241362717073 * 2241362717073 := rfl
  have hBridge6 : (q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogY) = N3.frac (1792630001888239633441) (5023706829484861045687329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F03LogY ^ 2) = (q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogY) := pow_two q11EdgeS004G002082F03LogY
  have hBridge8 : (q11EdgeS004G002082F03LogY ^ 2) = N3.frac (1792630001888239633441) (5023706829484861045687329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G002082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G002082F03LogH5_exact : hsum (q11EdgeS004G002082F03LogY ^ 2) 5 1 = q11EdgeS004G002082F03LogH5 := by
  have hBridge1 : q11EdgeS004G002082F03LogY = N3.frac (42339461521) (2241362717073) := rfl
  have hInt2 : (2241362717073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2241362717073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5023706829484861045687329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42339461521 : Int) * (42339461521 : Int) * (5023706829484861045687329 : Int) = (1792630001888239633441 : Int) * 2241362717073 * 2241362717073 := rfl
  have hBridge6 : (q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogY) = N3.frac (1792630001888239633441) (5023706829484861045687329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F03LogY ^ 2) = (q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogY) := pow_two q11EdgeS004G002082F03LogY
  have hBridge8 : (q11EdgeS004G002082F03LogY ^ 2) = N3.frac (1792630001888239633441) (5023706829484861045687329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5023706829484861045687329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1792630001888239633441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5023706829484861045687329 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G002082F03LogY ^ 2) * q11EdgeS004G002082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G002082F03LogY ^ 2) * q11EdgeS004G002082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G002082F03LogY ^ 2) * q11EdgeS004G002082F03LogH6)) = q11EdgeS004G002082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082F03LogY ^ 2) 5 0 q11EdgeS004G002082F03LogH6 q11EdgeS004G002082F03LogH5 q11EdgeS004G002082F03LogH6_exact hBridge32
theorem q11EdgeS004G002082F03LogH4_exact : hsum (q11EdgeS004G002082F03LogY ^ 2) 4 2 = q11EdgeS004G002082F03LogH4 := by
  have hBridge1 : q11EdgeS004G002082F03LogY = N3.frac (42339461521) (2241362717073) := rfl
  have hInt2 : (2241362717073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2241362717073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5023706829484861045687329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42339461521 : Int) * (42339461521 : Int) * (5023706829484861045687329 : Int) = (1792630001888239633441 : Int) * 2241362717073 * 2241362717073 := rfl
  have hBridge6 : (q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogY) = N3.frac (1792630001888239633441) (5023706829484861045687329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F03LogY ^ 2) = (q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogY) := pow_two q11EdgeS004G002082F03LogY
  have hBridge8 : (q11EdgeS004G002082F03LogY ^ 2) = N3.frac (1792630001888239633441) (5023706829484861045687329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082F03LogH4 = N3.frac (6141878754927829517695732) (55260775124333471502560619) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5023706829484861045687329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55260775124333471502560619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1792630001888239633441 : Int) * (1 : Int) * (55260775124333471502560619 : Int) = (1792630001888239633441 : Int) * 5023706829484861045687329 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G002082F03LogY ^ 2) * q11EdgeS004G002082F03LogH5) = N3.frac (1792630001888239633441) (55260775124333471502560619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55260775124333471502560619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (55260775124333471502560619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55260775124333471502560619 + (1792630001888239633441 : Int) * 9) * (55260775124333471502560619 : Int) = (6141878754927829517695732 : Int) * 9 * 55260775124333471502560619 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G002082F03LogY ^ 2) * q11EdgeS004G002082F03LogH5)) = N3.frac (6141878754927829517695732) (55260775124333471502560619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55260775124333471502560619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55260775124333471502560619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6141878754927829517695732 : Int) * 55260775124333471502560619 = (6141878754927829517695732 : Int) * 55260775124333471502560619 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G002082F03LogY ^ 2) * q11EdgeS004G002082F03LogH5)) = q11EdgeS004G002082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082F03LogY ^ 2) 4 1 q11EdgeS004G002082F03LogH5 q11EdgeS004G002082F03LogH4 q11EdgeS004G002082F03LogH5_exact hBridge32
theorem q11EdgeS004G002082F03LogH3_exact : hsum (q11EdgeS004G002082F03LogY ^ 2) 3 3 = q11EdgeS004G002082F03LogH3 := by
  have hBridge1 : q11EdgeS004G002082F03LogY = N3.frac (42339461521) (2241362717073) := rfl
  have hInt2 : (2241362717073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2241362717073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5023706829484861045687329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42339461521 : Int) * (42339461521 : Int) * (5023706829484861045687329 : Int) = (1792630001888239633441 : Int) * 2241362717073 * 2241362717073 := rfl
  have hBridge6 : (q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogY) = N3.frac (1792630001888239633441) (5023706829484861045687329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F03LogY ^ 2) = (q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogY) := pow_two q11EdgeS004G002082F03LogY
  have hBridge8 : (q11EdgeS004G002082F03LogY ^ 2) = N3.frac (1792630001888239633441) (5023706829484861045687329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082F03LogH3 = N3.frac (277691004207609487370387394115761858240272893913335) (1943297533763188274510771365183865894769992398876557) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082F03LogH4 = N3.frac (6141878754927829517695732) (55260775124333471502560619) := rfl
  have hInt19 : (5023706829484861045687329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (55260775124333471502560619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (277613933394741182072967337883409413538570342696651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1792630001888239633441 : Int) * (6141878754927829517695732 : Int) * (277613933394741182072967337883409413538570342696651 : Int) = (11010116124043613917150890336063528814650173812 : Int) * 5023706829484861045687329 * 55260775124333471502560619 := rfl
  have hBridge23 : ((q11EdgeS004G002082F03LogY ^ 2) * q11EdgeS004G002082F03LogH4) = N3.frac (11010116124043613917150890336063528814650173812) (277613933394741182072967337883409413538570342696651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (277613933394741182072967337883409413538570342696651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1943297533763188274510771365183865894769992398876557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 277613933394741182072967337883409413538570342696651 + (11010116124043613917150890336063528814650173812 : Int) * 7) * (1943297533763188274510771365183865894769992398876557 : Int) = (277691004207609487370387394115761858240272893913335 : Int) * 7 * 277613933394741182072967337883409413538570342696651 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G002082F03LogY ^ 2) * q11EdgeS004G002082F03LogH4)) = N3.frac (277691004207609487370387394115761858240272893913335) (1943297533763188274510771365183865894769992398876557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1943297533763188274510771365183865894769992398876557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1943297533763188274510771365183865894769992398876557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (277691004207609487370387394115761858240272893913335 : Int) * 1943297533763188274510771365183865894769992398876557 = (277691004207609487370387394115761858240272893913335 : Int) * 1943297533763188274510771365183865894769992398876557 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G002082F03LogY ^ 2) * q11EdgeS004G002082F03LogH4)) = q11EdgeS004G002082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082F03LogY ^ 2) 3 2 q11EdgeS004G002082F03LogH4 q11EdgeS004G002082F03LogH3 q11EdgeS004G002082F03LogH4_exact hBridge32
theorem q11EdgeS004G002082F03LogH2_exact : hsum (q11EdgeS004G002082F03LogY ^ 2) 2 4 = q11EdgeS004G002082F03LogH2 := by
  have hBridge1 : q11EdgeS004G002082F03LogY = N3.frac (42339461521) (2241362717073) := rfl
  have hInt2 : (2241362717073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2241362717073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5023706829484861045687329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42339461521 : Int) * (42339461521 : Int) * (5023706829484861045687329 : Int) = (1792630001888239633441 : Int) * 2241362717073 * 2241362717073 := rfl
  have hBridge6 : (q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogY) = N3.frac (1792630001888239633441) (5023706829484861045687329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F03LogY ^ 2) = (q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogY) := pow_two q11EdgeS004G002082F03LogY
  have hBridge8 : (q11EdgeS004G002082F03LogY ^ 2) = N3.frac (1792630001888239633441) (5023706829484861045687329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082F03LogH2 = N3.frac (1395006582602028778364459118233406028506649839128492979676177854050228460704) (6973255065776583055553225529447712741133247146466250885468186684678207175895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082F03LogH3 = N3.frac (277691004207609487370387394115761858240272893913335) (1943297533763188274510771365183865894769992398876557) := rfl
  have hInt19 : (5023706829484861045687329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1943297533763188274510771365183865894769992398876557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1394651013155316611110645105889542548226649429293250177093637336935641435179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1792630001888239633441 : Int) * (277691004207609487370387394115761858240272893913335 : Int) * (1394651013155316611110645105889542548226649429293250177093637336935641435179 : Int) = (71113889342433450762802468772696056000081967048560516508103422917405105 : Int) * 5023706829484861045687329 * 1943297533763188274510771365183865894769992398876557 := rfl
  have hBridge23 : ((q11EdgeS004G002082F03LogY ^ 2) * q11EdgeS004G002082F03LogH3) = N3.frac (71113889342433450762802468772696056000081967048560516508103422917405105) (1394651013155316611110645105889542548226649429293250177093637336935641435179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1394651013155316611110645105889542548226649429293250177093637336935641435179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6973255065776583055553225529447712741133247146466250885468186684678207175895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1394651013155316611110645105889542548226649429293250177093637336935641435179 + (71113889342433450762802468772696056000081967048560516508103422917405105 : Int) * 5) * (6973255065776583055553225529447712741133247146466250885468186684678207175895 : Int) = (1395006582602028778364459118233406028506649839128492979676177854050228460704 : Int) * 5 * 1394651013155316611110645105889542548226649429293250177093637336935641435179 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G002082F03LogY ^ 2) * q11EdgeS004G002082F03LogH3)) = N3.frac (1395006582602028778364459118233406028506649839128492979676177854050228460704) (6973255065776583055553225529447712741133247146466250885468186684678207175895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6973255065776583055553225529447712741133247146466250885468186684678207175895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6973255065776583055553225529447712741133247146466250885468186684678207175895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1395006582602028778364459118233406028506649839128492979676177854050228460704 : Int) * 6973255065776583055553225529447712741133247146466250885468186684678207175895 = (1395006582602028778364459118233406028506649839128492979676177854050228460704 : Int) * 6973255065776583055553225529447712741133247146466250885468186684678207175895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G002082F03LogY ^ 2) * q11EdgeS004G002082F03LogH3)) = q11EdgeS004G002082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082F03LogY ^ 2) 2 3 q11EdgeS004G002082F03LogH3 q11EdgeS004G002082F03LogH2 q11EdgeS004G002082F03LogH3_exact hBridge32
theorem q11EdgeS004G002082F03LogH1_exact : hsum (q11EdgeS004G002082F03LogY ^ 2) 1 5 = q11EdgeS004G002082F03LogH1 := by
  have hBridge1 : q11EdgeS004G002082F03LogY = N3.frac (42339461521) (2241362717073) := rfl
  have hInt2 : (2241362717073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2241362717073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5023706829484861045687329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42339461521 : Int) * (42339461521 : Int) * (5023706829484861045687329 : Int) = (1792630001888239633441 : Int) * 2241362717073 * 2241362717073 := rfl
  have hBridge6 : (q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogY) = N3.frac (1792630001888239633441) (5023706829484861045687329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F03LogY ^ 2) = (q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogY) := pow_two q11EdgeS004G002082F03LogY
  have hBridge8 : (q11EdgeS004G002082F03LogY ^ 2) = N3.frac (1792630001888239633441) (5023706829484861045687329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082F03LogH1 = N3.frac (11679697096546712057402247614995426634759277856080770372353388633762202256335070201165554016724713949) (35031589097681724227505323693213598134380442111102715437683094399558561122066639992779135970275734455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082F03LogH2 = N3.frac (1395006582602028778364459118233406028506649839128492979676177854050228460704) (6973255065776583055553225529447712741133247146466250885468186684678207175895) := rfl
  have hInt19 : (5023706829484861045687329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6973255065776583055553225529447712741133247146466250885468186684678207175895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35031589097681724227505323693213598134380442111102715437683094399558561122066639992779135970275734455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1792630001888239633441 : Int) * (1395006582602028778364459118233406028506649839128492979676177854050228460704 : Int) * (35031589097681724227505323693213598134380442111102715437683094399558561122066639992779135970275734455 : Int) = (2500730652803981567139717257560589965797152379865226459023833909348548979523536905842026632802464 : Int) * 5023706829484861045687329 * 6973255065776583055553225529447712741133247146466250885468186684678207175895 := rfl
  have hBridge23 : ((q11EdgeS004G002082F03LogY ^ 2) * q11EdgeS004G002082F03LogH2) = N3.frac (2500730652803981567139717257560589965797152379865226459023833909348548979523536905842026632802464) (35031589097681724227505323693213598134380442111102715437683094399558561122066639992779135970275734455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35031589097681724227505323693213598134380442111102715437683094399558561122066639992779135970275734455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35031589097681724227505323693213598134380442111102715437683094399558561122066639992779135970275734455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 35031589097681724227505323693213598134380442111102715437683094399558561122066639992779135970275734455 + (2500730652803981567139717257560589965797152379865226459023833909348548979523536905842026632802464 : Int) * 3) * (35031589097681724227505323693213598134380442111102715437683094399558561122066639992779135970275734455 : Int) = (11679697096546712057402247614995426634759277856080770372353388633762202256335070201165554016724713949 : Int) * 3 * 35031589097681724227505323693213598134380442111102715437683094399558561122066639992779135970275734455 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G002082F03LogY ^ 2) * q11EdgeS004G002082F03LogH2)) = N3.frac (11679697096546712057402247614995426634759277856080770372353388633762202256335070201165554016724713949) (35031589097681724227505323693213598134380442111102715437683094399558561122066639992779135970275734455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35031589097681724227505323693213598134380442111102715437683094399558561122066639992779135970275734455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35031589097681724227505323693213598134380442111102715437683094399558561122066639992779135970275734455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11679697096546712057402247614995426634759277856080770372353388633762202256335070201165554016724713949 : Int) * 35031589097681724227505323693213598134380442111102715437683094399558561122066639992779135970275734455 = (11679697096546712057402247614995426634759277856080770372353388633762202256335070201165554016724713949 : Int) * 35031589097681724227505323693213598134380442111102715437683094399558561122066639992779135970275734455 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G002082F03LogY ^ 2) * q11EdgeS004G002082F03LogH2)) = q11EdgeS004G002082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082F03LogY ^ 2) 1 4 q11EdgeS004G002082F03LogH2 q11EdgeS004G002082F03LogH1 q11EdgeS004G002082F03LogH2_exact hBridge32
theorem q11EdgeS004G002082F03LogH0_exact : hsum (q11EdgeS004G002082F03LogY ^ 2) 0 6 = q11EdgeS004G002082F03LogH0 := by
  have hBridge1 : q11EdgeS004G002082F03LogY = N3.frac (42339461521) (2241362717073) := rfl
  have hInt2 : (2241362717073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2241362717073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5023706829484861045687329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42339461521 : Int) * (42339461521 : Int) * (5023706829484861045687329 : Int) = (1792630001888239633441 : Int) * 2241362717073 * 2241362717073 := rfl
  have hBridge6 : (q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogY) = N3.frac (1792630001888239633441) (5023706829484861045687329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F03LogY ^ 2) = (q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogY) := pow_two q11EdgeS004G002082F03LogY
  have hBridge8 : (q11EdgeS004G002082F03LogY ^ 2) = N3.frac (1792630001888239633441) (5023706829484861045687329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082F03LogH0 = N3.frac (176009370773159315591603785527427456970505994951111304384789960555416096515076080293184824389774097186729857317357921101789204) (175988433397731078992204039260723184723870497945964449046389128878148773922810976999704845946600374114915965488307455762220695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082F03LogH1 = N3.frac (11679697096546712057402247614995426634759277856080770372353388633762202256335070201165554016724713949) (35031589097681724227505323693213598134380442111102715437683094399558561122066639992779135970275734455) := rfl
  have hInt19 : (5023706829484861045687329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35031589097681724227505323693213598134380442111102715437683094399558561122066639992779135970275734455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (175988433397731078992204039260723184723870497945964449046389128878148773922810976999704845946600374114915965488307455762220695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1792630001888239633441 : Int) * (11679697096546712057402247614995426634759277856080770372353388633762202256335070201165554016724713949 : Int) * (175988433397731078992204039260723184723870497945964449046389128878148773922810976999704845946600374114915965488307455762220695 : Int) = (20937375428236599399746266704272246635497005146855338400831677267322592265103293479978443173723071813891829050465339568509 : Int) * 5023706829484861045687329 * 35031589097681724227505323693213598134380442111102715437683094399558561122066639992779135970275734455 := rfl
  have hBridge23 : ((q11EdgeS004G002082F03LogY ^ 2) * q11EdgeS004G002082F03LogH1) = N3.frac (20937375428236599399746266704272246635497005146855338400831677267322592265103293479978443173723071813891829050465339568509) (175988433397731078992204039260723184723870497945964449046389128878148773922810976999704845946600374114915965488307455762220695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (175988433397731078992204039260723184723870497945964449046389128878148773922810976999704845946600374114915965488307455762220695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (175988433397731078992204039260723184723870497945964449046389128878148773922810976999704845946600374114915965488307455762220695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 175988433397731078992204039260723184723870497945964449046389128878148773922810976999704845946600374114915965488307455762220695 + (20937375428236599399746266704272246635497005146855338400831677267322592265103293479978443173723071813891829050465339568509 : Int) * 1) * (175988433397731078992204039260723184723870497945964449046389128878148773922810976999704845946600374114915965488307455762220695 : Int) = (176009370773159315591603785527427456970505994951111304384789960555416096515076080293184824389774097186729857317357921101789204 : Int) * 1 * 175988433397731078992204039260723184723870497945964449046389128878148773922810976999704845946600374114915965488307455762220695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G002082F03LogY ^ 2) * q11EdgeS004G002082F03LogH1)) = N3.frac (176009370773159315591603785527427456970505994951111304384789960555416096515076080293184824389774097186729857317357921101789204) (175988433397731078992204039260723184723870497945964449046389128878148773922810976999704845946600374114915965488307455762220695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (175988433397731078992204039260723184723870497945964449046389128878148773922810976999704845946600374114915965488307455762220695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (175988433397731078992204039260723184723870497945964449046389128878148773922810976999704845946600374114915965488307455762220695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (176009370773159315591603785527427456970505994951111304384789960555416096515076080293184824389774097186729857317357921101789204 : Int) * 175988433397731078992204039260723184723870497945964449046389128878148773922810976999704845946600374114915965488307455762220695 = (176009370773159315591603785527427456970505994951111304384789960555416096515076080293184824389774097186729857317357921101789204 : Int) * 175988433397731078992204039260723184723870497945964449046389128878148773922810976999704845946600374114915965488307455762220695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G002082F03LogY ^ 2) * q11EdgeS004G002082F03LogH1)) = q11EdgeS004G002082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082F03LogY ^ 2) 0 5 q11EdgeS004G002082F03LogH1 q11EdgeS004G002082F03LogH0 q11EdgeS004G002082F03LogH1_exact hBridge32
theorem q11EdgeS004G002082F03LogP0_exact : (q11EdgeS004G002082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G002082F03LogP0 := by
  have hBridge1 : q11EdgeS004G002082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G002082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G002082F03LogP1_exact : (q11EdgeS004G002082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G002082F03LogP1 := by
  have hBridge1 : q11EdgeS004G002082F03LogP1 = N3.frac (1792630001888239633441) (5023706829484861045687329) := rfl
  have hBridge2 : q11EdgeS004G002082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G002082F03LogY = N3.frac (42339461521) (2241362717073) := rfl
  have hInt4 : (2241362717073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2241362717073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5023706829484861045687329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42339461521 : Int) * (42339461521 : Int) * (5023706829484861045687329 : Int) = (1792630001888239633441 : Int) * 2241362717073 * 2241362717073 := rfl
  have hBridge8 : (q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogY) = N3.frac (1792630001888239633441) (5023706829484861045687329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F03LogY ^ 2) = (q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogY) := pow_two q11EdgeS004G002082F03LogY
  have hBridge10 : (q11EdgeS004G002082F03LogY ^ 2) = N3.frac (1792630001888239633441) (5023706829484861045687329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5023706829484861045687329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5023706829484861045687329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1792630001888239633441 : Int) * (5023706829484861045687329 : Int) = (1792630001888239633441 : Int) * 1 * 5023706829484861045687329 := rfl
  have hBridge15 : (q11EdgeS004G002082F03LogP0 * (q11EdgeS004G002082F03LogY ^ 2)) = N3.frac (1792630001888239633441) (5023706829484861045687329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5023706829484861045687329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5023706829484861045687329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1792630001888239633441 : Int) * 5023706829484861045687329 = (1792630001888239633441 : Int) * 5023706829484861045687329 := rfl
  have hBridge19 : (q11EdgeS004G002082F03LogP0 * (q11EdgeS004G002082F03LogY ^ 2)) = q11EdgeS004G002082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F03LogY ^ 2) 0 q11EdgeS004G002082F03LogP0 q11EdgeS004G002082F03LogP1 q11EdgeS004G002082F03LogP0_exact hBridge19
theorem q11EdgeS004G002082F03LogP2_exact : (q11EdgeS004G002082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G002082F03LogP2 := by
  have hBridge1 : q11EdgeS004G002082F03LogP2 = N3.frac (3213522323669830031756128573297402045500481) (25237630308612834733906121625764492139870031154241) := rfl
  have hBridge2 : q11EdgeS004G002082F03LogP1 = N3.frac (1792630001888239633441) (5023706829484861045687329) := rfl
  have hBridge3 : q11EdgeS004G002082F03LogY = N3.frac (42339461521) (2241362717073) := rfl
  have hInt4 : (2241362717073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2241362717073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5023706829484861045687329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42339461521 : Int) * (42339461521 : Int) * (5023706829484861045687329 : Int) = (1792630001888239633441 : Int) * 2241362717073 * 2241362717073 := rfl
  have hBridge8 : (q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogY) = N3.frac (1792630001888239633441) (5023706829484861045687329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F03LogY ^ 2) = (q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogY) := pow_two q11EdgeS004G002082F03LogY
  have hBridge10 : (q11EdgeS004G002082F03LogY ^ 2) = N3.frac (1792630001888239633441) (5023706829484861045687329) := hBridge9.trans hBridge8
  have hInt11 : (5023706829484861045687329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5023706829484861045687329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25237630308612834733906121625764492139870031154241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1792630001888239633441 : Int) * (1792630001888239633441 : Int) * (25237630308612834733906121625764492139870031154241 : Int) = (3213522323669830031756128573297402045500481 : Int) * 5023706829484861045687329 * 5023706829484861045687329 := rfl
  have hBridge15 : (q11EdgeS004G002082F03LogP1 * (q11EdgeS004G002082F03LogY ^ 2)) = N3.frac (3213522323669830031756128573297402045500481) (25237630308612834733906121625764492139870031154241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25237630308612834733906121625764492139870031154241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25237630308612834733906121625764492139870031154241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3213522323669830031756128573297402045500481 : Int) * 25237630308612834733906121625764492139870031154241 = (3213522323669830031756128573297402045500481 : Int) * 25237630308612834733906121625764492139870031154241 := rfl
  have hBridge19 : (q11EdgeS004G002082F03LogP1 * (q11EdgeS004G002082F03LogY ^ 2)) = q11EdgeS004G002082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F03LogY ^ 2) 1 q11EdgeS004G002082F03LogP1 q11EdgeS004G002082F03LogP2 q11EdgeS004G002082F03LogP1_exact hBridge19
theorem q11EdgeS004G002082F03LogP3_exact : (q11EdgeS004G002082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G002082F03LogP3 := by
  have hBridge1 : q11EdgeS004G002082F03LogP3 = N3.frac (5760656529148147624327779181424087435573879994103431846829185121) (126786455741392419191876827808140231656968129935750016099421576085058312289) := rfl
  have hBridge2 : q11EdgeS004G002082F03LogP2 = N3.frac (3213522323669830031756128573297402045500481) (25237630308612834733906121625764492139870031154241) := rfl
  have hBridge3 : q11EdgeS004G002082F03LogY = N3.frac (42339461521) (2241362717073) := rfl
  have hInt4 : (2241362717073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2241362717073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5023706829484861045687329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42339461521 : Int) * (42339461521 : Int) * (5023706829484861045687329 : Int) = (1792630001888239633441 : Int) * 2241362717073 * 2241362717073 := rfl
  have hBridge8 : (q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogY) = N3.frac (1792630001888239633441) (5023706829484861045687329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F03LogY ^ 2) = (q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogY) := pow_two q11EdgeS004G002082F03LogY
  have hBridge10 : (q11EdgeS004G002082F03LogY ^ 2) = N3.frac (1792630001888239633441) (5023706829484861045687329) := hBridge9.trans hBridge8
  have hInt11 : (25237630308612834733906121625764492139870031154241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5023706829484861045687329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (126786455741392419191876827808140231656968129935750016099421576085058312289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3213522323669830031756128573297402045500481 : Int) * (1792630001888239633441 : Int) * (126786455741392419191876827808140231656968129935750016099421576085058312289 : Int) = (5760656529148147624327779181424087435573879994103431846829185121 : Int) * 25237630308612834733906121625764492139870031154241 * 5023706829484861045687329 := rfl
  have hBridge15 : (q11EdgeS004G002082F03LogP2 * (q11EdgeS004G002082F03LogY ^ 2)) = N3.frac (5760656529148147624327779181424087435573879994103431846829185121) (126786455741392419191876827808140231656968129935750016099421576085058312289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (126786455741392419191876827808140231656968129935750016099421576085058312289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (126786455741392419191876827808140231656968129935750016099421576085058312289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5760656529148147624327779181424087435573879994103431846829185121 : Int) * 126786455741392419191876827808140231656968129935750016099421576085058312289 = (5760656529148147624327779181424087435573879994103431846829185121 : Int) * 126786455741392419191876827808140231656968129935750016099421576085058312289 := rfl
  have hBridge19 : (q11EdgeS004G002082F03LogP2 * (q11EdgeS004G002082F03LogY ^ 2)) = q11EdgeS004G002082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F03LogY ^ 2) 2 q11EdgeS004G002082F03LogP2 q11EdgeS004G002082F03LogP3 q11EdgeS004G002082F03LogP2_exact hBridge19
theorem q11EdgeS004G002082F03LogP4_exact : (q11EdgeS004G002082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G002082F03LogP4 := by
  have hBridge1 : q11EdgeS004G002082F03LogP4 = N3.frac (10326725724724343848776908396141102595198614389545591895121389515355096171017771231361) (636937983594213167772824067149338147897826220201867553412419898173792020401211636232347926732286081) := rfl
  have hBridge2 : q11EdgeS004G002082F03LogP3 = N3.frac (5760656529148147624327779181424087435573879994103431846829185121) (126786455741392419191876827808140231656968129935750016099421576085058312289) := rfl
  have hBridge3 : q11EdgeS004G002082F03LogY = N3.frac (42339461521) (2241362717073) := rfl
  have hInt4 : (2241362717073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2241362717073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5023706829484861045687329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42339461521 : Int) * (42339461521 : Int) * (5023706829484861045687329 : Int) = (1792630001888239633441 : Int) * 2241362717073 * 2241362717073 := rfl
  have hBridge8 : (q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogY) = N3.frac (1792630001888239633441) (5023706829484861045687329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F03LogY ^ 2) = (q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogY) := pow_two q11EdgeS004G002082F03LogY
  have hBridge10 : (q11EdgeS004G002082F03LogY ^ 2) = N3.frac (1792630001888239633441) (5023706829484861045687329) := hBridge9.trans hBridge8
  have hInt11 : (126786455741392419191876827808140231656968129935750016099421576085058312289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5023706829484861045687329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (636937983594213167772824067149338147897826220201867553412419898173792020401211636232347926732286081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5760656529148147624327779181424087435573879994103431846829185121 : Int) * (1792630001888239633441 : Int) * (636937983594213167772824067149338147897826220201867553412419898173792020401211636232347926732286081 : Int) = (10326725724724343848776908396141102595198614389545591895121389515355096171017771231361 : Int) * 126786455741392419191876827808140231656968129935750016099421576085058312289 * 5023706829484861045687329 := rfl
  have hBridge15 : (q11EdgeS004G002082F03LogP3 * (q11EdgeS004G002082F03LogY ^ 2)) = N3.frac (10326725724724343848776908396141102595198614389545591895121389515355096171017771231361) (636937983594213167772824067149338147897826220201867553412419898173792020401211636232347926732286081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (636937983594213167772824067149338147897826220201867553412419898173792020401211636232347926732286081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (636937983594213167772824067149338147897826220201867553412419898173792020401211636232347926732286081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10326725724724343848776908396141102595198614389545591895121389515355096171017771231361 : Int) * 636937983594213167772824067149338147897826220201867553412419898173792020401211636232347926732286081 = (10326725724724343848776908396141102595198614389545591895121389515355096171017771231361 : Int) * 636937983594213167772824067149338147897826220201867553412419898173792020401211636232347926732286081 := rfl
  have hBridge19 : (q11EdgeS004G002082F03LogP3 * (q11EdgeS004G002082F03LogY ^ 2)) = q11EdgeS004G002082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F03LogY ^ 2) 3 q11EdgeS004G002082F03LogP3 q11EdgeS004G002082F03LogP4 q11EdgeS004G002082F03LogP3_exact hBridge19
theorem q11EdgeS004G002082F03LogP5_exact : (q11EdgeS004G002082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G002082F03LogP5 := by
  have hBridge1 : q11EdgeS004G002082F03LogP5 = N3.frac (18511998355411933310732189397958177391345602896402519840458132909512399103724274677388568427801889843543201) (3199789698140565072585527986558603358615827235381171800843438706875432253142017763630997199029097711180290281605590104767649) := rfl
  have hBridge2 : q11EdgeS004G002082F03LogP4 = N3.frac (10326725724724343848776908396141102595198614389545591895121389515355096171017771231361) (636937983594213167772824067149338147897826220201867553412419898173792020401211636232347926732286081) := rfl
  have hBridge3 : q11EdgeS004G002082F03LogY = N3.frac (42339461521) (2241362717073) := rfl
  have hInt4 : (2241362717073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2241362717073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5023706829484861045687329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42339461521 : Int) * (42339461521 : Int) * (5023706829484861045687329 : Int) = (1792630001888239633441 : Int) * 2241362717073 * 2241362717073 := rfl
  have hBridge8 : (q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogY) = N3.frac (1792630001888239633441) (5023706829484861045687329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F03LogY ^ 2) = (q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogY) := pow_two q11EdgeS004G002082F03LogY
  have hBridge10 : (q11EdgeS004G002082F03LogY ^ 2) = N3.frac (1792630001888239633441) (5023706829484861045687329) := hBridge9.trans hBridge8
  have hInt11 : (636937983594213167772824067149338147897826220201867553412419898173792020401211636232347926732286081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5023706829484861045687329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3199789698140565072585527986558603358615827235381171800843438706875432253142017763630997199029097711180290281605590104767649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10326725724724343848776908396141102595198614389545591895121389515355096171017771231361 : Int) * (1792630001888239633441 : Int) * (3199789698140565072585527986558603358615827235381171800843438706875432253142017763630997199029097711180290281605590104767649 : Int) = (18511998355411933310732189397958177391345602896402519840458132909512399103724274677388568427801889843543201 : Int) * 636937983594213167772824067149338147897826220201867553412419898173792020401211636232347926732286081 * 5023706829484861045687329 := rfl
  have hBridge15 : (q11EdgeS004G002082F03LogP4 * (q11EdgeS004G002082F03LogY ^ 2)) = N3.frac (18511998355411933310732189397958177391345602896402519840458132909512399103724274677388568427801889843543201) (3199789698140565072585527986558603358615827235381171800843438706875432253142017763630997199029097711180290281605590104767649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3199789698140565072585527986558603358615827235381171800843438706875432253142017763630997199029097711180290281605590104767649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3199789698140565072585527986558603358615827235381171800843438706875432253142017763630997199029097711180290281605590104767649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18511998355411933310732189397958177391345602896402519840458132909512399103724274677388568427801889843543201 : Int) * 3199789698140565072585527986558603358615827235381171800843438706875432253142017763630997199029097711180290281605590104767649 = (18511998355411933310732189397958177391345602896402519840458132909512399103724274677388568427801889843543201 : Int) * 3199789698140565072585527986558603358615827235381171800843438706875432253142017763630997199029097711180290281605590104767649 := rfl
  have hBridge19 : (q11EdgeS004G002082F03LogP4 * (q11EdgeS004G002082F03LogY ^ 2)) = q11EdgeS004G002082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F03LogY ^ 2) 4 q11EdgeS004G002082F03LogP4 q11EdgeS004G002082F03LogP5 q11EdgeS004G002082F03LogP4_exact hBridge19
theorem q11EdgeS004G002082F03LogP6_exact : (q11EdgeS004G002082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G002082F03LogP6 := by
  have hBridge1 : q11EdgeS004G002082F03LogP6 = N3.frac (33185163646817182999701268473675854397167803471460923960450704758714606691874197820587890775496290769467234560169074696887784641) (16074805359464058736086774824062652303595356013540901228679844842121825267947401996035475706244888565136744913365790523966532174580011417453048419521) := rfl
  have hBridge2 : q11EdgeS004G002082F03LogP5 = N3.frac (18511998355411933310732189397958177391345602896402519840458132909512399103724274677388568427801889843543201) (3199789698140565072585527986558603358615827235381171800843438706875432253142017763630997199029097711180290281605590104767649) := rfl
  have hBridge3 : q11EdgeS004G002082F03LogY = N3.frac (42339461521) (2241362717073) := rfl
  have hInt4 : (2241362717073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2241362717073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5023706829484861045687329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42339461521 : Int) * (42339461521 : Int) * (5023706829484861045687329 : Int) = (1792630001888239633441 : Int) * 2241362717073 * 2241362717073 := rfl
  have hBridge8 : (q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogY) = N3.frac (1792630001888239633441) (5023706829484861045687329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F03LogY ^ 2) = (q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogY) := pow_two q11EdgeS004G002082F03LogY
  have hBridge10 : (q11EdgeS004G002082F03LogY ^ 2) = N3.frac (1792630001888239633441) (5023706829484861045687329) := hBridge9.trans hBridge8
  have hInt11 : (3199789698140565072585527986558603358615827235381171800843438706875432253142017763630997199029097711180290281605590104767649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5023706829484861045687329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16074805359464058736086774824062652303595356013540901228679844842121825267947401996035475706244888565136744913365790523966532174580011417453048419521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18511998355411933310732189397958177391345602896402519840458132909512399103724274677388568427801889843543201 : Int) * (1792630001888239633441 : Int) * (16074805359464058736086774824062652303595356013540901228679844842121825267947401996035475706244888565136744913365790523966532174580011417453048419521 : Int) = (33185163646817182999701268473675854397167803471460923960450704758714606691874197820587890775496290769467234560169074696887784641 : Int) * 3199789698140565072585527986558603358615827235381171800843438706875432253142017763630997199029097711180290281605590104767649 * 5023706829484861045687329 := rfl
  have hBridge15 : (q11EdgeS004G002082F03LogP5 * (q11EdgeS004G002082F03LogY ^ 2)) = N3.frac (33185163646817182999701268473675854397167803471460923960450704758714606691874197820587890775496290769467234560169074696887784641) (16074805359464058736086774824062652303595356013540901228679844842121825267947401996035475706244888565136744913365790523966532174580011417453048419521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16074805359464058736086774824062652303595356013540901228679844842121825267947401996035475706244888565136744913365790523966532174580011417453048419521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16074805359464058736086774824062652303595356013540901228679844842121825267947401996035475706244888565136744913365790523966532174580011417453048419521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33185163646817182999701268473675854397167803471460923960450704758714606691874197820587890775496290769467234560169074696887784641 : Int) * 16074805359464058736086774824062652303595356013540901228679844842121825267947401996035475706244888565136744913365790523966532174580011417453048419521 = (33185163646817182999701268473675854397167803471460923960450704758714606691874197820587890775496290769467234560169074696887784641 : Int) * 16074805359464058736086774824062652303595356013540901228679844842121825267947401996035475706244888565136744913365790523966532174580011417453048419521 := rfl
  have hBridge19 : (q11EdgeS004G002082F03LogP5 * (q11EdgeS004G002082F03LogY ^ 2)) = q11EdgeS004G002082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F03LogY ^ 2) 5 q11EdgeS004G002082F03LogP5 q11EdgeS004G002082F03LogP6 q11EdgeS004G002082F03LogP5_exact hBridge19
def q11EdgeS004G002082F03LogPositive : QI := ⟨((963040383185 : Rat) / 274877906944), ((1926080766371 : Rat) / 549755813888)⟩
theorem q11EdgeS004G002082F03LogPositive_exact : logPos q11EdgeS004G002082F03LogArgument q11EdgeS004G002082F03LogK = q11EdgeS004G002082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G002082F03LogArgument q11EdgeS004G002082F03LogK q11EdgeS004G002082F03LogDown q11EdgeS004G002082F03LogUp q11EdgeS004G002082F03LogY q11EdgeS004G002082F03LogH0 q11EdgeS004G002082F03LogP6 q11EdgeS004G002082F03LogPositive
    q11EdgeS004G002082F03LogDown_exact q11EdgeS004G002082F03LogUp_exact q11EdgeS004G002082F03LogY_exact q11EdgeS004G002082F03LogH0_exact q11EdgeS004G002082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082F03LogDown = N3.frac (1141851089297) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G002082F03LogUp = N3.frac (570925544649) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G002082F03LogY = N3.frac (42339461521) (2241362717073) := rfl
  have hBridge7 : q11EdgeS004G002082F03LogH0 = N3.frac (176009370773159315591603785527427456970505994951111304384789960555416096515076080293184824389774097186729857317357921101789204) (175988433397731078992204039260723184723870497945964449046389128878148773922810976999704845946600374114915965488307455762220695) := rfl
  have hBridge8 : q11EdgeS004G002082F03LogP6 = N3.frac (33185163646817182999701268473675854397167803471460923960450704758714606691874197820587890775496290769467234560169074696887784641) (16074805359464058736086774824062652303595356013540901228679844842121825267947401996035475706244888565136744913365790523966532174580011417453048419521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1141851089297 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1141851089296 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G002082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2241362717073 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2241362717072 rfl
  have hInt15 : (0 : Int) * 2241362717073 ≤ (42339461521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42339461521 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G002082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2241362717073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (175988433397731078992204039260723184723870497945964449046389128878148773922810976999704845946600374114915965488307455762220695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (394453913253759228483342436022220083563620066517152343050078201721977104257955220181848163029917105193526345943939896259214727169470425735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42339461521 : Int) * (176009370773159315591603785527427456970505994951111304384789960555416096515076080293184824389774097186729857317357921101789204 : Int) * (394453913253759228483342436022220083563620066517152343050078201721977104257955220181848163029917105193526345943939896259214727169470425735 : Int) = (7452141981185600862093403828016451504521621805132397348187933112603147606544085897960805270791982693720063145710095985873757927011219284 : Int) * 2241362717073 * 175988433397731078992204039260723184723870497945964449046389128878148773922810976999704845946600374114915965488307455762220695 := rfl
  have hBridge21 : (q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogH0) = N3.frac (7452141981185600862093403828016451504521621805132397348187933112603147606544085897960805270791982693720063145710095985873757927011219284) (394453913253759228483342436022220083563620066517152343050078201721977104257955220181848163029917105193526345943939896259214727169470425735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (394453913253759228483342436022220083563620066517152343050078201721977104257955220181848163029917105193526345943939896259214727169470425735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (394453913253759228483342436022220083563620066517152343050078201721977104257955220181848163029917105193526345943939896259214727169470425735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (7452141981185600862093403828016451504521621805132397348187933112603147606544085897960805270791982693720063145710095985873757927011219284 : Int) * (394453913253759228483342436022220083563620066517152343050078201721977104257955220181848163029917105193526345943939896259214727169470425735 : Int) = (14904283962371201724186807656032903009043243610264794696375866225206295213088171795921610541583965387440126291420191971747515854022438568 : Int) * 1 * 394453913253759228483342436022220083563620066517152343050078201721977104257955220181848163029917105193526345943939896259214727169470425735 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogH0)) = N3.frac (14904283962371201724186807656032903009043243610264794696375866225206295213088171795921610541583965387440126291420191971747515854022438568) (394453913253759228483342436022220083563620066517152343050078201721977104257955220181848163029917105193526345943939896259214727169470425735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2241362717073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (16074805359464058736086774824062652303595356013540901228679844842121825267947401996035475706244888565136744913365790523966532174580011417453048419521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (36029469416907985143803915855162597907569369641254784157530981148170239001040735195485457403047127028273002920812460242326182880134129573257926658984216933182033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42339461521 : Int) * (33185163646817182999701268473675854397167803471460923960450704758714606691874197820587890775496290769467234560169074696887784641 : Int) * (36029469416907985143803915855162597907569369641254784157530981148170239001040735195485457403047127028273002920812460242326182880134129573257926658984216933182033 : Int) = (1405041959292504153737467211036089238675684866460010011678609539948928679451256701997523063087676052712085459330559897383055096262554298961 : Int) * 2241362717073 * 16074805359464058736086774824062652303595356013540901228679844842121825267947401996035475706244888565136744913365790523966532174580011417453048419521 := rfl
  have hBridge31 : (q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogP6) = N3.frac (1405041959292504153737467211036089238675684866460010011678609539948928679451256701997523063087676052712085459330559897383055096262554298961) (36029469416907985143803915855162597907569369641254784157530981148170239001040735195485457403047127028273002920812460242326182880134129573257926658984216933182033) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2241362717073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2241362717073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5023706829484861045687329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (42339461521 : Int) * (42339461521 : Int) * (5023706829484861045687329 : Int) = (1792630001888239633441 : Int) * 2241362717073 * 2241362717073 := rfl
  have hBridge36 : (q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogY) = N3.frac (1792630001888239633441) (5023706829484861045687329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G002082F03LogY ^ 2) = (q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogY) := pow_two q11EdgeS004G002082F03LogY
  have hBridge38 : (q11EdgeS004G002082F03LogY ^ 2) = N3.frac (1792630001888239633441) (5023706829484861045687329) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5023706829484861045687329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5023706829484861045687329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5023706829484861045687329 - (1792630001888239633441 : Int) * 1) * (5023706829484861045687329 : Int) = (5021914199482972806053888 : Int) * 1 * 5023706829484861045687329 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G002082F03LogY ^ 2)) = N3.frac (5021914199482972806053888) (5023706829484861045687329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (36029469416907985143803915855162597907569369641254784157530981148170239001040735195485457403047127028273002920812460242326182880134129573257926658984216933182033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5023706829484861045687329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (36016612872921423145288866028102722091639047294262787045746886576087822605332883763327413357997005469709282902336883424125046201530245155933666246071926994763776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5021914199482972806053888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1405041959292504153737467211036089238675684866460010011678609539948928679451256701997523063087676052712085459330559897383055096262554298961 : Int) * 5023706829484861045687329 * (36016612872921423145288866028102722091639047294262787045746886576087822605332883763327413357997005469709282902336883424125046201530245155933666246071926994763776 : Int) = (1405041959292504153737467211036089238675684866460010011678609539948928679451256701997523063087676052712085459330559897383055096262554298961 : Int) * 36029469416907985143803915855162597907569369641254784157530981148170239001040735195485457403047127028273002920812460242326182880134129573257926658984216933182033 * (5021914199482972806053888 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogP6) / ((1 : Rat) - (q11EdgeS004G002082F03LogY ^ 2))) = N3.frac (1405041959292504153737467211036089238675684866460010011678609539948928679451256701997523063087676052712085459330559897383055096262554298961) (36016612872921423145288866028102722091639047294262787045746886576087822605332883763327413357997005469709282902336883424125046201530245155933666246071926994763776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (36016612872921423145288866028102722091639047294262787045746886576087822605332883763327413357997005469709282902336883424125046201530245155933666246071926994763776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (18008306436460711572644433014051361045819523647131393522873443288043911302666441881663706678998502734854641451168441712062523100765122577966833123035963497381888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1405041959292504153737467211036089238675684866460010011678609539948928679451256701997523063087676052712085459330559897383055096262554298961 : Int) * (18008306436460711572644433014051361045819523647131393522873443288043911302666441881663706678998502734854641451168441712062523100765122577966833123035963497381888 : Int) = (1405041959292504153737467211036089238675684866460010011678609539948928679451256701997523063087676052712085459330559897383055096262554298961 : Int) * 1 * 36016612872921423145288866028102722091639047294262787045746886576087822605332883763327413357997005469709282902336883424125046201530245155933666246071926994763776 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogP6) / ((1 : Rat) - (q11EdgeS004G002082F03LogY ^ 2)))) = N3.frac (1405041959292504153737467211036089238675684866460010011678609539948928679451256701997523063087676052712085459330559897383055096262554298961) (18008306436460711572644433014051361045819523647131393522873443288043911302666441881663706678998502734854641451168441712062523100765122577966833123035963497381888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS004G002082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G002082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G002082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G002082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((570925544649 : Int) * 1099511627776 - (1141851089297 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G002082F03LogUp - q11EdgeS004G002082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1141851089297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1141851089297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1141851089297 : Int) = (1 : Int) * 1099511627776 * (1141851089297 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G002082F03LogUp - q11EdgeS004G002082F03LogDown) / q11EdgeS004G002082F03LogDown) = N3.frac (1) (1141851089297) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (394453913253759228483342436022220083563620066517152343050078201721977104257955220181848163029917105193526345943939896259214727169470425735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (18008306436460711572644433014051361045819523647131393522873443288043911302666441881663706678998502734854641451168441712062523100765122577966833123035963497381888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (330152284668446378831814605257608285840024600197408881252679793614138373882218101163834622448305883472335093271421431387812923514027247262725273922325997452001280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((14904283962371201724186807656032903009043243610264794696375866225206295213088171795921610541583965387440126291420191971747515854022438568 : Int) * 18008306436460711572644433014051361045819523647131393522873443288043911302666441881663706678998502734854641451168441712062523100765122577966833123035963497381888 - (1405041959292504153737467211036089238675684866460010011678609539948928679451256701997523063087676052712085459330559897383055096262554298961 : Int) * 394453913253759228483342436022220083563620066517152343050078201721977104257955220181848163029917105193526345943939896259214727169470425735) * (330152284668446378831814605257608285840024600197408881252679793614138373882218101163834622448305883472335093271421431387812923514027247262725273922325997452001280 : Int) = (12474672543959713915793806040879694675953740297293764106406335285194990655262564756428193868186362082289498357490056875197714112835359280175420774650377000777779 : Int) * 394453913253759228483342436022220083563620066517152343050078201721977104257955220181848163029917105193526345943939896259214727169470425735 * 18008306436460711572644433014051361045819523647131393522873443288043911302666441881663706678998502734854641451168441712062523100765122577966833123035963497381888 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogP6) / ((1 : Rat) - (q11EdgeS004G002082F03LogY ^ 2))))) = N3.frac (12474672543959713915793806040879694675953740297293764106406335285194990655262564756428193868186362082289498357490056875197714112835359280175420774650377000777779) (330152284668446378831814605257608285840024600197408881252679793614138373882218101163834622448305883472335093271421431387812923514027247262725273922325997452001280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G002082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (330152284668446378831814605257608285840024600197408881252679793614138373882218101163834622448305883472335093271421431387812923514027247262725273922325997452001280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (6297155087822845055233280282165685383606426242778947472623439667017714955944406531597797821966283482977582803181103351360567541389985032324319342085380505600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((12474672543959713915793806040879694675953740297293764106406335285194990655262564756428193868186362082289498357490056875197714112835359280175420774650377000777779 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 330152284668446378831814605257608285840024600197408881252679793614138373882218101163834622448305883472335093271421431387812923514027247262725273922325997452001280) * (6297155087822845055233280282165685383606426242778947472623439667017714955944406531597797821966283482977582803181103351360567541389985032324319342085380505600000000000000000000 : Int) = (22062211969580651134972135732360260386885539762973376912017914651714002391146665037849824092913320236182173690414330605930250671932667915280262832375845849208864236449662240551 : Int) * 330152284668446378831814605257608285840024600197408881252679793614138373882218101163834622448305883472335093271421431387812923514027247262725273922325997452001280 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogP6) / ((1 : Rat) - (q11EdgeS004G002082F03LogY ^ 2))))) + ((q11EdgeS004G002082F03LogK : Rat) * L2.lo)) = N3.frac (22062211969580651134972135732360260386885539762973376912017914651714002391146665037849824092913320236182173690414330605930250671932667915280262832375845849208864236449662240551) (6297155087822845055233280282165685383606426242778947472623439667017714955944406531597797821966283482977582803181103351360567541389985032324319342085380505600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (394453913253759228483342436022220083563620066517152343050078201721977104257955220181848163029917105193526345943939896259214727169470425735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (18008306436460711572644433014051361045819523647131393522873443288043911302666441881663706678998502734854641451168441712062523100765122577966833123035963497381888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (990456854005339136495443815772824857520073800592226643758039380842415121646654303491503867344917650417005279814264294163438770542081741788175821766977992356003840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((14904283962371201724186807656032903009043243610264794696375866225206295213088171795921610541583965387440126291420191971747515854022438568 : Int) * 18008306436460711572644433014051361045819523647131393522873443288043911302666441881663706678998502734854641451168441712062523100765122577966833123035963497381888 + (1405041959292504153737467211036089238675684866460010011678609539948928679451256701997523063087676052712085459330559897383055096262554298961 : Int) * 394453913253759228483342436022220083563620066517152343050078201721977104257955220181848163029917105193526345943939896259214727169470425735) * (990456854005339136495443815772824857520073800592226643758039380842415121646654303491503867344917650417005279814264294163438770542081741788175821766977992356003840 : Int) = (37424017631879141747535972738161259484772342285095262135473331190895573067072341318678963759298724484088222609409814991391471739032439429238398384540011975219047 : Int) * 394453913253759228483342436022220083563620066517152343050078201721977104257955220181848163029917105193526345943939896259214727169470425735 * 18008306436460711572644433014051361045819523647131393522873443288043911302666441881663706678998502734854641451168441712062523100765122577966833123035963497381888 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogP6) / ((1 : Rat) - (q11EdgeS004G002082F03LogY ^ 2))))) = N3.frac (37424017631879141747535972738161259484772342285095262135473331190895573067072341318678963759298724484088222609409814991391471739032439429238398384540011975219047) (990456854005339136495443815772824857520073800592226643758039380842415121646654303491503867344917650417005279814264294163438770542081741788175821766977992356003840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (990456854005339136495443815772824857520073800592226643758039380842415121646654303491503867344917650417005279814264294163438770542081741788175821766977992356003840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1141851089297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (990456854005339136495443815772824857520073800592226643758039380842415121646654303491503867344917650417005279814264294163438770542081741788175821766977992356003840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((37424017631879141747535972738161259484772342285095262135473331190895573067072341318678963759298724484088222609409814991391471739032439429238398384540011975219047 : Int) * 1141851089297 + (1 : Int) * 990456854005339136495443815772824857520073800592226643758039380842415121646654303491503867344917650417005279814264294163438770542081741788175821766977992356003840) * (990456854005339136495443815772824857520073800592226643758039380842415121646654303491503867344917650417005279814264294163438770542081741788175821766977992356003840 : Int) = (37424017632746555076024480557883062975836358970263971419856314326357900755591193182870298168777645205010421770445174943644197040189794945057630706163575117649767 : Int) * 990456854005339136495443815772824857520073800592226643758039380842415121646654303491503867344917650417005279814264294163438770542081741788175821766977992356003840 * 1141851089297 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogP6) / ((1 : Rat) - (q11EdgeS004G002082F03LogY ^ 2))))) + ((q11EdgeS004G002082F03LogUp - q11EdgeS004G002082F03LogDown) / q11EdgeS004G002082F03LogDown)) = N3.frac (37424017632746555076024480557883062975836358970263971419856314326357900755591193182870298168777645205010421770445174943644197040189794945057630706163575117649767) (990456854005339136495443815772824857520073800592226643758039380842415121646654303491503867344917650417005279814264294163438770542081741788175821766977992356003840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G002082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (990456854005339136495443815772824857520073800592226643758039380842415121646654303491503867344917650417005279814264294163438770542081741788175821766977992356003840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (18891465263468535165699840846497056150819278728336842417870319001053144867833219594793393465898850448932748409543310054081702624169955096972958026256141516800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((37424017632746555076024480557883062975836358970263971419856314326357900755591193182870298168777645205010421770445174943644197040189794945057630706163575117649767 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 990456854005339136495443815772824857520073800592226643758039380842415121646654303491503867344917650417005279814264294163438770542081741788175821766977992356003840) * (18891465263468535165699840846497056150819278728336842417870319001053144867833219594793393465898850448932748409543310054081702624169955096972958026256141516800000000000000000000 : Int) = (66186635908758498001275571372214880637098047609943057131245655222875277093953027946988303458787030839382997321599658241018750388844021174722406276571714275384186037993451022987 : Int) * 990456854005339136495443815772824857520073800592226643758039380842415121646654303491503867344917650417005279814264294163438770542081741788175821766977992356003840 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogP6) / ((1 : Rat) - (q11EdgeS004G002082F03LogY ^ 2))))) + ((q11EdgeS004G002082F03LogUp - q11EdgeS004G002082F03LogDown) / q11EdgeS004G002082F03LogDown)) + ((q11EdgeS004G002082F03LogK : Rat) * L2.hi)) = N3.frac (66186635908758498001275571372214880637098047609943057131245655222875277093953027946988303458787030839382997321599658241018750388844021174722406276571714275384186037993451022987) (18891465263468535165699840846497056150819278728336842417870319001053144867833219594793393465898850448932748409543310054081702624169955096972958026256141516800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (6297155087822845055233280282165685383606426242778947472623439667017714955944406531597797821966283482977582803181103351360567541389985032324319342085380505600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3852161532740 : Int) * 6297155087822845055233280282165685383606426242778947472623439667017714955944406531597797821966283482977582803181103351360567541389985032324319342085380505600000000000000000000 ≤ (22062211969580651134972135732360260386885539762973376912017914651714002391146665037849824092913320236182173690414330605930250671932667915280262832375845849208864236449662240551 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3632607972231909485257482493785563486121209139335139029226808078399287930648640360115176569151495859036898622311690379267323196141808485830746690279205082959481193633285144576 rfl
  have hInt114 : (22062211969580651134972135732360260386885539762973376912017914651714002391146665037849824092913320236182173690414330605930250671932667915280262832375845849208864236449662240551 : Int) * 1099511627776 < ((3852161532740 : Int)+1) * 6297155087822845055233280282165685383606426242778947472623439667017714955944406531597797821966283482977582803181103351360567541389985032324319342085380505600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2664547115590935569975797788380121897485217103443808443396631588618427025295766171482621252814787623940684180869412972093244345248176546493572651806175422640518806366714855423 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogP6) / ((1 : Rat) - (q11EdgeS004G002082F03LogY ^ 2))))) + ((q11EdgeS004G002082F03LogK : Rat) * L2.lo))) = N3.frac (3852161532740) 1099511627776 := root129_rdn_cert (3852161532740 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (18891465263468535165699840846497056150819278728336842417870319001053144867833219594793393465898850448932748409543310054081702624169955096972958026256141516800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3852161532742 : Int)-1) * 18891465263468535165699840846497056150819278728336842417870319001053144867833219594793393465898850448932748409543310054081702624169955096972958026256141516800000000000000000000 < (66186635908758498001275571372214880637098047609943057131245655222875277093953027946988303458787030839382997321599658241018750388844021174722406276571714275384186037993451022987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10197334726988678626590665060883851477888830882162792563773461328607582640975455985969148097198931633801147033851988609826573547949350241448588505550116854191515112168763686911 rfl
  have hInt118 : (66186635908758498001275571372214880637098047609943057131245655222875277093953027946988303458787030839382997321599658241018750388844021174722406276571714275384186037993451022987 : Int) * 1099511627776 ≤ (3852161532742 : Int) * 18891465263468535165699840846497056150819278728336842417870319001053144867833219594793393465898850448932748409543310054081702624169955096972958026256141516800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8694130536479856539109175785613204672930447846174049854096857672445562226857763608824245368699918815131601375691321444255129076220604855524369520706024662608484887831236313088 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogP6) / ((1 : Rat) - (q11EdgeS004G002082F03LogY ^ 2))))) + ((q11EdgeS004G002082F03LogUp - q11EdgeS004G002082F03LogDown) / q11EdgeS004G002082F03LogDown)) + ((q11EdgeS004G002082F03LogK : Rat) * L2.hi))) = N3.frac (3852161532742) 1099511627776 := root129_rup_cert (3852161532742 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G002082F03LogPositive.lo = N3.frac (963040383185) (274877906944) := rfl
  have hBridge121 : q11EdgeS004G002082F03LogPositive.hi = N3.frac (1926080766371) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3852161532740 : Int) * 274877906944 = (963040383185 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogP6) / ((1 : Rat) - (q11EdgeS004G002082F03LogY ^ 2))))) + ((q11EdgeS004G002082F03LogK : Rat) * L2.lo))) = q11EdgeS004G002082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3852161532742 : Int) * 549755813888 = (1926080766371 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G002082F03LogY * q11EdgeS004G002082F03LogP6) / ((1 : Rat) - (q11EdgeS004G002082F03LogY ^ 2))))) + ((q11EdgeS004G002082F03LogUp - q11EdgeS004G002082F03LogDown) / q11EdgeS004G002082F03LogDown)) + ((q11EdgeS004G002082F03LogK : Rat) * L2.hi))) = q11EdgeS004G002082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G002082F03LogValue : QI := ⟨((963040383185 : Rat) / 274877906944), ((1926080766371 : Rat) / 549755813888)⟩
theorem q11EdgeS004G002082F03LogValue_exact : logI q11EdgeS004G002082F03LogArgument = q11EdgeS004G002082F03LogValue := by
  refine q11LogI082_exact q11EdgeS004G002082F03LogArgument q11EdgeS004G002082F03LogK q11EdgeS004G002082F03LogPositive q11EdgeS004G002082F03LogValue q11EdgeS004G002082F03LogK_exact q11EdgeS004G002082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082F03LogArgument = N3.frac (1525349817100519969086186648299322303756121) (45899698416464698554626229918678025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (45899698416464698554626229918678025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45899698416464698554626229918678024999999 rfl
  have hInt7 : (0 : Int) * 45899698416464698554626229918678025000000 < (1525349817100519969086186648299322303756121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1525349817100519969086186648299322303756120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G002082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G002082F03LogPositive.lo = N3.frac (963040383185) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G002082F03LogPositive.hi = N3.frac (1926080766371) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G002082F03LogValue.lo = N3.frac (963040383185) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G002082F03LogValue.hi = N3.frac (1926080766371) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (963040383185 : Int) * 274877906944 = (963040383185 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G002082F03LogPositive.lo = q11EdgeS004G002082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1926080766371 : Int) * 549755813888 = (1926080766371 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G002082F03LogPositive.hi = q11EdgeS004G002082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G002082F03AtanMagnitude : Rat := ((1228988350785294804261 : Rat) / 122218864070000000000)
def q11EdgeS004G002082F03AtanReduced : Rat := ((122218864070000000000 : Rat) / 1228988350785294804261)
def q11EdgeS004G002082F03AtanRatio : Rat := ((122218864070000000000 : Rat) / 1228988350785294804261)
def q11EdgeS004G002082F03AtanDown : Rat := ((13667853533 : Rat) / 137438953472)
def q11EdgeS004G002082F03AtanUp : Rat := ((109342828265 : Rat) / 1099511627776)
def q11EdgeS004G002082F03AtanIndex : Nat := 0
theorem q11EdgeS004G002082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G002082F03AtanArgument = q11EdgeS004G002082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G002082F03AtanArgument = N3.frac (1228988350785294804261) (122218864070000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt5 : (0 : Int) * 122218864070000000000 ≤ (1228988350785294804261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1228988350785294804261 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G002082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G002082F03AtanMagnitude = N3.frac (1228988350785294804261) (122218864070000000000) := rfl
  have hInt8 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1228988350785294804261 : Int) * 122218864070000000000 = (1228988350785294804261 : Int) * 122218864070000000000 := rfl
  have hBridge11 : q11EdgeS004G002082F03AtanArgument = q11EdgeS004G002082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G002082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G002082F03AtanMagnitude = q11EdgeS004G002082F03AtanReduced := by
  have hBridge1 : q11EdgeS004G002082F03AtanMagnitude = N3.frac (1228988350785294804261) (122218864070000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt5 : (1 : Int) * 122218864070000000000 < (1228988350785294804261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1106769486715294804260 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G002082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1228988350785294804261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1228988350785294804261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 122218864070000000000 * (1228988350785294804261 : Int) = (122218864070000000000 : Int) * 1 * (1228988350785294804261 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G002082F03AtanMagnitude) = N3.frac (122218864070000000000) (1228988350785294804261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G002082F03AtanReduced = N3.frac (122218864070000000000) (1228988350785294804261) := rfl
  have hInt14 : (1228988350785294804261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1228988350785294804261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (122218864070000000000 : Int) * 1228988350785294804261 = (122218864070000000000 : Int) * 1228988350785294804261 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G002082F03AtanMagnitude) = q11EdgeS004G002082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G002082F03AtanIndex_exact : atIdx q11EdgeS004G002082F03AtanReduced = q11EdgeS004G002082F03AtanIndex := by
  have hBridge1 : q11EdgeS004G002082F03AtanReduced = N3.frac (122218864070000000000) (1228988350785294804261) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1228988350785294804261 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1228988350785294804260 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (122218864070000000000 : Int) * 8 < (1 : Int) * 1228988350785294804261 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251237438225294804260 rfl
  have hBridge13 : q11EdgeS004G002082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G002082F03AtanIndex]
theorem q11EdgeS004G002082F03AtanRatio_exact : (q11EdgeS004G002082F03AtanReduced - (q11EdgeS004G002082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G002082F03AtanReduced * ((q11EdgeS004G002082F03AtanIndex : Rat) / 4)) = q11EdgeS004G002082F03AtanRatio := by
  have hBridge1 : q11EdgeS004G002082F03AtanReduced = N3.frac (122218864070000000000) (1228988350785294804261) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G002082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G002082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G002082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G002082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1228988350785294804261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1228988350785294804261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((122218864070000000000 : Int) * 1 - (0 : Int) * 1228988350785294804261) * (1228988350785294804261 : Int) = (122218864070000000000 : Int) * 1228988350785294804261 * 1 := rfl
  have hBridge16 : (q11EdgeS004G002082F03AtanReduced - ((q11EdgeS004G002082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (122218864070000000000) (1228988350785294804261) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1228988350785294804261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (122218864070000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1228988350785294804261 * 1 := rfl
  have hBridge22 : (q11EdgeS004G002082F03AtanReduced * ((q11EdgeS004G002082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G002082F03AtanReduced * ((q11EdgeS004G002082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1228988350785294804261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1228988350785294804261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (122218864070000000000 : Int) * 1 * (1228988350785294804261 : Int) = (122218864070000000000 : Int) * 1228988350785294804261 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G002082F03AtanReduced - ((q11EdgeS004G002082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G002082F03AtanReduced * ((q11EdgeS004G002082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (122218864070000000000) (1228988350785294804261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G002082F03AtanRatio = N3.frac (122218864070000000000) (1228988350785294804261) := rfl
  have hInt35 : (1228988350785294804261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1228988350785294804261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (122218864070000000000 : Int) * 1228988350785294804261 = (122218864070000000000 : Int) * 1228988350785294804261 := rfl
  have hBridge38 : ((q11EdgeS004G002082F03AtanReduced - ((q11EdgeS004G002082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G002082F03AtanReduced * ((q11EdgeS004G002082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G002082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G002082F03AtanDown_exact : rdn q11EdgeS004G002082F03AtanRatio = q11EdgeS004G002082F03AtanDown := by
  have hBridge1 : q11EdgeS004G002082F03AtanRatio = N3.frac (122218864070000000000) (1228988350785294804261) := rfl
  have hInt2 : 0 < (1228988350785294804261 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (109342828264 : Int) * 1228988350785294804261 ≤ (122218864070000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 166301089397981567096 rfl
  have hInt4 : (122218864070000000000 : Int) * 1099511627776 < ((109342828264 : Int)+1) * 1228988350785294804261 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1062687261387313237164 rfl
  have hBridge5 : (rdn q11EdgeS004G002082F03AtanRatio) = N3.frac (109342828264) 1099511627776 := root129_rdn_cert (109342828264 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G002082F03AtanDown = N3.frac (13667853533) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (109342828264 : Int) * 137438953472 = (13667853533 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G002082F03AtanRatio) = q11EdgeS004G002082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G002082F03AtanUp_exact : rup q11EdgeS004G002082F03AtanRatio = q11EdgeS004G002082F03AtanUp := by
  have hBridge1 : q11EdgeS004G002082F03AtanRatio = N3.frac (122218864070000000000) (1228988350785294804261) := rfl
  have hInt2 : 0 < (1228988350785294804261 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((109342828265 : Int)-1) * 1228988350785294804261 < (122218864070000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 166301089397981567095 rfl
  have hInt4 : (122218864070000000000 : Int) * 1099511627776 ≤ (109342828265 : Int) * 1228988350785294804261 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1062687261387313237165 rfl
  have hBridge5 : (rup q11EdgeS004G002082F03AtanRatio) = N3.frac (109342828265) 1099511627776 := root129_rup_cert (109342828265 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G002082F03AtanUp = N3.frac (109342828265) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (109342828265 : Int) * 1099511627776 = (109342828265 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G002082F03AtanRatio) = q11EdgeS004G002082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G002082F03AtanH0 : Rat := ((8305696540935230414190150924038200644354234696645860293988717501861915613996532816993529519318601733377078110019277 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS004G002082F03AtanH1 : Rat := ((146182096088770898795821100706222449197044891824367907102543010505929765649891156611763960347 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS004G002082F03AtanH2 : Rat := ((4638067724289028850827786859085361949150665857141491005992214713255997 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS004G002082F03AtanH3 : Rat := ((35054865584811315118679254979427508601564015215 : Rat) / (693 * 2 ^ 148))
def q11EdgeS004G002082F03AtanH4 : Rat := ((206102833264468524163823 : Rat) / (99 * 2 ^ 74))
def q11EdgeS004G002082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G002082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G002082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G002082F03AtanP1 : Rat := ((186810220199540582089 : Rat) / (1 * 2 ^ 74))
def q11EdgeS004G002082F03AtanP2 : Rat := ((34898058371000840117764743060416947603921 : Rat) / (1 * 2 ^ 148))
def q11EdgeS004G002082F03AtanP3 : Rat := ((6519313968823087443709864313966763413454075892547010158770969 : Rat) / (1 * 2 ^ 222))
def q11EdgeS004G002082F03AtanP4 : Rat := ((1217874478065781810598585035442293492795443501503378205770652272380935463094574241 : Rat) / (1 * 2 ^ 296))
def q11EdgeS004G002082F03AtanP5 : Rat := ((227511399422869256774503167479392652185605154634996137460117254326374850930601735019777141306765369449 : Rat) / (1 * 2 ^ 370))
def q11EdgeS004G002082F03AtanP6 : Rat := ((42501454624091835962003737262849355473788644499802818760660731105564492655290206191329145667367592858557336713600597198961 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS004G002082F03AtanH6_exact : hsum (-q11EdgeS004G002082F03AtanDown ^ 2) 6 0 = q11EdgeS004G002082F03AtanH6 := by
  have hBridge1 : q11EdgeS004G002082F03AtanDown = N3.frac (13667853533) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13667853533 : Int) * (13667853533 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (186810220199540582089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G002082F03AtanDown * q11EdgeS004G002082F03AtanDown) = N3.frac (186810220199540582089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F03AtanDown ^ 2) = (q11EdgeS004G002082F03AtanDown * q11EdgeS004G002082F03AtanDown) := pow_two q11EdgeS004G002082F03AtanDown
  have hBridge8 : (q11EdgeS004G002082F03AtanDown ^ 2) = N3.frac (186810220199540582089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082F03AtanDown ^ 2)) = N3.frac (-186810220199540582089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (186810220199540582089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G002082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G002082F03AtanH5_exact : hsum (-q11EdgeS004G002082F03AtanDown ^ 2) 5 1 = q11EdgeS004G002082F03AtanH5 := by
  have hBridge1 : q11EdgeS004G002082F03AtanDown = N3.frac (13667853533) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13667853533 : Int) * (13667853533 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (186810220199540582089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G002082F03AtanDown * q11EdgeS004G002082F03AtanDown) = N3.frac (186810220199540582089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F03AtanDown ^ 2) = (q11EdgeS004G002082F03AtanDown * q11EdgeS004G002082F03AtanDown) := pow_two q11EdgeS004G002082F03AtanDown
  have hBridge8 : (q11EdgeS004G002082F03AtanDown ^ 2) = N3.frac (186810220199540582089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082F03AtanDown ^ 2)) = N3.frac (-186810220199540582089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (186810220199540582089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-186810220199540582089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G002082F03AtanDown ^ 2)) * q11EdgeS004G002082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G002082F03AtanDown ^ 2)) * q11EdgeS004G002082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G002082F03AtanDown ^ 2)) * q11EdgeS004G002082F03AtanH6)) = q11EdgeS004G002082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082F03AtanDown ^ 2) 5 0 q11EdgeS004G002082F03AtanH6 q11EdgeS004G002082F03AtanH5 q11EdgeS004G002082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1afff1d8cd2776c0 : q11EdgeS004G002082F03AtanH4 = N3.frac (206102833264468524163823) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G002082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F03AtanH4_exact : hsum (-q11EdgeS004G002082F03AtanDown ^ 2) 4 2 = q11EdgeS004G002082F03AtanH4 := by
  have hBridge1 : q11EdgeS004G002082F03AtanDown = N3.frac (13667853533) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13667853533 : Int) * (13667853533 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (186810220199540582089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G002082F03AtanDown * q11EdgeS004G002082F03AtanDown) = N3.frac (186810220199540582089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F03AtanDown ^ 2) = (q11EdgeS004G002082F03AtanDown * q11EdgeS004G002082F03AtanDown) := pow_two q11EdgeS004G002082F03AtanDown
  have hBridge8 : (q11EdgeS004G002082F03AtanDown ^ 2) = N3.frac (186810220199540582089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082F03AtanDown ^ 2)) = N3.frac (-186810220199540582089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (186810220199540582089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082F03AtanH4 = N3.frac (206102833264468524163823) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1afff1d8cd2776c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-186810220199540582089 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-186810220199540582089 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G002082F03AtanDown ^ 2)) * q11EdgeS004G002082F03AtanH5) = N3.frac (-186810220199540582089) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-186810220199540582089 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206102833264468524163823 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G002082F03AtanDown ^ 2)) * q11EdgeS004G002082F03AtanH5)) = N3.frac (206102833264468524163823) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206102833264468524163823 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206102833264468524163823 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G002082F03AtanDown ^ 2)) * q11EdgeS004G002082F03AtanH5)) = q11EdgeS004G002082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082F03AtanDown ^ 2) 4 1 q11EdgeS004G002082F03AtanH5 q11EdgeS004G002082F03AtanH4 q11EdgeS004G002082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_de8dca68f98c3653 : q11EdgeS004G002082F03AtanH3 = N3.frac (35054865584811315118679254979427508601564015215) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G002082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F03AtanH3_exact : hsum (-q11EdgeS004G002082F03AtanDown ^ 2) 3 3 = q11EdgeS004G002082F03AtanH3 := by
  have hBridge1 : q11EdgeS004G002082F03AtanDown = N3.frac (13667853533) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13667853533 : Int) * (13667853533 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (186810220199540582089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G002082F03AtanDown * q11EdgeS004G002082F03AtanDown) = N3.frac (186810220199540582089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F03AtanDown ^ 2) = (q11EdgeS004G002082F03AtanDown * q11EdgeS004G002082F03AtanDown) := pow_two q11EdgeS004G002082F03AtanDown
  have hBridge8 : (q11EdgeS004G002082F03AtanDown ^ 2) = N3.frac (186810220199540582089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082F03AtanDown ^ 2)) = N3.frac (-186810220199540582089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (186810220199540582089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082F03AtanH3 = N3.frac (35054865584811315118679254979427508601564015215) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_de8dca68f98c3653
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082F03AtanH4 = N3.frac (206102833264468524163823) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1afff1d8cd2776c0
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-186810220199540582089 : Int) * (206102833264468524163823 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-38502115665884562501903252063928003415566247 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082F03AtanDown ^ 2)) * q11EdgeS004G002082F03AtanH4) = N3.frac (-38502115665884562501903252063928003415566247) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-38502115665884562501903252063928003415566247 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35054865584811315118679254979427508601564015215 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G002082F03AtanDown ^ 2)) * q11EdgeS004G002082F03AtanH4)) = N3.frac (35054865584811315118679254979427508601564015215) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35054865584811315118679254979427508601564015215 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35054865584811315118679254979427508601564015215 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G002082F03AtanDown ^ 2)) * q11EdgeS004G002082F03AtanH4)) = q11EdgeS004G002082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082F03AtanDown ^ 2) 3 2 q11EdgeS004G002082F03AtanH4 q11EdgeS004G002082F03AtanH3 q11EdgeS004G002082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_adbf80a516dc9b29 : q11EdgeS004G002082F03AtanH2 = N3.frac (4638067724289028850827786859085361949150665857141491005992214713255997) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G002082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F03AtanH2_exact : hsum (-q11EdgeS004G002082F03AtanDown ^ 2) 2 4 = q11EdgeS004G002082F03AtanH2 := by
  have hBridge1 : q11EdgeS004G002082F03AtanDown = N3.frac (13667853533) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13667853533 : Int) * (13667853533 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (186810220199540582089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G002082F03AtanDown * q11EdgeS004G002082F03AtanDown) = N3.frac (186810220199540582089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F03AtanDown ^ 2) = (q11EdgeS004G002082F03AtanDown * q11EdgeS004G002082F03AtanDown) := pow_two q11EdgeS004G002082F03AtanDown
  have hBridge8 : (q11EdgeS004G002082F03AtanDown ^ 2) = N3.frac (186810220199540582089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082F03AtanDown ^ 2)) = N3.frac (-186810220199540582089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (186810220199540582089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082F03AtanH2 = N3.frac (4638067724289028850827786859085361949150665857141491005992214713255997) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_adbf80a516dc9b29
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082F03AtanH3 = N3.frac (35054865584811315118679254979427508601564015215) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_de8dca68f98c3653
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-186810220199540582089 : Int) * (35054865584811315118679254979427508601564015215 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-6548607158963898719654700948157813011393882812732635271797152484135 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082F03AtanDown ^ 2)) * q11EdgeS004G002082F03AtanH3) = N3.frac (-6548607158963898719654700948157813011393882812732635271797152484135) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-6548607158963898719654700948157813011393882812732635271797152484135 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4638067724289028850827786859085361949150665857141491005992214713255997 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G002082F03AtanDown ^ 2)) * q11EdgeS004G002082F03AtanH3)) = N3.frac (4638067724289028850827786859085361949150665857141491005992214713255997) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4638067724289028850827786859085361949150665857141491005992214713255997 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4638067724289028850827786859085361949150665857141491005992214713255997 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G002082F03AtanDown ^ 2)) * q11EdgeS004G002082F03AtanH3)) = q11EdgeS004G002082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082F03AtanDown ^ 2) 2 3 q11EdgeS004G002082F03AtanH3 q11EdgeS004G002082F03AtanH2 q11EdgeS004G002082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_04ab2debbf932e7e : q11EdgeS004G002082F03AtanH1 = N3.frac (146182096088770898795821100706222449197044891824367907102543010505929765649891156611763960347) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G002082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F03AtanH1_exact : hsum (-q11EdgeS004G002082F03AtanDown ^ 2) 1 5 = q11EdgeS004G002082F03AtanH1 := by
  have hBridge1 : q11EdgeS004G002082F03AtanDown = N3.frac (13667853533) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13667853533 : Int) * (13667853533 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (186810220199540582089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G002082F03AtanDown * q11EdgeS004G002082F03AtanDown) = N3.frac (186810220199540582089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F03AtanDown ^ 2) = (q11EdgeS004G002082F03AtanDown * q11EdgeS004G002082F03AtanDown) := pow_two q11EdgeS004G002082F03AtanDown
  have hBridge8 : (q11EdgeS004G002082F03AtanDown ^ 2) = N3.frac (186810220199540582089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082F03AtanDown ^ 2)) = N3.frac (-186810220199540582089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (186810220199540582089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082F03AtanH1 = N3.frac (146182096088770898795821100706222449197044891824367907102543010505929765649891156611763960347) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_04ab2debbf932e7e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082F03AtanH2 = N3.frac (4638067724289028850827786859085361949150665857141491005992214713255997) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_adbf80a516dc9b29
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-186810220199540582089 : Int) * (4638067724289028850827786859085361949150665857141491005992214713255997 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-866438452874815556682322425829536803857982843391865990253378181839634426774711865850037733 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082F03AtanDown ^ 2)) * q11EdgeS004G002082F03AtanH2) = N3.frac (-866438452874815556682322425829536803857982843391865990253378181839634426774711865850037733) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-866438452874815556682322425829536803857982843391865990253378181839634426774711865850037733 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146182096088770898795821100706222449197044891824367907102543010505929765649891156611763960347 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G002082F03AtanDown ^ 2)) * q11EdgeS004G002082F03AtanH2)) = N3.frac (146182096088770898795821100706222449197044891824367907102543010505929765649891156611763960347) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146182096088770898795821100706222449197044891824367907102543010505929765649891156611763960347 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146182096088770898795821100706222449197044891824367907102543010505929765649891156611763960347 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G002082F03AtanDown ^ 2)) * q11EdgeS004G002082F03AtanH2)) = q11EdgeS004G002082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082F03AtanDown ^ 2) 1 4 q11EdgeS004G002082F03AtanH2 q11EdgeS004G002082F03AtanH1 q11EdgeS004G002082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b7515c1c253ed49d : q11EdgeS004G002082F03AtanH0 = N3.frac (8305696540935230414190150924038200644354234696645860293988717501861915613996532816993529519318601733377078110019277) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G002082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F03AtanH0_exact : hsum (-q11EdgeS004G002082F03AtanDown ^ 2) 0 6 = q11EdgeS004G002082F03AtanH0 := by
  have hBridge1 : q11EdgeS004G002082F03AtanDown = N3.frac (13667853533) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13667853533 : Int) * (13667853533 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (186810220199540582089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G002082F03AtanDown * q11EdgeS004G002082F03AtanDown) = N3.frac (186810220199540582089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F03AtanDown ^ 2) = (q11EdgeS004G002082F03AtanDown * q11EdgeS004G002082F03AtanDown) := pow_two q11EdgeS004G002082F03AtanDown
  have hBridge8 : (q11EdgeS004G002082F03AtanDown ^ 2) = N3.frac (186810220199540582089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082F03AtanDown ^ 2)) = N3.frac (-186810220199540582089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (186810220199540582089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082F03AtanH0 = N3.frac (8305696540935230414190150924038200644354234696645860293988717501861915613996532816993529519318601733377078110019277) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_b7515c1c253ed49d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082F03AtanH1 = N3.frac (146182096088770898795821100706222449197044891824367907102543010505929765649891156611763960347) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_04ab2debbf932e7e
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-186810220199540582089 : Int) * (146182096088770898795821100706222449197044891824367907102543010505929765649891156611763960347 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-27308309559573691678188550265853422699067096088683938460064031689807160554116277766628718790299187972712294424883 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082F03AtanDown ^ 2)) * q11EdgeS004G002082F03AtanH1) = N3.frac (-27308309559573691678188550265853422699067096088683938460064031689807160554116277766628718790299187972712294424883) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-27308309559573691678188550265853422699067096088683938460064031689807160554116277766628718790299187972712294424883 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8305696540935230414190150924038200644354234696645860293988717501861915613996532816993529519318601733377078110019277 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G002082F03AtanDown ^ 2)) * q11EdgeS004G002082F03AtanH1)) = N3.frac (8305696540935230414190150924038200644354234696645860293988717501861915613996532816993529519318601733377078110019277) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8305696540935230414190150924038200644354234696645860293988717501861915613996532816993529519318601733377078110019277 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8305696540935230414190150924038200644354234696645860293988717501861915613996532816993529519318601733377078110019277 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G002082F03AtanDown ^ 2)) * q11EdgeS004G002082F03AtanH1)) = q11EdgeS004G002082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082F03AtanDown ^ 2) 0 5 q11EdgeS004G002082F03AtanH1 q11EdgeS004G002082F03AtanH0 q11EdgeS004G002082F03AtanH1_exact hBridge33
theorem q11EdgeS004G002082F03AtanP0_exact : (q11EdgeS004G002082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G002082F03AtanP0 := by
  have hBridge1 : q11EdgeS004G002082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G002082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8099463a78bc36ad : q11EdgeS004G002082F03AtanP1 = N3.frac (186810220199540582089) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G002082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F03AtanP1_exact : (q11EdgeS004G002082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G002082F03AtanP1 := by
  have hBridge1 : q11EdgeS004G002082F03AtanP1 = N3.frac (186810220199540582089) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_8099463a78bc36ad
  have hBridge2 : q11EdgeS004G002082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G002082F03AtanDown = N3.frac (13667853533) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13667853533 : Int) * (13667853533 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (186810220199540582089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G002082F03AtanDown * q11EdgeS004G002082F03AtanDown) = N3.frac (186810220199540582089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F03AtanDown ^ 2) = (q11EdgeS004G002082F03AtanDown * q11EdgeS004G002082F03AtanDown) := pow_two q11EdgeS004G002082F03AtanDown
  have hBridge10 : (q11EdgeS004G002082F03AtanDown ^ 2) = N3.frac (186810220199540582089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (186810220199540582089 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (186810220199540582089 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082F03AtanP0 * (q11EdgeS004G002082F03AtanDown ^ 2)) = N3.frac (186810220199540582089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (186810220199540582089 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (186810220199540582089 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082F03AtanP0 * (q11EdgeS004G002082F03AtanDown ^ 2)) = q11EdgeS004G002082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F03AtanDown ^ 2) 0 q11EdgeS004G002082F03AtanP0 q11EdgeS004G002082F03AtanP1 q11EdgeS004G002082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_24873f54945d8673 : q11EdgeS004G002082F03AtanP2 = N3.frac (34898058371000840117764743060416947603921) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G002082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F03AtanP2_exact : (q11EdgeS004G002082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G002082F03AtanP2 := by
  have hBridge1 : q11EdgeS004G002082F03AtanP2 = N3.frac (34898058371000840117764743060416947603921) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_24873f54945d8673
  have hBridge2 : q11EdgeS004G002082F03AtanP1 = N3.frac (186810220199540582089) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_8099463a78bc36ad
  have hBridge3 : q11EdgeS004G002082F03AtanDown = N3.frac (13667853533) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13667853533 : Int) * (13667853533 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (186810220199540582089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G002082F03AtanDown * q11EdgeS004G002082F03AtanDown) = N3.frac (186810220199540582089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F03AtanDown ^ 2) = (q11EdgeS004G002082F03AtanDown * q11EdgeS004G002082F03AtanDown) := pow_two q11EdgeS004G002082F03AtanDown
  have hBridge10 : (q11EdgeS004G002082F03AtanDown ^ 2) = N3.frac (186810220199540582089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (186810220199540582089 : Int) * (186810220199540582089 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (34898058371000840117764743060416947603921 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082F03AtanP1 * (q11EdgeS004G002082F03AtanDown ^ 2)) = N3.frac (34898058371000840117764743060416947603921) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34898058371000840117764743060416947603921 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (34898058371000840117764743060416947603921 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082F03AtanP1 * (q11EdgeS004G002082F03AtanDown ^ 2)) = q11EdgeS004G002082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F03AtanDown ^ 2) 1 q11EdgeS004G002082F03AtanP1 q11EdgeS004G002082F03AtanP2 q11EdgeS004G002082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_13aba797f1ab7738 : q11EdgeS004G002082F03AtanP3 = N3.frac (6519313968823087443709864313966763413454075892547010158770969) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G002082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F03AtanP3_exact : (q11EdgeS004G002082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G002082F03AtanP3 := by
  have hBridge1 : q11EdgeS004G002082F03AtanP3 = N3.frac (6519313968823087443709864313966763413454075892547010158770969) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_13aba797f1ab7738
  have hBridge2 : q11EdgeS004G002082F03AtanP2 = N3.frac (34898058371000840117764743060416947603921) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_24873f54945d8673
  have hBridge3 : q11EdgeS004G002082F03AtanDown = N3.frac (13667853533) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13667853533 : Int) * (13667853533 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (186810220199540582089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G002082F03AtanDown * q11EdgeS004G002082F03AtanDown) = N3.frac (186810220199540582089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F03AtanDown ^ 2) = (q11EdgeS004G002082F03AtanDown * q11EdgeS004G002082F03AtanDown) := pow_two q11EdgeS004G002082F03AtanDown
  have hBridge10 : (q11EdgeS004G002082F03AtanDown ^ 2) = N3.frac (186810220199540582089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34898058371000840117764743060416947603921 : Int) * (186810220199540582089 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (6519313968823087443709864313966763413454075892547010158770969 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082F03AtanP2 * (q11EdgeS004G002082F03AtanDown ^ 2)) = N3.frac (6519313968823087443709864313966763413454075892547010158770969) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6519313968823087443709864313966763413454075892547010158770969 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (6519313968823087443709864313966763413454075892547010158770969 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082F03AtanP2 * (q11EdgeS004G002082F03AtanDown ^ 2)) = q11EdgeS004G002082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F03AtanDown ^ 2) 2 q11EdgeS004G002082F03AtanP2 q11EdgeS004G002082F03AtanP3 q11EdgeS004G002082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6c9198f387fcff22 : q11EdgeS004G002082F03AtanP4 = N3.frac (1217874478065781810598585035442293492795443501503378205770652272380935463094574241) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G002082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F03AtanP4_exact : (q11EdgeS004G002082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G002082F03AtanP4 := by
  have hBridge1 : q11EdgeS004G002082F03AtanP4 = N3.frac (1217874478065781810598585035442293492795443501503378205770652272380935463094574241) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_6c9198f387fcff22
  have hBridge2 : q11EdgeS004G002082F03AtanP3 = N3.frac (6519313968823087443709864313966763413454075892547010158770969) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_13aba797f1ab7738
  have hBridge3 : q11EdgeS004G002082F03AtanDown = N3.frac (13667853533) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13667853533 : Int) * (13667853533 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (186810220199540582089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G002082F03AtanDown * q11EdgeS004G002082F03AtanDown) = N3.frac (186810220199540582089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F03AtanDown ^ 2) = (q11EdgeS004G002082F03AtanDown * q11EdgeS004G002082F03AtanDown) := pow_two q11EdgeS004G002082F03AtanDown
  have hBridge10 : (q11EdgeS004G002082F03AtanDown ^ 2) = N3.frac (186810220199540582089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6519313968823087443709864313966763413454075892547010158770969 : Int) * (186810220199540582089 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (1217874478065781810598585035442293492795443501503378205770652272380935463094574241 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082F03AtanP3 * (q11EdgeS004G002082F03AtanDown ^ 2)) = N3.frac (1217874478065781810598585035442293492795443501503378205770652272380935463094574241) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1217874478065781810598585035442293492795443501503378205770652272380935463094574241 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (1217874478065781810598585035442293492795443501503378205770652272380935463094574241 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082F03AtanP3 * (q11EdgeS004G002082F03AtanDown ^ 2)) = q11EdgeS004G002082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F03AtanDown ^ 2) 3 q11EdgeS004G002082F03AtanP3 q11EdgeS004G002082F03AtanP4 q11EdgeS004G002082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3e1969a41d40e5c0 : q11EdgeS004G002082F03AtanP5 = N3.frac (227511399422869256774503167479392652185605154634996137460117254326374850930601735019777141306765369449) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G002082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F03AtanP5_exact : (q11EdgeS004G002082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G002082F03AtanP5 := by
  have hBridge1 : q11EdgeS004G002082F03AtanP5 = N3.frac (227511399422869256774503167479392652185605154634996137460117254326374850930601735019777141306765369449) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_3e1969a41d40e5c0
  have hBridge2 : q11EdgeS004G002082F03AtanP4 = N3.frac (1217874478065781810598585035442293492795443501503378205770652272380935463094574241) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_6c9198f387fcff22
  have hBridge3 : q11EdgeS004G002082F03AtanDown = N3.frac (13667853533) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13667853533 : Int) * (13667853533 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (186810220199540582089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G002082F03AtanDown * q11EdgeS004G002082F03AtanDown) = N3.frac (186810220199540582089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F03AtanDown ^ 2) = (q11EdgeS004G002082F03AtanDown * q11EdgeS004G002082F03AtanDown) := pow_two q11EdgeS004G002082F03AtanDown
  have hBridge10 : (q11EdgeS004G002082F03AtanDown ^ 2) = N3.frac (186810220199540582089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1217874478065781810598585035442293492795443501503378205770652272380935463094574241 : Int) * (186810220199540582089 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (227511399422869256774503167479392652185605154634996137460117254326374850930601735019777141306765369449 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082F03AtanP4 * (q11EdgeS004G002082F03AtanDown ^ 2)) = N3.frac (227511399422869256774503167479392652185605154634996137460117254326374850930601735019777141306765369449) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (227511399422869256774503167479392652185605154634996137460117254326374850930601735019777141306765369449 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (227511399422869256774503167479392652185605154634996137460117254326374850930601735019777141306765369449 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082F03AtanP4 * (q11EdgeS004G002082F03AtanDown ^ 2)) = q11EdgeS004G002082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F03AtanDown ^ 2) 4 q11EdgeS004G002082F03AtanP4 q11EdgeS004G002082F03AtanP5 q11EdgeS004G002082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f4eae71ad3421434 : q11EdgeS004G002082F03AtanP6 = N3.frac (42501454624091835962003737262849355473788644499802818760660731105564492655290206191329145667367592858557336713600597198961) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS004G002082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F03AtanP6_exact : (q11EdgeS004G002082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G002082F03AtanP6 := by
  have hBridge1 : q11EdgeS004G002082F03AtanP6 = N3.frac (42501454624091835962003737262849355473788644499802818760660731105564492655290206191329145667367592858557336713600597198961) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_f4eae71ad3421434
  have hBridge2 : q11EdgeS004G002082F03AtanP5 = N3.frac (227511399422869256774503167479392652185605154634996137460117254326374850930601735019777141306765369449) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_3e1969a41d40e5c0
  have hBridge3 : q11EdgeS004G002082F03AtanDown = N3.frac (13667853533) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13667853533 : Int) * (13667853533 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (186810220199540582089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G002082F03AtanDown * q11EdgeS004G002082F03AtanDown) = N3.frac (186810220199540582089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F03AtanDown ^ 2) = (q11EdgeS004G002082F03AtanDown * q11EdgeS004G002082F03AtanDown) := pow_two q11EdgeS004G002082F03AtanDown
  have hBridge10 : (q11EdgeS004G002082F03AtanDown ^ 2) = N3.frac (186810220199540582089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (227511399422869256774503167479392652185605154634996137460117254326374850930601735019777141306765369449 : Int) * (186810220199540582089 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (42501454624091835962003737262849355473788644499802818760660731105564492655290206191329145667367592858557336713600597198961 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082F03AtanP5 * (q11EdgeS004G002082F03AtanDown ^ 2)) = N3.frac (42501454624091835962003737262849355473788644499802818760660731105564492655290206191329145667367592858557336713600597198961) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42501454624091835962003737262849355473788644499802818760660731105564492655290206191329145667367592858557336713600597198961 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (42501454624091835962003737262849355473788644499802818760660731105564492655290206191329145667367592858557336713600597198961 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082F03AtanP5 * (q11EdgeS004G002082F03AtanDown ^ 2)) = q11EdgeS004G002082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F03AtanDown ^ 2) 5 q11EdgeS004G002082F03AtanP5 q11EdgeS004G002082F03AtanP6 q11EdgeS004G002082F03AtanP5_exact hBridge19
def q11EdgeS004G002082F03AtanSeries : QI := ⟨((27876574564468678306501717038326168851707109176983809705074121322210969943049793815512788184166136677372592476605440721320322088360376422239238502027 : Rat) / (45045 * 2 ^ 481)), ((27876574564728488737092120332296767473161309566124734669426023056085463752900921738582884876358039006485815458078664212451243756257141170906593347957 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS004G002082F03AtanShifted : QI := ⟨((27876574564468678306501717038326168851707109176983809705074121322210969943049793815512788184166136677372592476605440721320322088360376422239238502027 : Rat) / (45045 * 2 ^ 481)), ((27876574564728488737092120332296767473161309566124734669426023056085463752900921738582884876358039006485815458078664212451243756257141170906593347957 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS004G002082F03AtanPositive : QI := ⟨((7894354940043289367049042364446896570164445855680782576692355814546217004017893416661824300934053825048407199395783545386972199343900753732987567002873031940356639 : Rat) / (859165191650390625 * 2 ^ 481)), ((7894354940048244857771633667861440433882098002235753446267405363024113314151934920101409898772327173908125805688473316076743197517049907670338972844218540670600673 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS004G002082F03AtanValue : QI := ⟨((809062164087 : Rat) / 549755813888), ((101132770511 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_6ac10eaf09c46a54 : q11EdgeS004G002082F03AtanSeries.lo = N3.frac (27876574564468678306501717038326168851707109176983809705074121322210969943049793815512788184166136677372592476605440721320322088360376422239238502027) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G002082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_713e6679c5474185 : q11EdgeS004G002082F03AtanSeries.hi = N3.frac (27876574564728488737092120332296767473161309566124734669426023056085463752900921738582884876358039006485815458078664212451243756257141170906593347957) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G002082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F03AtanSeries_exact : atser q11EdgeS004G002082F03AtanRatio = q11EdgeS004G002082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G002082F03AtanRatio q11EdgeS004G002082F03AtanDown q11EdgeS004G002082F03AtanUp q11EdgeS004G002082F03AtanH0 q11EdgeS004G002082F03AtanP6 q11EdgeS004G002082F03AtanSeries
    q11EdgeS004G002082F03AtanDown_exact q11EdgeS004G002082F03AtanUp_exact q11EdgeS004G002082F03AtanH0_exact q11EdgeS004G002082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082F03AtanDown = N3.frac (13667853533) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G002082F03AtanUp = N3.frac (109342828265) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G002082F03AtanH0 = N3.frac (8305696540935230414190150924038200644354234696645860293988717501861915613996532816993529519318601733377078110019277) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_b7515c1c253ed49d
  have hBridge7 : q11EdgeS004G002082F03AtanP6 = N3.frac (42501454624091835962003737262849355473788644499802818760660731105564492655290206191329145667367592858557336713600597198961) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_f4eae71ad3421434
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (13667853533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13667853533 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G002082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (13667853533 : Int) * (8305696540935230414190150924038200644354234696645860293988717501861915613996532816993529519318601733377078110019277 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (113521043811047468140757907640918735303899903202062304869018111169962317402910375312495454878758542454157821067243937842555641 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G002082F03AtanDown * q11EdgeS004G002082F03AtanH0) = N3.frac (113521043811047468140757907640918735303899903202062304869018111169962317402910375312495454878758542454157821067243937842555641) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (13667853533 : Int) * (42501454624091835962003737262849355473788644499802818760660731105564492655290206191329145667367592858557336713600597198961 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (580903656741532787069729234107239312859195013621910974201255455055552646897960795832456537575601796861538463884056531576729007779213 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G002082F03AtanDown * q11EdgeS004G002082F03AtanP6) = N3.frac (580903656741532787069729234107239312859195013621910974201255455055552646897960795832456537575601796861538463884056531576729007779213) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (580903656741532787069729234107239312859195013621910974201255455055552646897960795832456537575601796861538463884056531576729007779213 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (580903656741532787069729234107239312859195013621910974201255455055552646897960795832456537575601796861538463884056531576729007779213 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G002082F03AtanDown * q11EdgeS004G002082F03AtanP6) / (13 : Rat)) = N3.frac (580903656741532787069729234107239312859195013621910974201255455055552646897960795832456537575601796861538463884056531576729007779213) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((113521043811047468140757907640918735303899903202062304869018111169962317402910375312495454878758542454157821067243937842555641 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (580903656741532787069729234107239312859195013621910974201255455055552646897960795832456537575601796861538463884056531576729007779213 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (27876574564468678306501717038326168851707109176983809705074121322210969943049793815512788184166136677372592476605440721320322088360376422239238502027 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G002082F03AtanDown * q11EdgeS004G002082F03AtanH0) - ((q11EdgeS004G002082F03AtanDown * q11EdgeS004G002082F03AtanP6) / (13 : Rat))) = N3.frac (27876574564468678306501717038326168851707109176983809705074121322210969943049793815512788184166136677372592476605440721320322088360376422239238502027) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((113521043811047468140757907640918735303899903202062304869018111169962317402910375312495454878758542454157821067243937842555641 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (580903656741532787069729234107239312859195013621910974201255455055552646897960795832456537575601796861538463884056531576729007779213 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (27876574564472703968842935860540562075299472345421923926518521165262184643353328795355791052481255601177991397057691182875038600124203154263148448117 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G002082F03AtanDown * q11EdgeS004G002082F03AtanH0) + ((q11EdgeS004G002082F03AtanDown * q11EdgeS004G002082F03AtanP6) / (13 : Rat))) = N3.frac (27876574564472703968842935860540562075299472345421923926518521165262184643353328795355791052481255601177991397057691182875038600124203154263148448117) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((109342828265 : Int) * 137438953472 - (13667853533 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS004G002082F03AtanUp - q11EdgeS004G002082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((27876574564472703968842935860540562075299472345421923926518521165262184643353328795355791052481255601177991397057691182875038600124203154263148448117 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (27876574564728488737092120332296767473161309566124734669426023056085463752900921738582884876358039006485815458078664212451243756257141170906593347957 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G002082F03AtanDown * q11EdgeS004G002082F03AtanH0) + ((q11EdgeS004G002082F03AtanDown * q11EdgeS004G002082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G002082F03AtanUp - q11EdgeS004G002082F03AtanDown)) = N3.frac (27876574564728488737092120332296767473161309566124734669426023056085463752900921738582884876358039006485815458078664212451243756257141170906593347957) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G002082F03AtanSeries.lo = N3.frac (27876574564468678306501717038326168851707109176983809705074121322210969943049793815512788184166136677372592476605440721320322088360376422239238502027) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6ac10eaf09c46a54
  have hBridge52 : q11EdgeS004G002082F03AtanSeries.hi = N3.frac (27876574564728488737092120332296767473161309566124734669426023056085463752900921738582884876358039006485815458078664212451243756257141170906593347957) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_713e6679c5474185
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (27876574564468678306501717038326168851707109176983809705074121322210969943049793815512788184166136677372592476605440721320322088360376422239238502027 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (27876574564468678306501717038326168851707109176983809705074121322210969943049793815512788184166136677372592476605440721320322088360376422239238502027 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G002082F03AtanDown * q11EdgeS004G002082F03AtanH0) - ((q11EdgeS004G002082F03AtanDown * q11EdgeS004G002082F03AtanP6) / (13 : Rat))) = q11EdgeS004G002082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (27876574564728488737092120332296767473161309566124734669426023056085463752900921738582884876358039006485815458078664212451243756257141170906593347957 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (27876574564728488737092120332296767473161309566124734669426023056085463752900921738582884876358039006485815458078664212451243756257141170906593347957 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G002082F03AtanDown * q11EdgeS004G002082F03AtanH0) + ((q11EdgeS004G002082F03AtanDown * q11EdgeS004G002082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G002082F03AtanUp - q11EdgeS004G002082F03AtanDown)) = q11EdgeS004G002082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e4ed101d1c35e5e2 : q11EdgeS004G002082F03AtanShifted.lo = N3.frac (27876574564468678306501717038326168851707109176983809705074121322210969943049793815512788184166136677372592476605440721320322088360376422239238502027) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G002082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_005990a48d170c09 : q11EdgeS004G002082F03AtanShifted.hi = N3.frac (27876574564728488737092120332296767473161309566124734669426023056085463752900921738582884876358039006485815458078664212451243756257141170906593347957) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G002082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F03AtanShifted_exact : atanS q11EdgeS004G002082F03AtanReduced = q11EdgeS004G002082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G002082F03AtanReduced q11EdgeS004G002082F03AtanRatio q11EdgeS004G002082F03AtanIndex q11EdgeS004G002082F03AtanSeries q11EdgeS004G002082F03AtanShifted
    q11EdgeS004G002082F03AtanIndex_exact q11EdgeS004G002082F03AtanRatio_exact q11EdgeS004G002082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082F03AtanSeries.lo = N3.frac (27876574564468678306501717038326168851707109176983809705074121322210969943049793815512788184166136677372592476605440721320322088360376422239238502027) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6ac10eaf09c46a54
  have hBridge5 : q11EdgeS004G002082F03AtanSeries.hi = N3.frac (27876574564728488737092120332296767473161309566124734669426023056085463752900921738582884876358039006485815458078664212451243756257141170906593347957) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_713e6679c5474185
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (27876574564468678306501717038326168851707109176983809705074121322210969943049793815512788184166136677372592476605440721320322088360376422239238502027 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (27876574564468678306501717038326168851707109176983809705074121322210969943049793815512788184166136677372592476605440721320322088360376422239238502027 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G002082F03AtanSeries.lo) = N3.frac (27876574564468678306501717038326168851707109176983809705074121322210969943049793815512788184166136677372592476605440721320322088360376422239238502027) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (27876574564728488737092120332296767473161309566124734669426023056085463752900921738582884876358039006485815458078664212451243756257141170906593347957 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (27876574564728488737092120332296767473161309566124734669426023056085463752900921738582884876358039006485815458078664212451243756257141170906593347957 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G002082F03AtanSeries.hi) = N3.frac (27876574564728488737092120332296767473161309566124734669426023056085463752900921738582884876358039006485815458078664212451243756257141170906593347957) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G002082F03AtanShifted.lo = N3.frac (27876574564468678306501717038326168851707109176983809705074121322210969943049793815512788184166136677372592476605440721320322088360376422239238502027) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e4ed101d1c35e5e2
  have hBridge17 : q11EdgeS004G002082F03AtanShifted.hi = N3.frac (27876574564728488737092120332296767473161309566124734669426023056085463752900921738582884876358039006485815458078664212451243756257141170906593347957) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_005990a48d170c09
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (27876574564468678306501717038326168851707109176983809705074121322210969943049793815512788184166136677372592476605440721320322088360376422239238502027 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (27876574564468678306501717038326168851707109176983809705074121322210969943049793815512788184166136677372592476605440721320322088360376422239238502027 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G002082F03AtanSeries.lo) = q11EdgeS004G002082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (27876574564728488737092120332296767473161309566124734669426023056085463752900921738582884876358039006485815458078664212451243756257141170906593347957 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (27876574564728488737092120332296767473161309566124734669426023056085463752900921738582884876358039006485815458078664212451243756257141170906593347957 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G002082F03AtanSeries.hi) = q11EdgeS004G002082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G002082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3c6ccf4ca2ec262a : q11EdgeS004G002082F03AtanPositive.lo = N3.frac (7894354940043289367049042364446896570164445855680782576692355814546217004017893416661824300934053825048407199395783545386972199343900753732987567002873031940356639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G002082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7a152729d2549510 : q11EdgeS004G002082F03AtanPositive.hi = N3.frac (7894354940048244857771633667861440433882098002235753446267405363024113314151934920101409898772327173908125805688473316076743197517049907670338972844218540670600673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G002082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F03AtanPositive_exact : atanP q11EdgeS004G002082F03AtanMagnitude = q11EdgeS004G002082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G002082F03AtanMagnitude q11EdgeS004G002082F03AtanReduced q11EdgeS004G002082F03AtanShifted q11EdgeS004G002082F03AtanPositive
    q11EdgeS004G002082F03AtanReduced_exact q11EdgeS004G002082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082F03AtanMagnitude = N3.frac (1228988350785294804261) (122218864070000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt7 : (1 : Int) * 122218864070000000000 < (1228988350785294804261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1106769486715294804260 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G002082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G002082F03AtanShifted.lo = N3.frac (27876574564468678306501717038326168851707109176983809705074121322210969943049793815512788184166136677372592476605440721320322088360376422239238502027) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e4ed101d1c35e5e2
  have hBridge24 : q11EdgeS004G002082F03AtanShifted.hi = N3.frac (27876574564728488737092120332296767473161309566124734669426023056085463752900921738582884876358039006485815458078664212451243756257141170906593347957) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_005990a48d170c09
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (27876574564728488737092120332296767473161309566124734669426023056085463752900921738582884876358039006485815458078664212451243756257141170906593347957 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (7894354940043289367049042364446896570164445855680782576692355814546217004017893416661824300934053825048407199395783545386972199343900753732987567002873031940356639 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G002082F03AtanShifted.hi) = N3.frac (7894354940043289367049042364446896570164445855680782576692355814546217004017893416661824300934053825048407199395783545386972199343900753732987567002873031940356639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (27876574564468678306501717038326168851707109176983809705074121322210969943049793815512788184166136677372592476605440721320322088360376422239238502027 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (7894354940048244857771633667861440433882098002235753446267405363024113314151934920101409898772327173908125805688473316076743197517049907670338972844218540670600673 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G002082F03AtanShifted.lo) = N3.frac (7894354940048244857771633667861440433882098002235753446267405363024113314151934920101409898772327173908125805688473316076743197517049907670338972844218540670600673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G002082F03AtanPositive.lo = N3.frac (7894354940043289367049042364446896570164445855680782576692355814546217004017893416661824300934053825048407199395783545386972199343900753732987567002873031940356639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3c6ccf4ca2ec262a
  have hBridge46 : q11EdgeS004G002082F03AtanPositive.hi = N3.frac (7894354940048244857771633667861440433882098002235753446267405363024113314151934920101409898772327173908125805688473316076743197517049907670338972844218540670600673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7a152729d2549510
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (7894354940043289367049042364446896570164445855680782576692355814546217004017893416661824300934053825048407199395783545386972199343900753732987567002873031940356639 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (7894354940043289367049042364446896570164445855680782576692355814546217004017893416661824300934053825048407199395783545386972199343900753732987567002873031940356639 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G002082F03AtanShifted.hi) = q11EdgeS004G002082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (7894354940048244857771633667861440433882098002235753446267405363024113314151934920101409898772327173908125805688473316076743197517049907670338972844218540670600673 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (7894354940048244857771633667861440433882098002235753446267405363024113314151934920101409898772327173908125805688473316076743197517049907670338972844218540670600673 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G002082F03AtanShifted.lo) = q11EdgeS004G002082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G002082F03AtanValue_exact : atanI q11EdgeS004G002082F03AtanArgument = q11EdgeS004G002082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G002082F03AtanArgument q11EdgeS004G002082F03AtanMagnitude q11EdgeS004G002082F03AtanPositive q11EdgeS004G002082F03AtanValue
    q11EdgeS004G002082F03AtanMagnitude_exact q11EdgeS004G002082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082F03AtanArgument = N3.frac (1228988350785294804261) (122218864070000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt7 : (0 : Int) * 122218864070000000000 ≤ (1228988350785294804261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1228988350785294804261 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G002082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G002082F03AtanPositive.lo = N3.frac (7894354940043289367049042364446896570164445855680782576692355814546217004017893416661824300934053825048407199395783545386972199343900753732987567002873031940356639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3c6ccf4ca2ec262a
  have hBridge10 : q11EdgeS004G002082F03AtanPositive.hi = N3.frac (7894354940048244857771633667861440433882098002235753446267405363024113314151934920101409898772327173908125805688473316076743197517049907670338972844218540670600673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7a152729d2549510
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1618124328174 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (7894354940043289367049042364446896570164445855680782576692355814546217004017893416661824300934053825048407199395783545386972199343900753732987567002873031940356639 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3936353952473179464678183005159715454745964316406152079195173753219985459529667868917849702396169948469786373089059793864119449903976115763509817393967892858404864 rfl
  have hInt13 : (7894354940043289367049042364446896570164445855680782576692355814546217004017893416661824300934053825048407199395783545386972199343900753732987567002873031940356639 : Int) * 1099511627776 < ((1618124328174 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1427841430559957668446513620207761055967445234693381974243040558239550901216194800390591017684968503712769936128918162080912824894361470129046982606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS004G002082F03AtanPositive.lo) = N3.frac (1618124328174) 1099511627776 := root129_rdn_cert (1618124328174 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1618124328176 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (7894354940048244857771633667861440433882098002235753446267405363024113314151934920101409898772327173908125805688473316076743197517049907670338972844218540670600673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4020778240265272805660116888540257467629086236031540468542554553384547295184868753655445580302949778476636524365366351954635716800082292610748123411404597911093247 rfl
  have hInt17 : (7894354940048244857771633667861440433882098002235753446267405363024113314151934920101409898772327173908125805688473316076743197517049907670338972844218540670600673 : Int) * 1099511627776 ≤ (1618124328176 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1343417142767864327464579736827219043084323315067993584895659758074989065560993915652995139778188673705919784852611603990396557998255293281808676588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS004G002082F03AtanPositive.hi) = N3.frac (1618124328176) 1099511627776 := root129_rup_cert (1618124328176 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G002082F03AtanValue.lo = N3.frac (809062164087) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G002082F03AtanValue.hi = N3.frac (101132770511) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1618124328174 : Int) * 549755813888 = (809062164087 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G002082F03AtanPositive.lo) = q11EdgeS004G002082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1618124328176 : Int) * 68719476736 = (101132770511 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G002082F03AtanPositive.hi) = q11EdgeS004G002082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G002082F03 : EV := ⟨⟨((1416165265937 : Rat) / 274877906944), ((1416165265939 : Rat) / 274877906944)⟩, ⟨((963040383185 : Rat) / 549755813888), ((1926080766371 : Rat) / 1099511627776)⟩, ⟨((809062164087 : Rat) / 549755813888), ((101132770511 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS004G002082F03AtU_exact : edge q11EdgeS004G002082F03U q11EdgeS004G002082Y = q11EdgeS004G002082F03 := by
  refine q11Edge082_exact q11EdgeS004G002082F03U q11EdgeS004G002082Y q11EdgeS004G002082F03LogArgument q11EdgeS004G002082F03AtanArgument q11EdgeS004G002082F03LogValue q11EdgeS004G002082F03AtanValue q11EdgeS004G002082F03
    q11EdgeS004G002082F03LogArgument_exact q11EdgeS004G002082F03AtanArgument_exact q11EdgeS004G002082F03LogValue_exact q11EdgeS004G002082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082F03U = N3.frac (1228988350785294804261) (214242149019432445000) := rfl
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
  have hInt18 : (0 : Int) * 214242149019432445000 ≤ (1228988350785294804261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1228988350785294804261 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G002082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42848429803886489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42848429803886488 rfl
  have hInt22 : (0 : Int) * 42848429803886489 ≤ (24443772814000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24443772814000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G002082F03LogValue.lo = N3.frac (963040383185) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G002082F03LogValue.hi = N3.frac (1926080766371) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (963040383185 : Int) * (549755813888 : Int) = (963040383185 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F03LogValue.lo) = N3.frac (963040383185) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1926080766371 : Int) * (1099511627776 : Int) = (1926080766371 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F03LogValue.hi) = N3.frac (1926080766371) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G002082F03AtanValue.lo = N3.frac (809062164087) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G002082F03AtanValue.hi = N3.frac (101132770511) (68719476736) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((963040383185 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (413284569297 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F03LogValue.lo) - (1 : Rat)) = N3.frac (413284569297) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (117780867003292264928808796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1228988350785294804261 : Int) * (413284569297 : Int) * (117780867003292264928808796160000 : Int) = (507921921225330914900179305374517 : Int) * 214242149019432445000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G002082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F03LogValue.lo) - (1 : Rat))) = N3.frac (507921921225330914900179305374517) (117780867003292264928808796160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (184032604692644163951263744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (24443772814000000 : Int) * (809062164087 : Int) * (184032604692644163951263744 : Int) = (154504154151139201022015625 : Int) * 42848429803886489 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G002082Y * q11EdgeS004G002082F03AtanValue.lo) = N3.frac (154504154151139201022015625) (184032604692644163951263744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (117780867003292264928808796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (184032604692644163951263744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (117780867003292264928808796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((507921921225330914900179305374517 : Int) * 184032604692644163951263744 + (154504154151139201022015625 : Int) * 117780867003292264928808796160000) * (117780867003292264928808796160000 : Int) = (606804579882060003554269305374517 : Int) * 117780867003292264928808796160000 * 184032604692644163951263744 := rfl
  have hBridge57 : ((q11EdgeS004G002082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082F03AtanValue.lo)) = N3.frac (606804579882060003554269305374517) (117780867003292264928808796160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1926080766371 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (826569138595 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F03LogValue.hi) - (1 : Rat)) = N3.frac (826569138595) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (47112346801316905971523518464000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1228988350785294804261 : Int) * (826569138595 : Int) * (47112346801316905971523518464000 : Int) = (203168768490378163630228781110659 : Int) * 214242149019432445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G002082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F03LogValue.hi) - (1 : Rat))) = N3.frac (203168768490378163630228781110659) (47112346801316905971523518464000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (23004075586580520493907968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (24443772814000000 : Int) * (101132770511 : Int) * (23004075586580520493907968 : Int) = (19313019268916270999640625 : Int) * 42848429803886489 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS004G002082Y * q11EdgeS004G002082F03AtanValue.hi) = N3.frac (19313019268916270999640625) (23004075586580520493907968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (47112346801316905971523518464000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (23004075586580520493907968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (47112346801316905971523518464000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((203168768490378163630228781110659 : Int) * 23004075586580520493907968 + (19313019268916270999640625 : Int) * 47112346801316905971523518464000) * (47112346801316905971523518464000 : Int) = (242721831953118686637492781110659 : Int) * 47112346801316905971523518464000 * 23004075586580520493907968 := rfl
  have hBridge77 : ((q11EdgeS004G002082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082F03AtanValue.hi)) = N3.frac (242721831953118686637492781110659) (47112346801316905971523518464000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (117780867003292264928808796160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5664661063748 : Int) * 117780867003292264928808796160000 ≤ (606804579882060003554269305374517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24342138292720760403114372104192 rfl
  have hInt80 : (606804579882060003554269305374517 : Int) * 1099511627776 < ((5664661063748 : Int)+1) * 117780867003292264928808796160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93438728710571504525694424055807 rfl
  have hBridge81 : (rdn ((q11EdgeS004G002082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082F03AtanValue.lo))) = N3.frac (5664661063748) 1099511627776 := root129_rdn_cert (5664661063748 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (47112346801316905971523518464000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5664661063756 : Int)-1) * 47112346801316905971523518464000 < (242721831953118686637492781110659 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3960248997221950147318601744383 rfl
  have hInt84 : (242721831953118686637492781110659 : Int) * 1099511627776 ≤ (5664661063756 : Int) * 47112346801316905971523518464000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43152097804094955824204916719616 rfl
  have hBridge85 : (rup ((q11EdgeS004G002082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082F03AtanValue.hi))) = N3.frac (5664661063756) 1099511627776 := root129_rup_cert (5664661063756 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G002082F03.g.lo = N3.frac (1416165265937) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5664661063748 : Int) * 274877906944 = (1416165265937 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G002082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082F03AtanValue.lo))) = q11EdgeS004G002082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G002082F03.g.hi = N3.frac (1416165265939) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5664661063756 : Int) * 274877906944 = (1416165265939 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G002082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082F03AtanValue.hi))) = q11EdgeS004G002082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G002082F03.l.lo = N3.frac (963040383185) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (963040383185 : Int) * 549755813888 = (963040383185 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F03LogValue.lo) = q11EdgeS004G002082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G002082F03.l.hi = N3.frac (1926080766371) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1926080766371 : Int) * 1099511627776 = (1926080766371 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F03LogValue.hi) = q11EdgeS004G002082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G002082F03.a.lo = N3.frac (809062164087) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (809062164087 : Int) * 549755813888 = (809062164087 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G002082F03AtanValue.lo = q11EdgeS004G002082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G002082F03.a.hi = N3.frac (101132770511) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (101132770511 : Int) * 68719476736 = (101132770511 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS004G002082F03AtanValue.hi = q11EdgeS004G002082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G002082F03_exact : edge (q11EdgeS004G002082X + frequencyEdge 3) q11EdgeS004G002082Y = q11EdgeS004G002082F03 := by
  rw [q11EdgeS004G002082F03U_exact]
  exact q11EdgeS004G002082F03AtU_exact

end Li2Lean.P0.Q11Data
end
