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
def q11EdgeS004G002082F04U : Rat := ((1443230499804727249261 : Rat) / 214242149019432445000)
def q11EdgeS004G002082F04LogArgument : Rat := ((2097851726301163957632186768181175625046121 : Rat) / 45899698416464698554626229918678025000000)
def q11EdgeS004G002082F04AtanArgument : Rat := ((1443230499804727249261 : Rat) / 122218864070000000000)
theorem q11EdgeS004G002082F04U_exact : q11EdgeS004G002082X + frequencyEdge 4 = q11EdgeS004G002082F04U := by
  have hBridge1 : q11EdgeS004G002082X = N3.frac (479140829217281246761) (214242149019432445000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((479140829217281246761 : Int) * 2 + (9 : Int) * 214242149019432445000) * (214242149019432445000 : Int) = (1443230499804727249261 : Int) * 214242149019432445000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G002082X + frequencyEdge 4) = N3.frac (1443230499804727249261) (214242149019432445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G002082F04U = N3.frac (1443230499804727249261) (214242149019432445000) := rfl
  have hInt9 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1443230499804727249261 : Int) * 214242149019432445000 = (1443230499804727249261 : Int) * 214242149019432445000 := rfl
  have hBridge12 : (q11EdgeS004G002082X + frequencyEdge 4) = q11EdgeS004G002082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G002082F04LogArgument_exact : q11EdgeS004G002082F04U ^ 2 + q11EdgeS004G002082Y ^ 2 = q11EdgeS004G002082F04LogArgument := by
  have hBridge1 : q11EdgeS004G002082F04U = N3.frac (1443230499804727249261) (214242149019432445000) := rfl
  have hInt2 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1443230499804727249261 : Int) * (1443230499804727249261 : Int) * (45899698416464698554626229918678025000000 : Int) = (2082914275566602820667286768181175625046121 : Int) * 214242149019432445000 * 214242149019432445000 := rfl
  have hBridge6 : (q11EdgeS004G002082F04U * q11EdgeS004G002082F04U) = N3.frac (2082914275566602820667286768181175625046121) (45899698416464698554626229918678025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F04U ^ 2) = (q11EdgeS004G002082F04U * q11EdgeS004G002082F04U) := pow_two q11EdgeS004G002082F04U
  have hBridge8 : (q11EdgeS004G002082F04U ^ 2) = N3.frac (2082914275566602820667286768181175625046121) (45899698416464698554626229918678025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2082914275566602820667286768181175625046121 : Int) * 1835987936658587942185049196747121 + (597498029382445478596000000000000 : Int) * 45899698416464698554626229918678025000000) * (45899698416464698554626229918678025000000 : Int) = (2097851726301163957632186768181175625046121 : Int) * 45899698416464698554626229918678025000000 * 1835987936658587942185049196747121 := rfl
  have hBridge21 : ((q11EdgeS004G002082F04U ^ 2) + (q11EdgeS004G002082Y ^ 2)) = N3.frac (2097851726301163957632186768181175625046121) (45899698416464698554626229918678025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G002082F04LogArgument = N3.frac (2097851726301163957632186768181175625046121) (45899698416464698554626229918678025000000) := rfl
  have hInt23 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2097851726301163957632186768181175625046121 : Int) * 45899698416464698554626229918678025000000 = (2097851726301163957632186768181175625046121 : Int) * 45899698416464698554626229918678025000000 := rfl
  have hBridge26 : ((q11EdgeS004G002082F04U ^ 2) + (q11EdgeS004G002082Y ^ 2)) = q11EdgeS004G002082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G002082F04AtanArgument_exact : q11EdgeS004G002082F04U / q11EdgeS004G002082Y = q11EdgeS004G002082F04AtanArgument := by
  have hBridge1 : q11EdgeS004G002082F04U = N3.frac (1443230499804727249261) (214242149019432445000) := rfl
  have hBridge2 : q11EdgeS004G002082Y = N3.frac (24443772814000000) (42848429803886489) := rfl
  have hInt3 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (24443772814000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1443230499804727249261 : Int) * 42848429803886489 * (122218864070000000000 : Int) = (1443230499804727249261 : Int) * 214242149019432445000 * (24443772814000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G002082F04U / q11EdgeS004G002082Y) = N3.frac (1443230499804727249261) (122218864070000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G002082F04AtanArgument = N3.frac (1443230499804727249261) (122218864070000000000) := rfl
  have hInt10 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1443230499804727249261 : Int) * 122218864070000000000 = (1443230499804727249261 : Int) * 122218864070000000000 := rfl
  have hBridge13 : (q11EdgeS004G002082F04U / q11EdgeS004G002082Y) = q11EdgeS004G002082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G002082F04LogK : Int := 6
def q11EdgeS004G002082F04LogDown : Rat := ((785208170613 : Rat) / 1099511627776)
def q11EdgeS004G002082F04LogUp : Rat := ((392604085307 : Rat) / 549755813888)
def q11EdgeS004G002082F04LogY : Rat := ((-314303457163 : Rat) / 1884719798389)
theorem q11EdgeS004G002082F04LogK_exact : logRed q11EdgeS004G002082F04LogArgument = q11EdgeS004G002082F04LogK := by
  have hBridge1 : q11EdgeS004G002082F04LogArgument = N3.frac (2097851726301163957632186768181175625046121) (45899698416464698554626229918678025000000) := rfl
  have hInt2 : (45899698416464698554626229918678025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-12627746933664008303093483717322691759719 : Int) * 2097851726301163957632186768181175625046121 + (577152827099592058476311556352566655899121 : Int) * 45899698416464698554626229918678025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G002082F04LogArgument.num = (2097851726301163957632186768181175625046121 : Int) ∧ q11EdgeS004G002082F04LogArgument.den = (45899698416464698554626229918678025000000 : Nat) := N3.canonical hInt2 (-12627746933664008303093483717322691759719) (577152827099592058476311556352566655899121) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2097851726301163957632186768181175625046121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2097851726301163957632186768181175625046121 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2097851726301163957632186768181175625046121 = 140 := N3.log2 hInt5 hInt6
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
  have hInt21 : (2097851726301163957632186768181175625046121 : Int) * 1 * (1468790349326870353748039357397696800000000 : Int) = (2097851726301163957632186768181175625046121 : Int) * 45899698416464698554626229918678025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G002082F04LogArgument / pow2z (5 : Int)) = N3.frac (2097851726301163957632186768181175625046121) (1468790349326870353748039357397696800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (1468790349326870353748039357397696800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1468790349326870353748039357397696799999999 rfl
  have hInt41 : (4 : Int) * 1468790349326870353748039357397696800000000 < (2097851726301163957632186768181175625046121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 418393781596010457904402874952739675138362 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G002082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 135 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G002082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G002082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2097851726301163957632186768181175625046121 : Int) - (Nat.log2 45899698416464698554626229918678025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G002082F04LogArgument (5) he hBridge42
theorem q11EdgeS004G002082F04LogDown_exact : rdn (q11EdgeS004G002082F04LogArgument / pow2z q11EdgeS004G002082F04LogK) = q11EdgeS004G002082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G002082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G002082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G002082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082F04LogArgument = N3.frac (2097851726301163957632186768181175625046121) (45899698416464698554626229918678025000000) := rfl
  have hInt10 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2937580698653740707496078714795393600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2097851726301163957632186768181175625046121 : Int) * 1 * (2937580698653740707496078714795393600000000 : Int) = (2097851726301163957632186768181175625046121 : Int) * 45899698416464698554626229918678025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082F04LogArgument / pow2z q11EdgeS004G002082F04LogK) = N3.frac (2097851726301163957632186768181175625046121) (2937580698653740707496078714795393600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2937580698653740707496078714795393600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (785208170613 : Int) * 2937580698653740707496078714795393600000000 ≤ (2097851726301163957632186768181175625046121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122241797383668657793989120506458984656896 rfl
  have hInt18 : (2097851726301163957632186768181175625046121 : Int) * 1099511627776 < ((785208170613 : Int)+1) * 2937580698653740707496078714795393600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2815338901270072049702089594288934615343103 rfl
  have hBridge19 : (rdn (q11EdgeS004G002082F04LogArgument / pow2z q11EdgeS004G002082F04LogK)) = N3.frac (785208170613) 1099511627776 := root129_rdn_cert (785208170613 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G002082F04LogDown = N3.frac (785208170613) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (785208170613 : Int) * 1099511627776 = (785208170613 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G002082F04LogArgument / pow2z q11EdgeS004G002082F04LogK)) = q11EdgeS004G002082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G002082F04LogUp_exact : rup (q11EdgeS004G002082F04LogArgument / pow2z q11EdgeS004G002082F04LogK) = q11EdgeS004G002082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G002082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G002082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G002082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082F04LogArgument = N3.frac (2097851726301163957632186768181175625046121) (45899698416464698554626229918678025000000) := rfl
  have hInt10 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2937580698653740707496078714795393600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2097851726301163957632186768181175625046121 : Int) * 1 * (2937580698653740707496078714795393600000000 : Int) = (2097851726301163957632186768181175625046121 : Int) * 45899698416464698554626229918678025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082F04LogArgument / pow2z q11EdgeS004G002082F04LogK) = N3.frac (2097851726301163957632186768181175625046121) (2937580698653740707496078714795393600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2937580698653740707496078714795393600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((785208170614 : Int)-1) * 2937580698653740707496078714795393600000000 < (2097851726301163957632186768181175625046121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122241797383668657793989120506458984656895 rfl
  have hInt18 : (2097851726301163957632186768181175625046121 : Int) * 1099511627776 ≤ (785208170614 : Int) * 2937580698653740707496078714795393600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2815338901270072049702089594288934615343104 rfl
  have hBridge19 : (rup (q11EdgeS004G002082F04LogArgument / pow2z q11EdgeS004G002082F04LogK)) = N3.frac (785208170614) 1099511627776 := root129_rup_cert (785208170614 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G002082F04LogUp = N3.frac (392604085307) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (785208170614 : Int) * 549755813888 = (392604085307 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G002082F04LogArgument / pow2z q11EdgeS004G002082F04LogK)) = q11EdgeS004G002082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G002082F04LogY_exact : logCoordinate q11EdgeS004G002082F04LogDown = q11EdgeS004G002082F04LogY := by
  have hBridge1 : q11EdgeS004G002082F04LogDown = N3.frac (785208170613) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((785208170613 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-314303457163 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G002082F04LogDown - (1 : Rat)) = N3.frac (-314303457163) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((785208170613 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1884719798389 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G002082F04LogDown + (1 : Rat)) = N3.frac (1884719798389) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1884719798389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1884719798389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-314303457163 : Int) * 1099511627776 * (1884719798389 : Int) = (-314303457163 : Int) * 1099511627776 * (1884719798389 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G002082F04LogDown - (1 : Rat)) / (q11EdgeS004G002082F04LogDown + (1 : Rat))) = N3.frac (-314303457163) (1884719798389) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G002082F04LogDown = ((q11EdgeS004G002082F04LogDown - (1 : Rat)) / (q11EdgeS004G002082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G002082F04LogDown = N3.frac (-314303457163) (1884719798389) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G002082F04LogY = N3.frac (-314303457163) (1884719798389) := rfl
  have hInt23 : (1884719798389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1884719798389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-314303457163 : Int) * 1884719798389 = (-314303457163 : Int) * 1884719798389 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G002082F04LogDown = q11EdgeS004G002082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G002082F04LogH0 : Rat := ((1978091930427013620949284208189413831856545288125733023884822424662287775975273548536394007273254018526910154484709706723842188 : Rat) / 1959616853984670171637818894900773064494966504473988224763550283099228518776436142439814796187453695146863648402596299603282465)
def q11EdgeS004G002082F04LogH1 : Rat := ((187019946283811518555810790532042667312373889803592314730008990327417927211731599697953606842285182467 : Rat) / 551667730142492405605200338556275147029239918701636192391084573397769417346442262593774546799468914665)
def q11EdgeS004G002082F04LogH2 : Rat := ((31691554325810349275004156293807627087566279065388137950731149779028682788448 : Rat) / 155304484068777362633295572989931847934944394366176870635499313865178292922865)
def q11EdgeS004G002082F04LogH3 : Rat := ((1276806993422373113050249675470196969589152039094975 : Rat) / 8744206504752129160850560617621134745093176313877413)
def q11EdgeS004G002082F04LogH4 : Rat := ((39962935871495724861025652 : Rat) / 351664703125507807892536779)
def q11EdgeS004G002082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G002082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G002082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G002082F04LogP1 : Rat := ((98786663184613776008569 : Rat) / 3552168718439472806995321)
def q11EdgeS004G002082F04LogP2 : Rat := ((9758804823150326785514228122636086893161427761 : Rat) / 12617902604259926639033998005225302662472115893041)
def q11EdgeS004G002082F04LogP3 : Rat := ((964039765148935738232884577293272693223765464818259928096935810484009 : Rat) / 44820918923168070024039126404020735334760286974365619231024333005823461161)
def q11EdgeS004G002082F04LogP4 : Rat := ((95234271576342080848027270019049601239791021800594808870044794586407147298902932068021473121 : Rat) / 159211466130589438847099664807005814438453078990371195495262503145099398945582182566745900952227681)
def q11EdgeS004G002082F04LogP5 : Rat := ((9407875909844142394586870424371128297934702354006350601924421895018186975956479800965124133721017449841190899173849 : Rat) / 565545989605965417500092033160396266809514142705335707002467614170051520570400041108171658351357487776872625801615093680601)
def q11EdgeS004G002082F04LogP6 : Rat := ((929372668788415173194444980454836203342930350579146658166358594285603826629075330288006584471936172884017239554282250336895709158844712081 : Rat) / 2008914773117205585770716938601704351827591300480422010571089748222936276371349513883351695083850208457245237467361210506058778976773925893675467921)
theorem q11EdgeS004G002082F04LogH6_exact : hsum (q11EdgeS004G002082F04LogY ^ 2) 6 0 = q11EdgeS004G002082F04LogH6 := by
  have hBridge1 : q11EdgeS004G002082F04LogY = N3.frac (-314303457163) (1884719798389) := rfl
  have hInt2 : (1884719798389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1884719798389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3552168718439472806995321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-314303457163 : Int) * (-314303457163 : Int) * (3552168718439472806995321 : Int) = (98786663184613776008569 : Int) * 1884719798389 * 1884719798389 := rfl
  have hBridge6 : (q11EdgeS004G002082F04LogY * q11EdgeS004G002082F04LogY) = N3.frac (98786663184613776008569) (3552168718439472806995321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F04LogY ^ 2) = (q11EdgeS004G002082F04LogY * q11EdgeS004G002082F04LogY) := pow_two q11EdgeS004G002082F04LogY
  have hBridge8 : (q11EdgeS004G002082F04LogY ^ 2) = N3.frac (98786663184613776008569) (3552168718439472806995321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G002082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G002082F04LogH5_exact : hsum (q11EdgeS004G002082F04LogY ^ 2) 5 1 = q11EdgeS004G002082F04LogH5 := by
  have hBridge1 : q11EdgeS004G002082F04LogY = N3.frac (-314303457163) (1884719798389) := rfl
  have hInt2 : (1884719798389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1884719798389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3552168718439472806995321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-314303457163 : Int) * (-314303457163 : Int) * (3552168718439472806995321 : Int) = (98786663184613776008569 : Int) * 1884719798389 * 1884719798389 := rfl
  have hBridge6 : (q11EdgeS004G002082F04LogY * q11EdgeS004G002082F04LogY) = N3.frac (98786663184613776008569) (3552168718439472806995321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F04LogY ^ 2) = (q11EdgeS004G002082F04LogY * q11EdgeS004G002082F04LogY) := pow_two q11EdgeS004G002082F04LogY
  have hBridge8 : (q11EdgeS004G002082F04LogY ^ 2) = N3.frac (98786663184613776008569) (3552168718439472806995321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3552168718439472806995321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (98786663184613776008569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3552168718439472806995321 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G002082F04LogY ^ 2) * q11EdgeS004G002082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G002082F04LogY ^ 2) * q11EdgeS004G002082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G002082F04LogY ^ 2) * q11EdgeS004G002082F04LogH6)) = q11EdgeS004G002082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082F04LogY ^ 2) 5 0 q11EdgeS004G002082F04LogH6 q11EdgeS004G002082F04LogH5 q11EdgeS004G002082F04LogH6_exact hBridge32
theorem q11EdgeS004G002082F04LogH4_exact : hsum (q11EdgeS004G002082F04LogY ^ 2) 4 2 = q11EdgeS004G002082F04LogH4 := by
  have hBridge1 : q11EdgeS004G002082F04LogY = N3.frac (-314303457163) (1884719798389) := rfl
  have hInt2 : (1884719798389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1884719798389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3552168718439472806995321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-314303457163 : Int) * (-314303457163 : Int) * (3552168718439472806995321 : Int) = (98786663184613776008569 : Int) * 1884719798389 * 1884719798389 := rfl
  have hBridge6 : (q11EdgeS004G002082F04LogY * q11EdgeS004G002082F04LogY) = N3.frac (98786663184613776008569) (3552168718439472806995321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F04LogY ^ 2) = (q11EdgeS004G002082F04LogY * q11EdgeS004G002082F04LogY) := pow_two q11EdgeS004G002082F04LogY
  have hBridge8 : (q11EdgeS004G002082F04LogY ^ 2) = N3.frac (98786663184613776008569) (3552168718439472806995321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082F04LogH4 = N3.frac (39962935871495724861025652) (351664703125507807892536779) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3552168718439472806995321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39073855902834200876948531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (98786663184613776008569 : Int) * (1 : Int) * (39073855902834200876948531 : Int) = (98786663184613776008569 : Int) * 3552168718439472806995321 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G002082F04LogY ^ 2) * q11EdgeS004G002082F04LogH5) = N3.frac (98786663184613776008569) (39073855902834200876948531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39073855902834200876948531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (351664703125507807892536779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39073855902834200876948531 + (98786663184613776008569 : Int) * 9) * (351664703125507807892536779 : Int) = (39962935871495724861025652 : Int) * 9 * 39073855902834200876948531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G002082F04LogY ^ 2) * q11EdgeS004G002082F04LogH5)) = N3.frac (39962935871495724861025652) (351664703125507807892536779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (351664703125507807892536779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (351664703125507807892536779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39962935871495724861025652 : Int) * 351664703125507807892536779 = (39962935871495724861025652 : Int) * 351664703125507807892536779 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G002082F04LogY ^ 2) * q11EdgeS004G002082F04LogH5)) = q11EdgeS004G002082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082F04LogY ^ 2) 4 1 q11EdgeS004G002082F04LogH5 q11EdgeS004G002082F04LogH4 q11EdgeS004G002082F04LogH5_exact hBridge32
theorem q11EdgeS004G002082F04LogH3_exact : hsum (q11EdgeS004G002082F04LogY ^ 2) 3 3 = q11EdgeS004G002082F04LogH3 := by
  have hBridge1 : q11EdgeS004G002082F04LogY = N3.frac (-314303457163) (1884719798389) := rfl
  have hInt2 : (1884719798389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1884719798389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3552168718439472806995321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-314303457163 : Int) * (-314303457163 : Int) * (3552168718439472806995321 : Int) = (98786663184613776008569 : Int) * 1884719798389 * 1884719798389 := rfl
  have hBridge6 : (q11EdgeS004G002082F04LogY * q11EdgeS004G002082F04LogY) = N3.frac (98786663184613776008569) (3552168718439472806995321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F04LogY ^ 2) = (q11EdgeS004G002082F04LogY * q11EdgeS004G002082F04LogY) := pow_two q11EdgeS004G002082F04LogY
  have hBridge8 : (q11EdgeS004G002082F04LogY ^ 2) = N3.frac (98786663184613776008569) (3552168718439472806995321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082F04LogH3 = N3.frac (1276806993422373113050249675470196969589152039094975) (8744206504752129160850560617621134745093176313877413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082F04LogH4 = N3.frac (39962935871495724861025652) (351664703125507807892536779) := rfl
  have hInt19 : (3552168718439472806995321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (351664703125507807892536779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1249172357821732737264365802517304963584739473411059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (98786663184613776008569 : Int) * (39962935871495724861025652 : Int) * (1249172357821732737264365802517304963584739473411059 : Int) = (3947805085805767969411981850413143714916080811988 : Int) * 3552168718439472806995321 * 351664703125507807892536779 := rfl
  have hBridge23 : ((q11EdgeS004G002082F04LogY ^ 2) * q11EdgeS004G002082F04LogH4) = N3.frac (3947805085805767969411981850413143714916080811988) (1249172357821732737264365802517304963584739473411059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1249172357821732737264365802517304963584739473411059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8744206504752129160850560617621134745093176313877413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1249172357821732737264365802517304963584739473411059 + (3947805085805767969411981850413143714916080811988 : Int) * 7) * (8744206504752129160850560617621134745093176313877413 : Int) = (1276806993422373113050249675470196969589152039094975 : Int) * 7 * 1249172357821732737264365802517304963584739473411059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G002082F04LogY ^ 2) * q11EdgeS004G002082F04LogH4)) = N3.frac (1276806993422373113050249675470196969589152039094975) (8744206504752129160850560617621134745093176313877413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8744206504752129160850560617621134745093176313877413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8744206504752129160850560617621134745093176313877413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1276806993422373113050249675470196969589152039094975 : Int) * 8744206504752129160850560617621134745093176313877413 = (1276806993422373113050249675470196969589152039094975 : Int) * 8744206504752129160850560617621134745093176313877413 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G002082F04LogY ^ 2) * q11EdgeS004G002082F04LogH4)) = q11EdgeS004G002082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082F04LogY ^ 2) 3 2 q11EdgeS004G002082F04LogH4 q11EdgeS004G002082F04LogH3 q11EdgeS004G002082F04LogH4_exact hBridge32
theorem q11EdgeS004G002082F04LogH2_exact : hsum (q11EdgeS004G002082F04LogY ^ 2) 2 4 = q11EdgeS004G002082F04LogH2 := by
  have hBridge1 : q11EdgeS004G002082F04LogY = N3.frac (-314303457163) (1884719798389) := rfl
  have hInt2 : (1884719798389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1884719798389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3552168718439472806995321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-314303457163 : Int) * (-314303457163 : Int) * (3552168718439472806995321 : Int) = (98786663184613776008569 : Int) * 1884719798389 * 1884719798389 := rfl
  have hBridge6 : (q11EdgeS004G002082F04LogY * q11EdgeS004G002082F04LogY) = N3.frac (98786663184613776008569) (3552168718439472806995321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F04LogY ^ 2) = (q11EdgeS004G002082F04LogY * q11EdgeS004G002082F04LogY) := pow_two q11EdgeS004G002082F04LogY
  have hBridge8 : (q11EdgeS004G002082F04LogY ^ 2) = N3.frac (98786663184613776008569) (3552168718439472806995321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082F04LogH2 = N3.frac (31691554325810349275004156293807627087566279065388137950731149779028682788448) (155304484068777362633295572989931847934944394366176870635499313865178292922865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082F04LogH3 = N3.frac (1276806993422373113050249675470196969589152039094975) (8744206504752129160850560617621134745093176313877413) := rfl
  have hInt19 : (3552168718439472806995321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8744206504752129160850560617621134745093176313877413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31060896813755472526659114597986369586988878873235374127099862773035658584573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (98786663184613776008569 : Int) * (1276806993422373113050249675470196969589152039094975 : Int) * (31060896813755472526659114597986369586988878873235374127099862773035658584573 : Int) = (126131502410975349669008339164251500115480038430552764726257401198604840775 : Int) * 3552168718439472806995321 * 8744206504752129160850560617621134745093176313877413 := rfl
  have hBridge23 : ((q11EdgeS004G002082F04LogY ^ 2) * q11EdgeS004G002082F04LogH3) = N3.frac (126131502410975349669008339164251500115480038430552764726257401198604840775) (31060896813755472526659114597986369586988878873235374127099862773035658584573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31060896813755472526659114597986369586988878873235374127099862773035658584573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (155304484068777362633295572989931847934944394366176870635499313865178292922865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31060896813755472526659114597986369586988878873235374127099862773035658584573 + (126131502410975349669008339164251500115480038430552764726257401198604840775 : Int) * 5) * (155304484068777362633295572989931847934944394366176870635499313865178292922865 : Int) = (31691554325810349275004156293807627087566279065388137950731149779028682788448 : Int) * 5 * 31060896813755472526659114597986369586988878873235374127099862773035658584573 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G002082F04LogY ^ 2) * q11EdgeS004G002082F04LogH3)) = N3.frac (31691554325810349275004156293807627087566279065388137950731149779028682788448) (155304484068777362633295572989931847934944394366176870635499313865178292922865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (155304484068777362633295572989931847934944394366176870635499313865178292922865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (155304484068777362633295572989931847934944394366176870635499313865178292922865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31691554325810349275004156293807627087566279065388137950731149779028682788448 : Int) * 155304484068777362633295572989931847934944394366176870635499313865178292922865 = (31691554325810349275004156293807627087566279065388137950731149779028682788448 : Int) * 155304484068777362633295572989931847934944394366176870635499313865178292922865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G002082F04LogY ^ 2) * q11EdgeS004G002082F04LogH3)) = q11EdgeS004G002082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082F04LogY ^ 2) 2 3 q11EdgeS004G002082F04LogH3 q11EdgeS004G002082F04LogH2 q11EdgeS004G002082F04LogH3_exact hBridge32
theorem q11EdgeS004G002082F04LogH1_exact : hsum (q11EdgeS004G002082F04LogY ^ 2) 1 5 = q11EdgeS004G002082F04LogH1 := by
  have hBridge1 : q11EdgeS004G002082F04LogY = N3.frac (-314303457163) (1884719798389) := rfl
  have hInt2 : (1884719798389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1884719798389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3552168718439472806995321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-314303457163 : Int) * (-314303457163 : Int) * (3552168718439472806995321 : Int) = (98786663184613776008569 : Int) * 1884719798389 * 1884719798389 := rfl
  have hBridge6 : (q11EdgeS004G002082F04LogY * q11EdgeS004G002082F04LogY) = N3.frac (98786663184613776008569) (3552168718439472806995321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F04LogY ^ 2) = (q11EdgeS004G002082F04LogY * q11EdgeS004G002082F04LogY) := pow_two q11EdgeS004G002082F04LogY
  have hBridge8 : (q11EdgeS004G002082F04LogY ^ 2) = N3.frac (98786663184613776008569) (3552168718439472806995321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082F04LogH1 = N3.frac (187019946283811518555810790532042667312373889803592314730008990327417927211731599697953606842285182467) (551667730142492405605200338556275147029239918701636192391084573397769417346442262593774546799468914665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082F04LogH2 = N3.frac (31691554325810349275004156293807627087566279065388137950731149779028682788448) (155304484068777362633295572989931847934944394366176870635499313865178292922865) := rfl
  have hInt19 : (3552168718439472806995321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (155304484068777362633295572989931847934944394366176870635499313865178292922865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (551667730142492405605200338556275147029239918701636192391084573397769417346442262593774546799468914665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (98786663184613776008569 : Int) * (31691554325810349275004156293807627087566279065388137950731149779028682788448 : Int) * (551667730142492405605200338556275147029239918701636192391084573397769417346442262593774546799468914665 : Int) = (3130702902980716687410677679950951635960583569713583932980799194828121429584178833362091242462210912 : Int) * 3552168718439472806995321 * 155304484068777362633295572989931847934944394366176870635499313865178292922865 := rfl
  have hBridge23 : ((q11EdgeS004G002082F04LogY ^ 2) * q11EdgeS004G002082F04LogH2) = N3.frac (3130702902980716687410677679950951635960583569713583932980799194828121429584178833362091242462210912) (551667730142492405605200338556275147029239918701636192391084573397769417346442262593774546799468914665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (551667730142492405605200338556275147029239918701636192391084573397769417346442262593774546799468914665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (551667730142492405605200338556275147029239918701636192391084573397769417346442262593774546799468914665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 551667730142492405605200338556275147029239918701636192391084573397769417346442262593774546799468914665 + (3130702902980716687410677679950951635960583569713583932980799194828121429584178833362091242462210912 : Int) * 3) * (551667730142492405605200338556275147029239918701636192391084573397769417346442262593774546799468914665 : Int) = (187019946283811518555810790532042667312373889803592314730008990327417927211731599697953606842285182467 : Int) * 3 * 551667730142492405605200338556275147029239918701636192391084573397769417346442262593774546799468914665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G002082F04LogY ^ 2) * q11EdgeS004G002082F04LogH2)) = N3.frac (187019946283811518555810790532042667312373889803592314730008990327417927211731599697953606842285182467) (551667730142492405605200338556275147029239918701636192391084573397769417346442262593774546799468914665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (551667730142492405605200338556275147029239918701636192391084573397769417346442262593774546799468914665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (551667730142492405605200338556275147029239918701636192391084573397769417346442262593774546799468914665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (187019946283811518555810790532042667312373889803592314730008990327417927211731599697953606842285182467 : Int) * 551667730142492405605200338556275147029239918701636192391084573397769417346442262593774546799468914665 = (187019946283811518555810790532042667312373889803592314730008990327417927211731599697953606842285182467 : Int) * 551667730142492405605200338556275147029239918701636192391084573397769417346442262593774546799468914665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G002082F04LogY ^ 2) * q11EdgeS004G002082F04LogH2)) = q11EdgeS004G002082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082F04LogY ^ 2) 1 4 q11EdgeS004G002082F04LogH2 q11EdgeS004G002082F04LogH1 q11EdgeS004G002082F04LogH2_exact hBridge32
theorem q11EdgeS004G002082F04LogH0_exact : hsum (q11EdgeS004G002082F04LogY ^ 2) 0 6 = q11EdgeS004G002082F04LogH0 := by
  have hBridge1 : q11EdgeS004G002082F04LogY = N3.frac (-314303457163) (1884719798389) := rfl
  have hInt2 : (1884719798389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1884719798389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3552168718439472806995321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-314303457163 : Int) * (-314303457163 : Int) * (3552168718439472806995321 : Int) = (98786663184613776008569 : Int) * 1884719798389 * 1884719798389 := rfl
  have hBridge6 : (q11EdgeS004G002082F04LogY * q11EdgeS004G002082F04LogY) = N3.frac (98786663184613776008569) (3552168718439472806995321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F04LogY ^ 2) = (q11EdgeS004G002082F04LogY * q11EdgeS004G002082F04LogY) := pow_two q11EdgeS004G002082F04LogY
  have hBridge8 : (q11EdgeS004G002082F04LogY ^ 2) = N3.frac (98786663184613776008569) (3552168718439472806995321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082F04LogH0 = N3.frac (1978091930427013620949284208189413831856545288125733023884822424662287775975273548536394007273254018526910154484709706723842188) (1959616853984670171637818894900773064494966504473988224763550283099228518776436142439814796187453695146863648402596299603282465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082F04LogH1 = N3.frac (187019946283811518555810790532042667312373889803592314730008990327417927211731599697953606842285182467) (551667730142492405605200338556275147029239918701636192391084573397769417346442262593774546799468914665) := rfl
  have hInt19 : (3552168718439472806995321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (551667730142492405605200338556275147029239918701636192391084573397769417346442262593774546799468914665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1959616853984670171637818894900773064494966504473988224763550283099228518776436142439814796187453695146863648402596299603282465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (98786663184613776008569 : Int) * (187019946283811518555810790532042667312373889803592314730008990327417927211731599697953606842285182467 : Int) * (1959616853984670171637818894900773064494966504473988224763550283099228518776436142439814796187453695146863648402596299603282465 : Int) = (18475076442343449311465313288640767361578783651744799121272141563059257198837406096579211085800323380046506082113407120559723 : Int) * 3552168718439472806995321 * 551667730142492405605200338556275147029239918701636192391084573397769417346442262593774546799468914665 := rfl
  have hBridge23 : ((q11EdgeS004G002082F04LogY ^ 2) * q11EdgeS004G002082F04LogH1) = N3.frac (18475076442343449311465313288640767361578783651744799121272141563059257198837406096579211085800323380046506082113407120559723) (1959616853984670171637818894900773064494966504473988224763550283099228518776436142439814796187453695146863648402596299603282465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1959616853984670171637818894900773064494966504473988224763550283099228518776436142439814796187453695146863648402596299603282465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1959616853984670171637818894900773064494966504473988224763550283099228518776436142439814796187453695146863648402596299603282465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1959616853984670171637818894900773064494966504473988224763550283099228518776436142439814796187453695146863648402596299603282465 + (18475076442343449311465313288640767361578783651744799121272141563059257198837406096579211085800323380046506082113407120559723 : Int) * 1) * (1959616853984670171637818894900773064494966504473988224763550283099228518776436142439814796187453695146863648402596299603282465 : Int) = (1978091930427013620949284208189413831856545288125733023884822424662287775975273548536394007273254018526910154484709706723842188 : Int) * 1 * 1959616853984670171637818894900773064494966504473988224763550283099228518776436142439814796187453695146863648402596299603282465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G002082F04LogY ^ 2) * q11EdgeS004G002082F04LogH1)) = N3.frac (1978091930427013620949284208189413831856545288125733023884822424662287775975273548536394007273254018526910154484709706723842188) (1959616853984670171637818894900773064494966504473988224763550283099228518776436142439814796187453695146863648402596299603282465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1959616853984670171637818894900773064494966504473988224763550283099228518776436142439814796187453695146863648402596299603282465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1959616853984670171637818894900773064494966504473988224763550283099228518776436142439814796187453695146863648402596299603282465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1978091930427013620949284208189413831856545288125733023884822424662287775975273548536394007273254018526910154484709706723842188 : Int) * 1959616853984670171637818894900773064494966504473988224763550283099228518776436142439814796187453695146863648402596299603282465 = (1978091930427013620949284208189413831856545288125733023884822424662287775975273548536394007273254018526910154484709706723842188 : Int) * 1959616853984670171637818894900773064494966504473988224763550283099228518776436142439814796187453695146863648402596299603282465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G002082F04LogY ^ 2) * q11EdgeS004G002082F04LogH1)) = q11EdgeS004G002082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082F04LogY ^ 2) 0 5 q11EdgeS004G002082F04LogH1 q11EdgeS004G002082F04LogH0 q11EdgeS004G002082F04LogH1_exact hBridge32
theorem q11EdgeS004G002082F04LogP0_exact : (q11EdgeS004G002082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G002082F04LogP0 := by
  have hBridge1 : q11EdgeS004G002082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G002082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G002082F04LogP1_exact : (q11EdgeS004G002082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G002082F04LogP1 := by
  have hBridge1 : q11EdgeS004G002082F04LogP1 = N3.frac (98786663184613776008569) (3552168718439472806995321) := rfl
  have hBridge2 : q11EdgeS004G002082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G002082F04LogY = N3.frac (-314303457163) (1884719798389) := rfl
  have hInt4 : (1884719798389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1884719798389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3552168718439472806995321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-314303457163 : Int) * (-314303457163 : Int) * (3552168718439472806995321 : Int) = (98786663184613776008569 : Int) * 1884719798389 * 1884719798389 := rfl
  have hBridge8 : (q11EdgeS004G002082F04LogY * q11EdgeS004G002082F04LogY) = N3.frac (98786663184613776008569) (3552168718439472806995321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F04LogY ^ 2) = (q11EdgeS004G002082F04LogY * q11EdgeS004G002082F04LogY) := pow_two q11EdgeS004G002082F04LogY
  have hBridge10 : (q11EdgeS004G002082F04LogY ^ 2) = N3.frac (98786663184613776008569) (3552168718439472806995321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3552168718439472806995321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3552168718439472806995321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (98786663184613776008569 : Int) * (3552168718439472806995321 : Int) = (98786663184613776008569 : Int) * 1 * 3552168718439472806995321 := rfl
  have hBridge15 : (q11EdgeS004G002082F04LogP0 * (q11EdgeS004G002082F04LogY ^ 2)) = N3.frac (98786663184613776008569) (3552168718439472806995321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3552168718439472806995321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3552168718439472806995321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (98786663184613776008569 : Int) * 3552168718439472806995321 = (98786663184613776008569 : Int) * 3552168718439472806995321 := rfl
  have hBridge19 : (q11EdgeS004G002082F04LogP0 * (q11EdgeS004G002082F04LogY ^ 2)) = q11EdgeS004G002082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F04LogY ^ 2) 0 q11EdgeS004G002082F04LogP0 q11EdgeS004G002082F04LogP1 q11EdgeS004G002082F04LogP0_exact hBridge19
theorem q11EdgeS004G002082F04LogP2_exact : (q11EdgeS004G002082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G002082F04LogP2 := by
  have hBridge1 : q11EdgeS004G002082F04LogP2 = N3.frac (9758804823150326785514228122636086893161427761) (12617902604259926639033998005225302662472115893041) := rfl
  have hBridge2 : q11EdgeS004G002082F04LogP1 = N3.frac (98786663184613776008569) (3552168718439472806995321) := rfl
  have hBridge3 : q11EdgeS004G002082F04LogY = N3.frac (-314303457163) (1884719798389) := rfl
  have hInt4 : (1884719798389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1884719798389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3552168718439472806995321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-314303457163 : Int) * (-314303457163 : Int) * (3552168718439472806995321 : Int) = (98786663184613776008569 : Int) * 1884719798389 * 1884719798389 := rfl
  have hBridge8 : (q11EdgeS004G002082F04LogY * q11EdgeS004G002082F04LogY) = N3.frac (98786663184613776008569) (3552168718439472806995321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F04LogY ^ 2) = (q11EdgeS004G002082F04LogY * q11EdgeS004G002082F04LogY) := pow_two q11EdgeS004G002082F04LogY
  have hBridge10 : (q11EdgeS004G002082F04LogY ^ 2) = N3.frac (98786663184613776008569) (3552168718439472806995321) := hBridge9.trans hBridge8
  have hInt11 : (3552168718439472806995321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3552168718439472806995321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12617902604259926639033998005225302662472115893041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (98786663184613776008569 : Int) * (98786663184613776008569 : Int) * (12617902604259926639033998005225302662472115893041 : Int) = (9758804823150326785514228122636086893161427761 : Int) * 3552168718439472806995321 * 3552168718439472806995321 := rfl
  have hBridge15 : (q11EdgeS004G002082F04LogP1 * (q11EdgeS004G002082F04LogY ^ 2)) = N3.frac (9758804823150326785514228122636086893161427761) (12617902604259926639033998005225302662472115893041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12617902604259926639033998005225302662472115893041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12617902604259926639033998005225302662472115893041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9758804823150326785514228122636086893161427761 : Int) * 12617902604259926639033998005225302662472115893041 = (9758804823150326785514228122636086893161427761 : Int) * 12617902604259926639033998005225302662472115893041 := rfl
  have hBridge19 : (q11EdgeS004G002082F04LogP1 * (q11EdgeS004G002082F04LogY ^ 2)) = q11EdgeS004G002082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F04LogY ^ 2) 1 q11EdgeS004G002082F04LogP1 q11EdgeS004G002082F04LogP2 q11EdgeS004G002082F04LogP1_exact hBridge19
theorem q11EdgeS004G002082F04LogP3_exact : (q11EdgeS004G002082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G002082F04LogP3 := by
  have hBridge1 : q11EdgeS004G002082F04LogP3 = N3.frac (964039765148935738232884577293272693223765464818259928096935810484009) (44820918923168070024039126404020735334760286974365619231024333005823461161) := rfl
  have hBridge2 : q11EdgeS004G002082F04LogP2 = N3.frac (9758804823150326785514228122636086893161427761) (12617902604259926639033998005225302662472115893041) := rfl
  have hBridge3 : q11EdgeS004G002082F04LogY = N3.frac (-314303457163) (1884719798389) := rfl
  have hInt4 : (1884719798389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1884719798389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3552168718439472806995321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-314303457163 : Int) * (-314303457163 : Int) * (3552168718439472806995321 : Int) = (98786663184613776008569 : Int) * 1884719798389 * 1884719798389 := rfl
  have hBridge8 : (q11EdgeS004G002082F04LogY * q11EdgeS004G002082F04LogY) = N3.frac (98786663184613776008569) (3552168718439472806995321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F04LogY ^ 2) = (q11EdgeS004G002082F04LogY * q11EdgeS004G002082F04LogY) := pow_two q11EdgeS004G002082F04LogY
  have hBridge10 : (q11EdgeS004G002082F04LogY ^ 2) = N3.frac (98786663184613776008569) (3552168718439472806995321) := hBridge9.trans hBridge8
  have hInt11 : (12617902604259926639033998005225302662472115893041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3552168718439472806995321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44820918923168070024039126404020735334760286974365619231024333005823461161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9758804823150326785514228122636086893161427761 : Int) * (98786663184613776008569 : Int) * (44820918923168070024039126404020735334760286974365619231024333005823461161 : Int) = (964039765148935738232884577293272693223765464818259928096935810484009 : Int) * 12617902604259926639033998005225302662472115893041 * 3552168718439472806995321 := rfl
  have hBridge15 : (q11EdgeS004G002082F04LogP2 * (q11EdgeS004G002082F04LogY ^ 2)) = N3.frac (964039765148935738232884577293272693223765464818259928096935810484009) (44820918923168070024039126404020735334760286974365619231024333005823461161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44820918923168070024039126404020735334760286974365619231024333005823461161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44820918923168070024039126404020735334760286974365619231024333005823461161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (964039765148935738232884577293272693223765464818259928096935810484009 : Int) * 44820918923168070024039126404020735334760286974365619231024333005823461161 = (964039765148935738232884577293272693223765464818259928096935810484009 : Int) * 44820918923168070024039126404020735334760286974365619231024333005823461161 := rfl
  have hBridge19 : (q11EdgeS004G002082F04LogP2 * (q11EdgeS004G002082F04LogY ^ 2)) = q11EdgeS004G002082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F04LogY ^ 2) 2 q11EdgeS004G002082F04LogP2 q11EdgeS004G002082F04LogP3 q11EdgeS004G002082F04LogP2_exact hBridge19
theorem q11EdgeS004G002082F04LogP4_exact : (q11EdgeS004G002082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G002082F04LogP4 := by
  have hBridge1 : q11EdgeS004G002082F04LogP4 = N3.frac (95234271576342080848027270019049601239791021800594808870044794586407147298902932068021473121) (159211466130589438847099664807005814438453078990371195495262503145099398945582182566745900952227681) := rfl
  have hBridge2 : q11EdgeS004G002082F04LogP3 = N3.frac (964039765148935738232884577293272693223765464818259928096935810484009) (44820918923168070024039126404020735334760286974365619231024333005823461161) := rfl
  have hBridge3 : q11EdgeS004G002082F04LogY = N3.frac (-314303457163) (1884719798389) := rfl
  have hInt4 : (1884719798389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1884719798389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3552168718439472806995321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-314303457163 : Int) * (-314303457163 : Int) * (3552168718439472806995321 : Int) = (98786663184613776008569 : Int) * 1884719798389 * 1884719798389 := rfl
  have hBridge8 : (q11EdgeS004G002082F04LogY * q11EdgeS004G002082F04LogY) = N3.frac (98786663184613776008569) (3552168718439472806995321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F04LogY ^ 2) = (q11EdgeS004G002082F04LogY * q11EdgeS004G002082F04LogY) := pow_two q11EdgeS004G002082F04LogY
  have hBridge10 : (q11EdgeS004G002082F04LogY ^ 2) = N3.frac (98786663184613776008569) (3552168718439472806995321) := hBridge9.trans hBridge8
  have hInt11 : (44820918923168070024039126404020735334760286974365619231024333005823461161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3552168718439472806995321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (159211466130589438847099664807005814438453078990371195495262503145099398945582182566745900952227681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (964039765148935738232884577293272693223765464818259928096935810484009 : Int) * (98786663184613776008569 : Int) * (159211466130589438847099664807005814438453078990371195495262503145099398945582182566745900952227681 : Int) = (95234271576342080848027270019049601239791021800594808870044794586407147298902932068021473121 : Int) * 44820918923168070024039126404020735334760286974365619231024333005823461161 * 3552168718439472806995321 := rfl
  have hBridge15 : (q11EdgeS004G002082F04LogP3 * (q11EdgeS004G002082F04LogY ^ 2)) = N3.frac (95234271576342080848027270019049601239791021800594808870044794586407147298902932068021473121) (159211466130589438847099664807005814438453078990371195495262503145099398945582182566745900952227681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (159211466130589438847099664807005814438453078990371195495262503145099398945582182566745900952227681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (159211466130589438847099664807005814438453078990371195495262503145099398945582182566745900952227681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (95234271576342080848027270019049601239791021800594808870044794586407147298902932068021473121 : Int) * 159211466130589438847099664807005814438453078990371195495262503145099398945582182566745900952227681 = (95234271576342080848027270019049601239791021800594808870044794586407147298902932068021473121 : Int) * 159211466130589438847099664807005814438453078990371195495262503145099398945582182566745900952227681 := rfl
  have hBridge19 : (q11EdgeS004G002082F04LogP3 * (q11EdgeS004G002082F04LogY ^ 2)) = q11EdgeS004G002082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F04LogY ^ 2) 3 q11EdgeS004G002082F04LogP3 q11EdgeS004G002082F04LogP4 q11EdgeS004G002082F04LogP3_exact hBridge19
theorem q11EdgeS004G002082F04LogP5_exact : (q11EdgeS004G002082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G002082F04LogP5 := by
  have hBridge1 : q11EdgeS004G002082F04LogP5 = N3.frac (9407875909844142394586870424371128297934702354006350601924421895018186975956479800965124133721017449841190899173849) (565545989605965417500092033160396266809514142705335707002467614170051520570400041108171658351357487776872625801615093680601) := rfl
  have hBridge2 : q11EdgeS004G002082F04LogP4 = N3.frac (95234271576342080848027270019049601239791021800594808870044794586407147298902932068021473121) (159211466130589438847099664807005814438453078990371195495262503145099398945582182566745900952227681) := rfl
  have hBridge3 : q11EdgeS004G002082F04LogY = N3.frac (-314303457163) (1884719798389) := rfl
  have hInt4 : (1884719798389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1884719798389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3552168718439472806995321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-314303457163 : Int) * (-314303457163 : Int) * (3552168718439472806995321 : Int) = (98786663184613776008569 : Int) * 1884719798389 * 1884719798389 := rfl
  have hBridge8 : (q11EdgeS004G002082F04LogY * q11EdgeS004G002082F04LogY) = N3.frac (98786663184613776008569) (3552168718439472806995321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F04LogY ^ 2) = (q11EdgeS004G002082F04LogY * q11EdgeS004G002082F04LogY) := pow_two q11EdgeS004G002082F04LogY
  have hBridge10 : (q11EdgeS004G002082F04LogY ^ 2) = N3.frac (98786663184613776008569) (3552168718439472806995321) := hBridge9.trans hBridge8
  have hInt11 : (159211466130589438847099664807005814438453078990371195495262503145099398945582182566745900952227681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3552168718439472806995321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (565545989605965417500092033160396266809514142705335707002467614170051520570400041108171658351357487776872625801615093680601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (95234271576342080848027270019049601239791021800594808870044794586407147298902932068021473121 : Int) * (98786663184613776008569 : Int) * (565545989605965417500092033160396266809514142705335707002467614170051520570400041108171658351357487776872625801615093680601 : Int) = (9407875909844142394586870424371128297934702354006350601924421895018186975956479800965124133721017449841190899173849 : Int) * 159211466130589438847099664807005814438453078990371195495262503145099398945582182566745900952227681 * 3552168718439472806995321 := rfl
  have hBridge15 : (q11EdgeS004G002082F04LogP4 * (q11EdgeS004G002082F04LogY ^ 2)) = N3.frac (9407875909844142394586870424371128297934702354006350601924421895018186975956479800965124133721017449841190899173849) (565545989605965417500092033160396266809514142705335707002467614170051520570400041108171658351357487776872625801615093680601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (565545989605965417500092033160396266809514142705335707002467614170051520570400041108171658351357487776872625801615093680601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (565545989605965417500092033160396266809514142705335707002467614170051520570400041108171658351357487776872625801615093680601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9407875909844142394586870424371128297934702354006350601924421895018186975956479800965124133721017449841190899173849 : Int) * 565545989605965417500092033160396266809514142705335707002467614170051520570400041108171658351357487776872625801615093680601 = (9407875909844142394586870424371128297934702354006350601924421895018186975956479800965124133721017449841190899173849 : Int) * 565545989605965417500092033160396266809514142705335707002467614170051520570400041108171658351357487776872625801615093680601 := rfl
  have hBridge19 : (q11EdgeS004G002082F04LogP4 * (q11EdgeS004G002082F04LogY ^ 2)) = q11EdgeS004G002082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F04LogY ^ 2) 4 q11EdgeS004G002082F04LogP4 q11EdgeS004G002082F04LogP5 q11EdgeS004G002082F04LogP4_exact hBridge19
theorem q11EdgeS004G002082F04LogP6_exact : (q11EdgeS004G002082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G002082F04LogP6 := by
  have hBridge1 : q11EdgeS004G002082F04LogP6 = N3.frac (929372668788415173194444980454836203342930350579146658166358594285603826629075330288006584471936172884017239554282250336895709158844712081) (2008914773117205585770716938601704351827591300480422010571089748222936276371349513883351695083850208457245237467361210506058778976773925893675467921) := rfl
  have hBridge2 : q11EdgeS004G002082F04LogP5 = N3.frac (9407875909844142394586870424371128297934702354006350601924421895018186975956479800965124133721017449841190899173849) (565545989605965417500092033160396266809514142705335707002467614170051520570400041108171658351357487776872625801615093680601) := rfl
  have hBridge3 : q11EdgeS004G002082F04LogY = N3.frac (-314303457163) (1884719798389) := rfl
  have hInt4 : (1884719798389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1884719798389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3552168718439472806995321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-314303457163 : Int) * (-314303457163 : Int) * (3552168718439472806995321 : Int) = (98786663184613776008569 : Int) * 1884719798389 * 1884719798389 := rfl
  have hBridge8 : (q11EdgeS004G002082F04LogY * q11EdgeS004G002082F04LogY) = N3.frac (98786663184613776008569) (3552168718439472806995321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F04LogY ^ 2) = (q11EdgeS004G002082F04LogY * q11EdgeS004G002082F04LogY) := pow_two q11EdgeS004G002082F04LogY
  have hBridge10 : (q11EdgeS004G002082F04LogY ^ 2) = N3.frac (98786663184613776008569) (3552168718439472806995321) := hBridge9.trans hBridge8
  have hInt11 : (565545989605965417500092033160396266809514142705335707002467614170051520570400041108171658351357487776872625801615093680601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3552168718439472806995321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2008914773117205585770716938601704351827591300480422010571089748222936276371349513883351695083850208457245237467361210506058778976773925893675467921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9407875909844142394586870424371128297934702354006350601924421895018186975956479800965124133721017449841190899173849 : Int) * (98786663184613776008569 : Int) * (2008914773117205585770716938601704351827591300480422010571089748222936276371349513883351695083850208457245237467361210506058778976773925893675467921 : Int) = (929372668788415173194444980454836203342930350579146658166358594285603826629075330288006584471936172884017239554282250336895709158844712081 : Int) * 565545989605965417500092033160396266809514142705335707002467614170051520570400041108171658351357487776872625801615093680601 * 3552168718439472806995321 := rfl
  have hBridge15 : (q11EdgeS004G002082F04LogP5 * (q11EdgeS004G002082F04LogY ^ 2)) = N3.frac (929372668788415173194444980454836203342930350579146658166358594285603826629075330288006584471936172884017239554282250336895709158844712081) (2008914773117205585770716938601704351827591300480422010571089748222936276371349513883351695083850208457245237467361210506058778976773925893675467921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2008914773117205585770716938601704351827591300480422010571089748222936276371349513883351695083850208457245237467361210506058778976773925893675467921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2008914773117205585770716938601704351827591300480422010571089748222936276371349513883351695083850208457245237467361210506058778976773925893675467921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (929372668788415173194444980454836203342930350579146658166358594285603826629075330288006584471936172884017239554282250336895709158844712081 : Int) * 2008914773117205585770716938601704351827591300480422010571089748222936276371349513883351695083850208457245237467361210506058778976773925893675467921 = (929372668788415173194444980454836203342930350579146658166358594285603826629075330288006584471936172884017239554282250336895709158844712081 : Int) * 2008914773117205585770716938601704351827591300480422010571089748222936276371349513883351695083850208457245237467361210506058778976773925893675467921 := rfl
  have hBridge19 : (q11EdgeS004G002082F04LogP5 * (q11EdgeS004G002082F04LogY ^ 2)) = q11EdgeS004G002082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F04LogY ^ 2) 5 q11EdgeS004G002082F04LogP5 q11EdgeS004G002082F04LogP6 q11EdgeS004G002082F04LogP5_exact hBridge19
def q11EdgeS004G002082F04LogPositive : QI := ⟨((1050641240249 : Rat) / 274877906944), ((4202564961347 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G002082F04LogPositive_exact : logPos q11EdgeS004G002082F04LogArgument q11EdgeS004G002082F04LogK = q11EdgeS004G002082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G002082F04LogArgument q11EdgeS004G002082F04LogK q11EdgeS004G002082F04LogDown q11EdgeS004G002082F04LogUp q11EdgeS004G002082F04LogY q11EdgeS004G002082F04LogH0 q11EdgeS004G002082F04LogP6 q11EdgeS004G002082F04LogPositive
    q11EdgeS004G002082F04LogDown_exact q11EdgeS004G002082F04LogUp_exact q11EdgeS004G002082F04LogY_exact q11EdgeS004G002082F04LogH0_exact q11EdgeS004G002082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082F04LogDown = N3.frac (785208170613) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G002082F04LogUp = N3.frac (392604085307) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G002082F04LogY = N3.frac (-314303457163) (1884719798389) := rfl
  have hBridge7 : q11EdgeS004G002082F04LogH0 = N3.frac (1978091930427013620949284208189413831856545288125733023884822424662287775975273548536394007273254018526910154484709706723842188) (1959616853984670171637818894900773064494966504473988224763550283099228518776436142439814796187453695146863648402596299603282465) := rfl
  have hBridge8 : q11EdgeS004G002082F04LogP6 = N3.frac (929372668788415173194444980454836203342930350579146658166358594285603826629075330288006584471936172884017239554282250336895709158844712081) (2008914773117205585770716938601704351827591300480422010571089748222936276371349513883351695083850208457245237467361210506058778976773925893675467921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (785208170613 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 785208170612 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G002082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1884719798389 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1884719798388 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-314303457163 : Int) * 1 < (0 : Int) * 1884719798389 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314303457162 rfl
  have hBridge16 : q11EdgeS004G002082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G002082F04LogY) = N3.frac (314303457163) (1884719798389) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-314303457163) (1884719798389))
  have hInt18 : (1884719798389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1959616853984670171637818894900773064494966504473988224763550283099228518776436142439814796187453695146863648402596299603282465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3693328681961674017185892053525079790275194964417523153471118506758641847989763827343100629236916854168469923163014279692455968117418948885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-314303457163 : Int) * (1978091930427013620949284208189413831856545288125733023884822424662287775975273548536394007273254018526910154484709706723842188 : Int) * (3693328681961674017185892053525079790275194964417523153471118506758641847989763827343100629236916854168469923163014279692455968117418948885 : Int) = (-621721132319442851910050868524173804091003366727595822030557740795705160737822930309615515211499104847690314102834669645767426206830192644 : Int) * 1884719798389 * 1959616853984670171637818894900773064494966504473988224763550283099228518776436142439814796187453695146863648402596299603282465 := rfl
  have hBridge22 : (q11EdgeS004G002082F04LogY * q11EdgeS004G002082F04LogH0) = N3.frac (-621721132319442851910050868524173804091003366727595822030557740795705160737822930309615515211499104847690314102834669645767426206830192644) (3693328681961674017185892053525079790275194964417523153471118506758641847989763827343100629236916854168469923163014279692455968117418948885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3693328681961674017185892053525079790275194964417523153471118506758641847989763827343100629236916854168469923163014279692455968117418948885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3693328681961674017185892053525079790275194964417523153471118506758641847989763827343100629236916854168469923163014279692455968117418948885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-621721132319442851910050868524173804091003366727595822030557740795705160737822930309615515211499104847690314102834669645767426206830192644 : Int) * (3693328681961674017185892053525079790275194964417523153471118506758641847989763827343100629236916854168469923163014279692455968117418948885 : Int) = (-1243442264638885703820101737048347608182006733455191644061115481591410321475645860619231030422998209695380628205669339291534852413660385288 : Int) * 1 * 3693328681961674017185892053525079790275194964417523153471118506758641847989763827343100629236916854168469923163014279692455968117418948885 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G002082F04LogY * q11EdgeS004G002082F04LogH0)) = N3.frac (-1243442264638885703820101737048347608182006733455191644061115481591410321475645860619231030422998209695380628205669339291534852413660385288) (3693328681961674017185892053525079790275194964417523153471118506758641847989763827343100629236916854168469923163014279692455968117418948885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1884719798389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2008914773117205585770716938601704351827591300480422010571089748222936276371349513883351695083850208457245237467361210506058778976773925893675467921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3786241446170143388680850275701391517548281799528951290605182297022757229828204240302083763222015567333414866685815449632818090576088865323960054550262356979269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (314303457163 : Int) * (929372668788415173194444980454836203342930350579146658166358594285603826629075330288006584471936172884017239554282250336895709158844712081 : Int) * (3786241446170143388680850275701391517548281799528951290605182297022757229828204240302083763222015567333414866685815449632818090576088865323960054550262356979269 : Int) = (292105042793002635498779463783946982893576266842145393916084692566742178910500456763476553975237131889721874619602860481973742842005455726119652086203 : Int) * 1884719798389 * 2008914773117205585770716938601704351827591300480422010571089748222936276371349513883351695083850208457245237467361210506058778976773925893675467921 := rfl
  have hBridge32 : ((-q11EdgeS004G002082F04LogY) * q11EdgeS004G002082F04LogP6) = N3.frac (292105042793002635498779463783946982893576266842145393916084692566742178910500456763476553975237131889721874619602860481973742842005455726119652086203) (3786241446170143388680850275701391517548281799528951290605182297022757229828204240302083763222015567333414866685815449632818090576088865323960054550262356979269) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1884719798389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1884719798389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3552168718439472806995321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-314303457163 : Int) * (-314303457163 : Int) * (3552168718439472806995321 : Int) = (98786663184613776008569 : Int) * 1884719798389 * 1884719798389 := rfl
  have hBridge37 : (q11EdgeS004G002082F04LogY * q11EdgeS004G002082F04LogY) = N3.frac (98786663184613776008569) (3552168718439472806995321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G002082F04LogY ^ 2) = (q11EdgeS004G002082F04LogY * q11EdgeS004G002082F04LogY) := pow_two q11EdgeS004G002082F04LogY
  have hBridge39 : (q11EdgeS004G002082F04LogY ^ 2) = N3.frac (98786663184613776008569) (3552168718439472806995321) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3552168718439472806995321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3552168718439472806995321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3552168718439472806995321 - (98786663184613776008569 : Int) * 1) * (3552168718439472806995321 : Int) = (3453382055254859030986752 : Int) * 1 * 3552168718439472806995321 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G002082F04LogY ^ 2)) = N3.frac (3453382055254859030986752) (3552168718439472806995321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3786241446170143388680850275701391517548281799528951290605182297022757229828204240302083763222015567333414866685815449632818090576088865323960054550262356979269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3552168718439472806995321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3680945164341854377405440524556956876892307380481372912164541200416681147590585067622500450452906940095415723290965724122546823663453224780267789189971158499328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3453382055254859030986752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (292105042793002635498779463783946982893576266842145393916084692566742178910500456763476553975237131889721874619602860481973742842005455726119652086203 : Int) * 3552168718439472806995321 * (3680945164341854377405440524556956876892307380481372912164541200416681147590585067622500450452906940095415723290965724122546823663453224780267789189971158499328 : Int) = (292105042793002635498779463783946982893576266842145393916084692566742178910500456763476553975237131889721874619602860481973742842005455726119652086203 : Int) * 3786241446170143388680850275701391517548281799528951290605182297022757229828204240302083763222015567333414866685815449632818090576088865323960054550262356979269 * (3453382055254859030986752 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G002082F04LogY) * q11EdgeS004G002082F04LogP6) / ((1 : Rat) - (q11EdgeS004G002082F04LogY ^ 2))) = N3.frac (292105042793002635498779463783946982893576266842145393916084692566742178910500456763476553975237131889721874619602860481973742842005455726119652086203) (3680945164341854377405440524556956876892307380481372912164541200416681147590585067622500450452906940095415723290965724122546823663453224780267789189971158499328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3680945164341854377405440524556956876892307380481372912164541200416681147590585067622500450452906940095415723290965724122546823663453224780267789189971158499328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1840472582170927188702720262278478438446153690240686456082270600208340573795292533811250225226453470047707861645482862061273411831726612390133894594985579249664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (292105042793002635498779463783946982893576266842145393916084692566742178910500456763476553975237131889721874619602860481973742842005455726119652086203 : Int) * (1840472582170927188702720262278478438446153690240686456082270600208340573795292533811250225226453470047707861645482862061273411831726612390133894594985579249664 : Int) = (292105042793002635498779463783946982893576266842145393916084692566742178910500456763476553975237131889721874619602860481973742842005455726119652086203 : Int) * 1 * 3680945164341854377405440524556956876892307380481372912164541200416681147590585067622500450452906940095415723290965724122546823663453224780267789189971158499328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G002082F04LogY) * q11EdgeS004G002082F04LogP6) / ((1 : Rat) - (q11EdgeS004G002082F04LogY ^ 2)))) = N3.frac (292105042793002635498779463783946982893576266842145393916084692566742178910500456763476553975237131889721874619602860481973742842005455726119652086203) (1840472582170927188702720262278478438446153690240686456082270600208340573795292533811250225226453470047707861645482862061273411831726612390133894594985579249664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS004G002082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS004G002082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G002082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G002082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((392604085307 : Int) * 1099511627776 - (785208170613 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G002082F04LogUp - q11EdgeS004G002082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (785208170613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (785208170613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (785208170613 : Int) = (1 : Int) * 1099511627776 * (785208170613 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G002082F04LogUp - q11EdgeS004G002082F04LogDown) / q11EdgeS004G002082F04LogDown) = N3.frac (1) (785208170613) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3693328681961674017185892053525079790275194964417523153471118506758641847989763827343100629236916854168469923163014279692455968117418948885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1840472582170927188702720262278478438446153690240686456082270600208340573795292533811250225226453470047707861645482862061273411831726612390133894594985579249664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2125745832407420902951641902931642596405307512227992856775022543240633362733562876551994010136553757905102580200532705680770790665644237310604648257208344033361920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1243442264638885703820101737048347608182006733455191644061115481591410321475645860619231030422998209695380628205669339291534852413660385288 : Int) * 1840472582170927188702720262278478438446153690240686456082270600208340573795292533811250225226453470047707861645482862061273411831726612390133894594985579249664 - (292105042793002635498779463783946982893576266842145393916084692566742178910500456763476553975237131889721874619602860481973742842005455726119652086203 : Int) * 3693328681961674017185892053525079790275194964417523153471118506758641847989763827343100629236916854168469923163014279692455968117418948885) * (2125745832407420902951641902931642596405307512227992856775022543240633362733562876551994010136553757905102580200532705680770790665644237310604648257208344033361920 : Int) = (-715680200912279896996288567212840358457002630402637983002223551061470763888377224833635063988417086620800178830418928080927408304711390149167043042469892016848561 : Int) * 3693328681961674017185892053525079790275194964417523153471118506758641847989763827343100629236916854168469923163014279692455968117418948885 * 1840472582170927188702720262278478438446153690240686456082270600208340573795292533811250225226453470047707861645482862061273411831726612390133894594985579249664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G002082F04LogY * q11EdgeS004G002082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G002082F04LogY) * q11EdgeS004G002082F04LogP6) / ((1 : Rat) - (q11EdgeS004G002082F04LogY ^ 2))))) = N3.frac (-715680200912279896996288567212840358457002630402637983002223551061470763888377224833635063988417086620800178830418928080927408304711390149167043042469892016848561) (2125745832407420902951641902931642596405307512227992856775022543240633362733562876551994010136553757905102580200532705680770790665644237310604648257208344033361920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G002082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2125745832407420902951641902931642596405307512227992856775022543240633362733562876551994010136553757905102580200532705680770790665644237310604648257208344033361920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (202726920357458200736202421467937717094927550528334890058042768787444435380321777014922524465232253828535326023152609413220480982365058642445053888054689792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-715680200912279896996288567212840358457002630402637983002223551061470763888377224833635063988417086620800178830418928080927408304711390149167043042469892016848561 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 2125745832407420902951641902931642596405307512227992856775022543240633362733562876551994010136553757905102580200532705680770790665644237310604648257208344033361920) * (202726920357458200736202421467937717094927550528334890058042768787444435380321777014922524465232253828535326023152609413220480982365058642445053888054689792000000000000000000000 : Int) = (774864976979185772890400518624289928044485794321500550523138894849310138059606574217984193428061484070454269216850299122097413739847443555773803737541423057629121742885947836959 : Int) * 2125745832407420902951641902931642596405307512227992856775022543240633362733562876551994010136553757905102580200532705680770790665644237310604648257208344033361920 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G002082F04LogY * q11EdgeS004G002082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G002082F04LogY) * q11EdgeS004G002082F04LogP6) / ((1 : Rat) - (q11EdgeS004G002082F04LogY ^ 2))))) + ((q11EdgeS004G002082F04LogK : Rat) * L2.lo)) = N3.frac (774864976979185772890400518624289928044485794321500550523138894849310138059606574217984193428061484070454269216850299122097413739847443555773803737541423057629121742885947836959) (202726920357458200736202421467937717094927550528334890058042768787444435380321777014922524465232253828535326023152609413220480982365058642445053888054689792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3693328681961674017185892053525079790275194964417523153471118506758641847989763827343100629236916854168469923163014279692455968117418948885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1840472582170927188702720262278478438446153690240686456082270600208340573795292533811250225226453470047707861645482862061273411831726612390133894594985579249664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2125745832407420902951641902931642596405307512227992856775022543240633362733562876551994010136553757905102580200532705680770790665644237310604648257208344033361920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1243442264638885703820101737048347608182006733455191644061115481591410321475645860619231030422998209695380628205669339291534852413660385288 : Int) * 1840472582170927188702720262278478438446153690240686456082270600208340573795292533811250225226453470047707861645482862061273411831726612390133894594985579249664 + (292105042793002635498779463783946982893576266842145393916084692566742178910500456763476553975237131889721874619602860481973742842005455726119652086203 : Int) * 3693328681961674017185892053525079790275194964417523153471118506758641847989763827343100629236916854168469923163014279692455968117418948885) * (2125745832407420902951641902931642596405307512227992856775022543240633362733562876551994010136553757905102580200532705680770790665644237310604648257208344033361920 : Int) = (-715680200237517248144452479210659797116085099918476806596867691115315124059202791550379008864786246938002404165161397709644800591352044184134440315133495697719631 : Int) * 3693328681961674017185892053525079790275194964417523153471118506758641847989763827343100629236916854168469923163014279692455968117418948885 * 1840472582170927188702720262278478438446153690240686456082270600208340573795292533811250225226453470047707861645482862061273411831726612390133894594985579249664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G002082F04LogY * q11EdgeS004G002082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082F04LogY) * q11EdgeS004G002082F04LogP6) / ((1 : Rat) - (q11EdgeS004G002082F04LogY ^ 2))))) = N3.frac (-715680200237517248144452479210659797116085099918476806596867691115315124059202791550379008864786246938002404165161397709644800591352044184134440315133495697719631) (2125745832407420902951641902931642596405307512227992856775022543240633362733562876551994010136553757905102580200532705680770790665644237310604648257208344033361920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2125745832407420902951641902931642596405307512227992856775022543240633362733562876551994010136553757905102580200532705680770790665644237310604648257208344033361920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (785208170613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2125745832407420902951641902931642596405307512227992856775022543240633362733562876551994010136553757905102580200532705680770790665644237310604648257208344033361920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-715680200237517248144452479210659797116085099918476806596867691115315124059202791550379008864786246938002404165161397709644800591352044184134440315133495697719631 : Int) * 785208170613 + (1 : Int) * 2125745832407420902951641902931642596405307512227992856775022543240633362733562876551994010136553757905102580200532705680770790665644237310604648257208344033361920) * (2125745832407420902951641902931642596405307512227992856775022543240633362733562876551994010136553757905102580200532705680770790665644237310604648257208344033361920 : Int) = (-715680200234810009590442166672338500335715777385779633056652711593867658609889729713153530211994369344605569293775835325543291606509787916019780803941300170899791 : Int) * 2125745832407420902951641902931642596405307512227992856775022543240633362733562876551994010136553757905102580200532705680770790665644237310604648257208344033361920 * 785208170613 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G002082F04LogY * q11EdgeS004G002082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082F04LogY) * q11EdgeS004G002082F04LogP6) / ((1 : Rat) - (q11EdgeS004G002082F04LogY ^ 2))))) + ((q11EdgeS004G002082F04LogUp - q11EdgeS004G002082F04LogDown) / q11EdgeS004G002082F04LogDown)) = N3.frac (-715680200234810009590442166672338500335715777385779633056652711593867658609889729713153530211994369344605569293775835325543291606509787916019780803941300170899791) (2125745832407420902951641902931642596405307512227992856775022543240633362733562876551994010136553757905102580200532705680770790665644237310604648257208344033361920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G002082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2125745832407420902951641902931642596405307512227992856775022543240633362733562876551994010136553757905102580200532705680770790665644237310604648257208344033361920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (202726920357458200736202421467937717094927550528334890058042768787444435380321777014922524465232253828535326023152609413220480982365058642445053888054689792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-715680200234810009590442166672338500335715777385779633056652711593867658609889729713153530211994369344605569293775835325543291606509787916019780803941300170899791 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 2125745832407420902951641902931642596405307512227992856775022543240633362733562876551994010136553757905102580200532705680770790665644237310604648257208344033361920) * (202726920357458200736202421467937717094927550528334890058042768787444435380321777014922524465232253828535326023152609413220480982365058642445053888054689792000000000000000000000 : Int) = (774864977043794336067375852365949701254915625295549947564841421374900182311919962125005270961099060224734604986261616499456301620115998097097645498417359305436853170035076756961 : Int) * 2125745832407420902951641902931642596405307512227992856775022543240633362733562876551994010136553757905102580200532705680770790665644237310604648257208344033361920 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G002082F04LogY * q11EdgeS004G002082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082F04LogY) * q11EdgeS004G002082F04LogP6) / ((1 : Rat) - (q11EdgeS004G002082F04LogY ^ 2))))) + ((q11EdgeS004G002082F04LogUp - q11EdgeS004G002082F04LogDown) / q11EdgeS004G002082F04LogDown)) + ((q11EdgeS004G002082F04LogK : Rat) * L2.hi)) = N3.frac (774864977043794336067375852365949701254915625295549947564841421374900182311919962125005270961099060224734604986261616499456301620115998097097645498417359305436853170035076756961) (202726920357458200736202421467937717094927550528334890058042768787444435380321777014922524465232253828535326023152609413220480982365058642445053888054689792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (202726920357458200736202421467937717094927550528334890058042768787444435380321777014922524465232253828535326023152609413220480982365058642445053888054689792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4202564960996 : Int) * 202726920357458200736202421467937717094927550528334890058042768787444435380321777014922524465232253828535326023152609413220480982365058642445053888054689792000000000000000000000 ≤ (774864976979185772890400518624289928044485794321500550523138894849310138059606574217984193428061484070454269216850299122097413739847443555773803737541423057629121742885947836959 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116794667186058815623197848753004439783871350972117843396422339958083285919466430335681337515733734089111343823278045938038020400785787597647190289895349989802654131416343773184 rfl
  have hInt115 : (774864976979185772890400518624289928044485794321500550523138894849310138059606574217984193428061484070454269216850299122097413739847443555773803737541423057629121742885947836959 : Int) * 1099511627776 < ((4202564960996 : Int)+1) * 202726920357458200736202421467937717094927550528334890058042768787444435380321777014922524465232253828535326023152609413220480982365058642445053888054689792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85932253171399385113004572714933277311056199556217046661620428829361149460855346679241186949498519739423982199874563475182460581579271044797863598159339802197345868583656226815 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G002082F04LogY * q11EdgeS004G002082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G002082F04LogY) * q11EdgeS004G002082F04LogP6) / ((1 : Rat) - (q11EdgeS004G002082F04LogY ^ 2))))) + ((q11EdgeS004G002082F04LogK : Rat) * L2.lo))) = N3.frac (4202564960996) 1099511627776 := root129_rdn_cert (4202564960996 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (202726920357458200736202421467937717094927550528334890058042768787444435380321777014922524465232253828535326023152609413220480982365058642445053888054689792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4202564961347 : Int)-1) * 202726920357458200736202421467937717094927550528334890058042768787444435380321777014922524465232253828535326023152609413220480982365058642445053888054689792000000000000000000000 < (774864977043794336067375852365949701254915625295549947564841421374900182311919962125005270961099060224734604986261616499456301620115998097097645498417359305436853170035076756961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200239009060371724445544241553504291464824821608570217604780539073496894132903172604445549850778985755022194576290812286026272330629575200425144885834415732372952063292248948735 rfl
  have hInt119 : (774864977043794336067375852365949701254915625295549947564841421374900182311919962125005270961099060224734604986261616499456301620115998097097645498417359305436853170035076756961 : Int) * 1099511627776 ≤ (4202564961347 : Int) * 202726920357458200736202421467937717094927550528334890058042768787444435380321777014922524465232253828535326023152609413220480982365058642445053888054689792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2487911297086476290658179914433425630102728919764672453262229713947541247418604410476974614453268073513131446861797127194208651735483442019909002220274059627047936707751051264 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G002082F04LogY * q11EdgeS004G002082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082F04LogY) * q11EdgeS004G002082F04LogP6) / ((1 : Rat) - (q11EdgeS004G002082F04LogY ^ 2))))) + ((q11EdgeS004G002082F04LogUp - q11EdgeS004G002082F04LogDown) / q11EdgeS004G002082F04LogDown)) + ((q11EdgeS004G002082F04LogK : Rat) * L2.hi))) = N3.frac (4202564961347) 1099511627776 := root129_rup_cert (4202564961347 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G002082F04LogPositive.lo = N3.frac (1050641240249) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G002082F04LogPositive.hi = N3.frac (4202564961347) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4202564960996 : Int) * 274877906944 = (1050641240249 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G002082F04LogY * q11EdgeS004G002082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G002082F04LogY) * q11EdgeS004G002082F04LogP6) / ((1 : Rat) - (q11EdgeS004G002082F04LogY ^ 2))))) + ((q11EdgeS004G002082F04LogK : Rat) * L2.lo))) = q11EdgeS004G002082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4202564961347 : Int) * 1099511627776 = (4202564961347 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G002082F04LogY * q11EdgeS004G002082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082F04LogY) * q11EdgeS004G002082F04LogP6) / ((1 : Rat) - (q11EdgeS004G002082F04LogY ^ 2))))) + ((q11EdgeS004G002082F04LogUp - q11EdgeS004G002082F04LogDown) / q11EdgeS004G002082F04LogDown)) + ((q11EdgeS004G002082F04LogK : Rat) * L2.hi))) = q11EdgeS004G002082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G002082F04LogValue : QI := ⟨((1050641240249 : Rat) / 274877906944), ((4202564961347 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G002082F04LogValue_exact : logI q11EdgeS004G002082F04LogArgument = q11EdgeS004G002082F04LogValue := by
  refine q11LogI082_exact q11EdgeS004G002082F04LogArgument q11EdgeS004G002082F04LogK q11EdgeS004G002082F04LogPositive q11EdgeS004G002082F04LogValue q11EdgeS004G002082F04LogK_exact q11EdgeS004G002082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082F04LogArgument = N3.frac (2097851726301163957632186768181175625046121) (45899698416464698554626229918678025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (45899698416464698554626229918678025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45899698416464698554626229918678024999999 rfl
  have hInt7 : (0 : Int) * 45899698416464698554626229918678025000000 < (2097851726301163957632186768181175625046121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2097851726301163957632186768181175625046120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G002082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G002082F04LogPositive.lo = N3.frac (1050641240249) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G002082F04LogPositive.hi = N3.frac (4202564961347) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G002082F04LogValue.lo = N3.frac (1050641240249) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G002082F04LogValue.hi = N3.frac (4202564961347) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1050641240249 : Int) * 274877906944 = (1050641240249 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G002082F04LogPositive.lo = q11EdgeS004G002082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4202564961347 : Int) * 1099511627776 = (4202564961347 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G002082F04LogPositive.hi = q11EdgeS004G002082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G002082F04AtanMagnitude : Rat := ((1443230499804727249261 : Rat) / 122218864070000000000)
def q11EdgeS004G002082F04AtanReduced : Rat := ((122218864070000000000 : Rat) / 1443230499804727249261)
def q11EdgeS004G002082F04AtanRatio : Rat := ((122218864070000000000 : Rat) / 1443230499804727249261)
def q11EdgeS004G002082F04AtanDown : Rat := ((93111295941 : Rat) / 1099511627776)
def q11EdgeS004G002082F04AtanUp : Rat := ((46555647971 : Rat) / 549755813888)
def q11EdgeS004G002082F04AtanIndex : Nat := 0
theorem q11EdgeS004G002082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G002082F04AtanArgument = q11EdgeS004G002082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G002082F04AtanArgument = N3.frac (1443230499804727249261) (122218864070000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt5 : (0 : Int) * 122218864070000000000 ≤ (1443230499804727249261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1443230499804727249261 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G002082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G002082F04AtanMagnitude = N3.frac (1443230499804727249261) (122218864070000000000) := rfl
  have hInt8 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1443230499804727249261 : Int) * 122218864070000000000 = (1443230499804727249261 : Int) * 122218864070000000000 := rfl
  have hBridge11 : q11EdgeS004G002082F04AtanArgument = q11EdgeS004G002082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G002082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G002082F04AtanMagnitude = q11EdgeS004G002082F04AtanReduced := by
  have hBridge1 : q11EdgeS004G002082F04AtanMagnitude = N3.frac (1443230499804727249261) (122218864070000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt5 : (1 : Int) * 122218864070000000000 < (1443230499804727249261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1321011635734727249260 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G002082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1443230499804727249261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1443230499804727249261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 122218864070000000000 * (1443230499804727249261 : Int) = (122218864070000000000 : Int) * 1 * (1443230499804727249261 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G002082F04AtanMagnitude) = N3.frac (122218864070000000000) (1443230499804727249261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G002082F04AtanReduced = N3.frac (122218864070000000000) (1443230499804727249261) := rfl
  have hInt14 : (1443230499804727249261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1443230499804727249261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (122218864070000000000 : Int) * 1443230499804727249261 = (122218864070000000000 : Int) * 1443230499804727249261 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G002082F04AtanMagnitude) = q11EdgeS004G002082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G002082F04AtanIndex_exact : atIdx q11EdgeS004G002082F04AtanReduced = q11EdgeS004G002082F04AtanIndex := by
  have hBridge1 : q11EdgeS004G002082F04AtanReduced = N3.frac (122218864070000000000) (1443230499804727249261) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1443230499804727249261 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1443230499804727249260 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (122218864070000000000 : Int) * 8 < (1 : Int) * 1443230499804727249261 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 465479587244727249260 rfl
  have hBridge13 : q11EdgeS004G002082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G002082F04AtanIndex]
theorem q11EdgeS004G002082F04AtanRatio_exact : (q11EdgeS004G002082F04AtanReduced - (q11EdgeS004G002082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G002082F04AtanReduced * ((q11EdgeS004G002082F04AtanIndex : Rat) / 4)) = q11EdgeS004G002082F04AtanRatio := by
  have hBridge1 : q11EdgeS004G002082F04AtanReduced = N3.frac (122218864070000000000) (1443230499804727249261) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G002082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G002082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G002082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G002082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1443230499804727249261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1443230499804727249261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((122218864070000000000 : Int) * 1 - (0 : Int) * 1443230499804727249261) * (1443230499804727249261 : Int) = (122218864070000000000 : Int) * 1443230499804727249261 * 1 := rfl
  have hBridge16 : (q11EdgeS004G002082F04AtanReduced - ((q11EdgeS004G002082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (122218864070000000000) (1443230499804727249261) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1443230499804727249261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (122218864070000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1443230499804727249261 * 1 := rfl
  have hBridge22 : (q11EdgeS004G002082F04AtanReduced * ((q11EdgeS004G002082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G002082F04AtanReduced * ((q11EdgeS004G002082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1443230499804727249261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1443230499804727249261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (122218864070000000000 : Int) * 1 * (1443230499804727249261 : Int) = (122218864070000000000 : Int) * 1443230499804727249261 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G002082F04AtanReduced - ((q11EdgeS004G002082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G002082F04AtanReduced * ((q11EdgeS004G002082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (122218864070000000000) (1443230499804727249261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G002082F04AtanRatio = N3.frac (122218864070000000000) (1443230499804727249261) := rfl
  have hInt35 : (1443230499804727249261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1443230499804727249261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (122218864070000000000 : Int) * 1443230499804727249261 = (122218864070000000000 : Int) * 1443230499804727249261 := rfl
  have hBridge38 : ((q11EdgeS004G002082F04AtanReduced - ((q11EdgeS004G002082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G002082F04AtanReduced * ((q11EdgeS004G002082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G002082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G002082F04AtanDown_exact : rdn q11EdgeS004G002082F04AtanRatio = q11EdgeS004G002082F04AtanDown := by
  have hBridge1 : q11EdgeS004G002082F04AtanRatio = N3.frac (122218864070000000000) (1443230499804727249261) := rfl
  have hInt2 : 0 < (1443230499804727249261 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (93111295941 : Int) * 1443230499804727249261 ≤ (122218864070000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 144078791592155450399 rfl
  have hInt4 : (122218864070000000000 : Int) * 1099511627776 < ((93111295941 : Int)+1) * 1443230499804727249261 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1299151708212571798861 rfl
  have hBridge5 : (rdn q11EdgeS004G002082F04AtanRatio) = N3.frac (93111295941) 1099511627776 := root129_rdn_cert (93111295941 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G002082F04AtanDown = N3.frac (93111295941) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (93111295941 : Int) * 1099511627776 = (93111295941 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G002082F04AtanRatio) = q11EdgeS004G002082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G002082F04AtanUp_exact : rup q11EdgeS004G002082F04AtanRatio = q11EdgeS004G002082F04AtanUp := by
  have hBridge1 : q11EdgeS004G002082F04AtanRatio = N3.frac (122218864070000000000) (1443230499804727249261) := rfl
  have hInt2 : 0 < (1443230499804727249261 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((93111295942 : Int)-1) * 1443230499804727249261 < (122218864070000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144078791592155450398 rfl
  have hInt4 : (122218864070000000000 : Int) * 1099511627776 ≤ (93111295942 : Int) * 1443230499804727249261 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1299151708212571798862 rfl
  have hBridge5 : (rup q11EdgeS004G002082F04AtanRatio) = N3.frac (93111295942) 1099511627776 := root129_rup_cert (93111295942 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G002082F04AtanUp = N3.frac (46555647971) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (93111295942 : Int) * 549755813888 = (46555647971 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G002082F04AtanRatio) = q11EdgeS004G002082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G002082F04AtanH0 : Rat := ((991799849394854801129216976559880456447577533800003105706514656595968116014026298294067548426417905410184971513208684965237 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G002082F04AtanH1 : Rat := ((818834562601095556465508328419429415775501877750515162970737639240554333131493081905048407653855049 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G002082F04AtanH2 : Rat := ((135354194274248489496024801781052144002697405871620211388822327214915614277 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G002082F04AtanH3 : Rat := ((15987373034594516387748387014479703742522619971095 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G002082F04AtanH4 : Rat := ((13220156594874608574088607 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G002082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G002082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G002082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G002082F04AtanP1 : Rat := ((8669713431812483075481 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G002082F04AtanP2 : Rat := ((75163930989749782625575753718565064343381361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G002082F04AtanP3 : Rat := ((651649742089660235574078103796070739854796947020672731032131509641 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G002082F04AtanP4 : Rat := ((5649616521831867737172616531773384519718772376923582313770846642287461404654967082212321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G002082F04AtanP5 : Rat := ((48980556243915466251727237590020777686044428428567680316345826102489252121034212944457196472002034535511201401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G002082F04AtanP6 : Rat := ((424647386365520702767053394296316617199240954458920197994385194224724135434203628648120093041456697893582585165897033053809675948881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G002082F04AtanH6_exact : hsum (-q11EdgeS004G002082F04AtanDown ^ 2) 6 0 = q11EdgeS004G002082F04AtanH6 := by
  have hBridge1 : q11EdgeS004G002082F04AtanDown = N3.frac (93111295941) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (93111295941 : Int) * (93111295941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8669713431812483075481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082F04AtanDown * q11EdgeS004G002082F04AtanDown) = N3.frac (8669713431812483075481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F04AtanDown ^ 2) = (q11EdgeS004G002082F04AtanDown * q11EdgeS004G002082F04AtanDown) := pow_two q11EdgeS004G002082F04AtanDown
  have hBridge8 : (q11EdgeS004G002082F04AtanDown ^ 2) = N3.frac (8669713431812483075481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082F04AtanDown ^ 2)) = N3.frac (-8669713431812483075481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8669713431812483075481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G002082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G002082F04AtanH5_exact : hsum (-q11EdgeS004G002082F04AtanDown ^ 2) 5 1 = q11EdgeS004G002082F04AtanH5 := by
  have hBridge1 : q11EdgeS004G002082F04AtanDown = N3.frac (93111295941) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (93111295941 : Int) * (93111295941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8669713431812483075481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082F04AtanDown * q11EdgeS004G002082F04AtanDown) = N3.frac (8669713431812483075481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F04AtanDown ^ 2) = (q11EdgeS004G002082F04AtanDown * q11EdgeS004G002082F04AtanDown) := pow_two q11EdgeS004G002082F04AtanDown
  have hBridge8 : (q11EdgeS004G002082F04AtanDown ^ 2) = N3.frac (8669713431812483075481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082F04AtanDown ^ 2)) = N3.frac (-8669713431812483075481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8669713431812483075481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8669713431812483075481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G002082F04AtanDown ^ 2)) * q11EdgeS004G002082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G002082F04AtanDown ^ 2)) * q11EdgeS004G002082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G002082F04AtanDown ^ 2)) * q11EdgeS004G002082F04AtanH6)) = q11EdgeS004G002082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082F04AtanDown ^ 2) 5 0 q11EdgeS004G002082F04AtanH6 q11EdgeS004G002082F04AtanH5 q11EdgeS004G002082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_72f7bd3298d4d4c4 : q11EdgeS004G002082F04AtanH4 = N3.frac (13220156594874608574088607) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G002082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F04AtanH4_exact : hsum (-q11EdgeS004G002082F04AtanDown ^ 2) 4 2 = q11EdgeS004G002082F04AtanH4 := by
  have hBridge1 : q11EdgeS004G002082F04AtanDown = N3.frac (93111295941) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (93111295941 : Int) * (93111295941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8669713431812483075481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082F04AtanDown * q11EdgeS004G002082F04AtanDown) = N3.frac (8669713431812483075481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F04AtanDown ^ 2) = (q11EdgeS004G002082F04AtanDown * q11EdgeS004G002082F04AtanDown) := pow_two q11EdgeS004G002082F04AtanDown
  have hBridge8 : (q11EdgeS004G002082F04AtanDown ^ 2) = N3.frac (8669713431812483075481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082F04AtanDown ^ 2)) = N3.frac (-8669713431812483075481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8669713431812483075481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082F04AtanH4 = N3.frac (13220156594874608574088607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_72f7bd3298d4d4c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8669713431812483075481 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8669713431812483075481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G002082F04AtanDown ^ 2)) * q11EdgeS004G002082F04AtanH5) = N3.frac (-8669713431812483075481) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8669713431812483075481 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13220156594874608574088607 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G002082F04AtanDown ^ 2)) * q11EdgeS004G002082F04AtanH5)) = N3.frac (13220156594874608574088607) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13220156594874608574088607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13220156594874608574088607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G002082F04AtanDown ^ 2)) * q11EdgeS004G002082F04AtanH5)) = q11EdgeS004G002082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082F04AtanDown ^ 2) 4 1 q11EdgeS004G002082F04AtanH5 q11EdgeS004G002082F04AtanH4 q11EdgeS004G002082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_aa4220c96325fcf7 : q11EdgeS004G002082F04AtanH3 = N3.frac (15987373034594516387748387014479703742522619971095) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G002082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F04AtanH3_exact : hsum (-q11EdgeS004G002082F04AtanDown ^ 2) 3 3 = q11EdgeS004G002082F04AtanH3 := by
  have hBridge1 : q11EdgeS004G002082F04AtanDown = N3.frac (93111295941) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (93111295941 : Int) * (93111295941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8669713431812483075481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082F04AtanDown * q11EdgeS004G002082F04AtanDown) = N3.frac (8669713431812483075481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F04AtanDown ^ 2) = (q11EdgeS004G002082F04AtanDown * q11EdgeS004G002082F04AtanDown) := pow_two q11EdgeS004G002082F04AtanDown
  have hBridge8 : (q11EdgeS004G002082F04AtanDown ^ 2) = N3.frac (8669713431812483075481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082F04AtanDown ^ 2)) = N3.frac (-8669713431812483075481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8669713431812483075481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082F04AtanH3 = N3.frac (15987373034594516387748387014479703742522619971095) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aa4220c96325fcf7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082F04AtanH4 = N3.frac (13220156594874608574088607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_72f7bd3298d4d4c4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8669713431812483075481 : Int) * (13220156594874608574088607 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-12734996577916530356020877914201353384662571663 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082F04AtanDown ^ 2)) * q11EdgeS004G002082F04AtanH4) = N3.frac (-12734996577916530356020877914201353384662571663) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-12734996577916530356020877914201353384662571663 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15987373034594516387748387014479703742522619971095 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G002082F04AtanDown ^ 2)) * q11EdgeS004G002082F04AtanH4)) = N3.frac (15987373034594516387748387014479703742522619971095) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15987373034594516387748387014479703742522619971095 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15987373034594516387748387014479703742522619971095 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G002082F04AtanDown ^ 2)) * q11EdgeS004G002082F04AtanH4)) = q11EdgeS004G002082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082F04AtanDown ^ 2) 3 2 q11EdgeS004G002082F04AtanH4 q11EdgeS004G002082F04AtanH3 q11EdgeS004G002082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_eda1238894193d01 : q11EdgeS004G002082F04AtanH2 = N3.frac (135354194274248489496024801781052144002697405871620211388822327214915614277) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G002082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F04AtanH2_exact : hsum (-q11EdgeS004G002082F04AtanDown ^ 2) 2 4 = q11EdgeS004G002082F04AtanH2 := by
  have hBridge1 : q11EdgeS004G002082F04AtanDown = N3.frac (93111295941) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (93111295941 : Int) * (93111295941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8669713431812483075481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082F04AtanDown * q11EdgeS004G002082F04AtanDown) = N3.frac (8669713431812483075481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F04AtanDown ^ 2) = (q11EdgeS004G002082F04AtanDown * q11EdgeS004G002082F04AtanDown) := pow_two q11EdgeS004G002082F04AtanDown
  have hBridge8 : (q11EdgeS004G002082F04AtanDown ^ 2) = N3.frac (8669713431812483075481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082F04AtanDown ^ 2)) = N3.frac (-8669713431812483075481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8669713431812483075481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082F04AtanH2 = N3.frac (135354194274248489496024801781052144002697405871620211388822327214915614277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eda1238894193d01
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082F04AtanH3 = N3.frac (15987373034594516387748387014479703742522619971095) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aa4220c96325fcf7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-8669713431812483075481 : Int) * (15987373034594516387748387014479703742522619971095 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-138605942737420776377821155230516343203770837560489677308270056923221695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082F04AtanDown ^ 2)) * q11EdgeS004G002082F04AtanH3) = N3.frac (-138605942737420776377821155230516343203770837560489677308270056923221695) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-138605942737420776377821155230516343203770837560489677308270056923221695 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135354194274248489496024801781052144002697405871620211388822327214915614277 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G002082F04AtanDown ^ 2)) * q11EdgeS004G002082F04AtanH3)) = N3.frac (135354194274248489496024801781052144002697405871620211388822327214915614277) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135354194274248489496024801781052144002697405871620211388822327214915614277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135354194274248489496024801781052144002697405871620211388822327214915614277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G002082F04AtanDown ^ 2)) * q11EdgeS004G002082F04AtanH3)) = q11EdgeS004G002082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082F04AtanDown ^ 2) 2 3 q11EdgeS004G002082F04AtanH3 q11EdgeS004G002082F04AtanH2 q11EdgeS004G002082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_22a5b7bcce2c4249 : q11EdgeS004G002082F04AtanH1 = N3.frac (818834562601095556465508328419429415775501877750515162970737639240554333131493081905048407653855049) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G002082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F04AtanH1_exact : hsum (-q11EdgeS004G002082F04AtanDown ^ 2) 1 5 = q11EdgeS004G002082F04AtanH1 := by
  have hBridge1 : q11EdgeS004G002082F04AtanDown = N3.frac (93111295941) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (93111295941 : Int) * (93111295941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8669713431812483075481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082F04AtanDown * q11EdgeS004G002082F04AtanDown) = N3.frac (8669713431812483075481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F04AtanDown ^ 2) = (q11EdgeS004G002082F04AtanDown * q11EdgeS004G002082F04AtanDown) := pow_two q11EdgeS004G002082F04AtanDown
  have hBridge8 : (q11EdgeS004G002082F04AtanDown ^ 2) = N3.frac (8669713431812483075481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082F04AtanDown ^ 2)) = N3.frac (-8669713431812483075481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8669713431812483075481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082F04AtanH1 = N3.frac (818834562601095556465508328419429415775501877750515162970737639240554333131493081905048407653855049) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_22a5b7bcce2c4249
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082F04AtanH2 = N3.frac (135354194274248489496024801781052144002697405871620211388822327214915614277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eda1238894193d01
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-8669713431812483075481 : Int) * (135354194274248489496024801781052144002697405871620211388822327214915614277 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1173482076151608418858342818616049448846454452265384486291126590333420431351176617930665272242237 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082F04AtanDown ^ 2)) * q11EdgeS004G002082F04AtanH2) = N3.frac (-1173482076151608418858342818616049448846454452265384486291126590333420431351176617930665272242237) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1173482076151608418858342818616049448846454452265384486291126590333420431351176617930665272242237 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (818834562601095556465508328419429415775501877750515162970737639240554333131493081905048407653855049 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G002082F04AtanDown ^ 2)) * q11EdgeS004G002082F04AtanH2)) = N3.frac (818834562601095556465508328419429415775501877750515162970737639240554333131493081905048407653855049) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (818834562601095556465508328419429415775501877750515162970737639240554333131493081905048407653855049 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (818834562601095556465508328419429415775501877750515162970737639240554333131493081905048407653855049 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G002082F04AtanDown ^ 2)) * q11EdgeS004G002082F04AtanH2)) = q11EdgeS004G002082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082F04AtanDown ^ 2) 1 4 q11EdgeS004G002082F04AtanH2 q11EdgeS004G002082F04AtanH1 q11EdgeS004G002082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f8a8e2d45b0ce519 : q11EdgeS004G002082F04AtanH0 = N3.frac (991799849394854801129216976559880456447577533800003105706514656595968116014026298294067548426417905410184971513208684965237) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G002082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F04AtanH0_exact : hsum (-q11EdgeS004G002082F04AtanDown ^ 2) 0 6 = q11EdgeS004G002082F04AtanH0 := by
  have hBridge1 : q11EdgeS004G002082F04AtanDown = N3.frac (93111295941) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (93111295941 : Int) * (93111295941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8669713431812483075481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082F04AtanDown * q11EdgeS004G002082F04AtanDown) = N3.frac (8669713431812483075481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F04AtanDown ^ 2) = (q11EdgeS004G002082F04AtanDown * q11EdgeS004G002082F04AtanDown) := pow_two q11EdgeS004G002082F04AtanDown
  have hBridge8 : (q11EdgeS004G002082F04AtanDown ^ 2) = N3.frac (8669713431812483075481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082F04AtanDown ^ 2)) = N3.frac (-8669713431812483075481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8669713431812483075481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082F04AtanH0 = N3.frac (991799849394854801129216976559880456447577533800003105706514656595968116014026298294067548426417905410184971513208684965237) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f8a8e2d45b0ce519
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082F04AtanH1 = N3.frac (818834562601095556465508328419429415775501877750515162970737639240554333131493081905048407653855049) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_22a5b7bcce2c4249
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-8669713431812483075481 : Int) * (818834562601095556465508328419429415775501877750515162970737639240554333131493081905048407653855049 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2366353668605005888311904661279115169359196439247946733289195672181218462457561638345912586435159692637749696299099984523 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082F04AtanDown ^ 2)) * q11EdgeS004G002082F04AtanH1) = N3.frac (-2366353668605005888311904661279115169359196439247946733289195672181218462457561638345912586435159692637749696299099984523) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2366353668605005888311904661279115169359196439247946733289195672181218462457561638345912586435159692637749696299099984523 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991799849394854801129216976559880456447577533800003105706514656595968116014026298294067548426417905410184971513208684965237 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G002082F04AtanDown ^ 2)) * q11EdgeS004G002082F04AtanH1)) = N3.frac (991799849394854801129216976559880456447577533800003105706514656595968116014026298294067548426417905410184971513208684965237) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991799849394854801129216976559880456447577533800003105706514656595968116014026298294067548426417905410184971513208684965237 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991799849394854801129216976559880456447577533800003105706514656595968116014026298294067548426417905410184971513208684965237 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G002082F04AtanDown ^ 2)) * q11EdgeS004G002082F04AtanH1)) = q11EdgeS004G002082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082F04AtanDown ^ 2) 0 5 q11EdgeS004G002082F04AtanH1 q11EdgeS004G002082F04AtanH0 q11EdgeS004G002082F04AtanH1_exact hBridge33
theorem q11EdgeS004G002082F04AtanP0_exact : (q11EdgeS004G002082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G002082F04AtanP0 := by
  have hBridge1 : q11EdgeS004G002082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G002082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e21b0b057998f51d : q11EdgeS004G002082F04AtanP1 = N3.frac (8669713431812483075481) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G002082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F04AtanP1_exact : (q11EdgeS004G002082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G002082F04AtanP1 := by
  have hBridge1 : q11EdgeS004G002082F04AtanP1 = N3.frac (8669713431812483075481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e21b0b057998f51d
  have hBridge2 : q11EdgeS004G002082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G002082F04AtanDown = N3.frac (93111295941) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (93111295941 : Int) * (93111295941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8669713431812483075481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082F04AtanDown * q11EdgeS004G002082F04AtanDown) = N3.frac (8669713431812483075481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F04AtanDown ^ 2) = (q11EdgeS004G002082F04AtanDown * q11EdgeS004G002082F04AtanDown) := pow_two q11EdgeS004G002082F04AtanDown
  have hBridge10 : (q11EdgeS004G002082F04AtanDown ^ 2) = N3.frac (8669713431812483075481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8669713431812483075481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8669713431812483075481 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082F04AtanP0 * (q11EdgeS004G002082F04AtanDown ^ 2)) = N3.frac (8669713431812483075481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8669713431812483075481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8669713431812483075481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082F04AtanP0 * (q11EdgeS004G002082F04AtanDown ^ 2)) = q11EdgeS004G002082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F04AtanDown ^ 2) 0 q11EdgeS004G002082F04AtanP0 q11EdgeS004G002082F04AtanP1 q11EdgeS004G002082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dfd93ad8e4c3aa63 : q11EdgeS004G002082F04AtanP2 = N3.frac (75163930989749782625575753718565064343381361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G002082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F04AtanP2_exact : (q11EdgeS004G002082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G002082F04AtanP2 := by
  have hBridge1 : q11EdgeS004G002082F04AtanP2 = N3.frac (75163930989749782625575753718565064343381361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dfd93ad8e4c3aa63
  have hBridge2 : q11EdgeS004G002082F04AtanP1 = N3.frac (8669713431812483075481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e21b0b057998f51d
  have hBridge3 : q11EdgeS004G002082F04AtanDown = N3.frac (93111295941) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (93111295941 : Int) * (93111295941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8669713431812483075481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082F04AtanDown * q11EdgeS004G002082F04AtanDown) = N3.frac (8669713431812483075481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F04AtanDown ^ 2) = (q11EdgeS004G002082F04AtanDown * q11EdgeS004G002082F04AtanDown) := pow_two q11EdgeS004G002082F04AtanDown
  have hBridge10 : (q11EdgeS004G002082F04AtanDown ^ 2) = N3.frac (8669713431812483075481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8669713431812483075481 : Int) * (8669713431812483075481 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (75163930989749782625575753718565064343381361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082F04AtanP1 * (q11EdgeS004G002082F04AtanDown ^ 2)) = N3.frac (75163930989749782625575753718565064343381361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (75163930989749782625575753718565064343381361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (75163930989749782625575753718565064343381361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082F04AtanP1 * (q11EdgeS004G002082F04AtanDown ^ 2)) = q11EdgeS004G002082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F04AtanDown ^ 2) 1 q11EdgeS004G002082F04AtanP1 q11EdgeS004G002082F04AtanP2 q11EdgeS004G002082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7422cfe3a5529c72 : q11EdgeS004G002082F04AtanP3 = N3.frac (651649742089660235574078103796070739854796947020672731032131509641) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G002082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F04AtanP3_exact : (q11EdgeS004G002082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G002082F04AtanP3 := by
  have hBridge1 : q11EdgeS004G002082F04AtanP3 = N3.frac (651649742089660235574078103796070739854796947020672731032131509641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7422cfe3a5529c72
  have hBridge2 : q11EdgeS004G002082F04AtanP2 = N3.frac (75163930989749782625575753718565064343381361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dfd93ad8e4c3aa63
  have hBridge3 : q11EdgeS004G002082F04AtanDown = N3.frac (93111295941) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (93111295941 : Int) * (93111295941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8669713431812483075481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082F04AtanDown * q11EdgeS004G002082F04AtanDown) = N3.frac (8669713431812483075481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F04AtanDown ^ 2) = (q11EdgeS004G002082F04AtanDown * q11EdgeS004G002082F04AtanDown) := pow_two q11EdgeS004G002082F04AtanDown
  have hBridge10 : (q11EdgeS004G002082F04AtanDown ^ 2) = N3.frac (8669713431812483075481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (75163930989749782625575753718565064343381361 : Int) * (8669713431812483075481 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (651649742089660235574078103796070739854796947020672731032131509641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082F04AtanP2 * (q11EdgeS004G002082F04AtanDown ^ 2)) = N3.frac (651649742089660235574078103796070739854796947020672731032131509641) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (651649742089660235574078103796070739854796947020672731032131509641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (651649742089660235574078103796070739854796947020672731032131509641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082F04AtanP2 * (q11EdgeS004G002082F04AtanDown ^ 2)) = q11EdgeS004G002082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F04AtanDown ^ 2) 2 q11EdgeS004G002082F04AtanP2 q11EdgeS004G002082F04AtanP3 q11EdgeS004G002082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_70be8e0707188faa : q11EdgeS004G002082F04AtanP4 = N3.frac (5649616521831867737172616531773384519718772376923582313770846642287461404654967082212321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G002082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F04AtanP4_exact : (q11EdgeS004G002082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G002082F04AtanP4 := by
  have hBridge1 : q11EdgeS004G002082F04AtanP4 = N3.frac (5649616521831867737172616531773384519718772376923582313770846642287461404654967082212321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_70be8e0707188faa
  have hBridge2 : q11EdgeS004G002082F04AtanP3 = N3.frac (651649742089660235574078103796070739854796947020672731032131509641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7422cfe3a5529c72
  have hBridge3 : q11EdgeS004G002082F04AtanDown = N3.frac (93111295941) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (93111295941 : Int) * (93111295941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8669713431812483075481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082F04AtanDown * q11EdgeS004G002082F04AtanDown) = N3.frac (8669713431812483075481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F04AtanDown ^ 2) = (q11EdgeS004G002082F04AtanDown * q11EdgeS004G002082F04AtanDown) := pow_two q11EdgeS004G002082F04AtanDown
  have hBridge10 : (q11EdgeS004G002082F04AtanDown ^ 2) = N3.frac (8669713431812483075481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (651649742089660235574078103796070739854796947020672731032131509641 : Int) * (8669713431812483075481 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5649616521831867737172616531773384519718772376923582313770846642287461404654967082212321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082F04AtanP3 * (q11EdgeS004G002082F04AtanDown ^ 2)) = N3.frac (5649616521831867737172616531773384519718772376923582313770846642287461404654967082212321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5649616521831867737172616531773384519718772376923582313770846642287461404654967082212321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5649616521831867737172616531773384519718772376923582313770846642287461404654967082212321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082F04AtanP3 * (q11EdgeS004G002082F04AtanDown ^ 2)) = q11EdgeS004G002082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F04AtanDown ^ 2) 3 q11EdgeS004G002082F04AtanP3 q11EdgeS004G002082F04AtanP4 q11EdgeS004G002082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d9e4284be8ef0697 : q11EdgeS004G002082F04AtanP5 = N3.frac (48980556243915466251727237590020777686044428428567680316345826102489252121034212944457196472002034535511201401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G002082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F04AtanP5_exact : (q11EdgeS004G002082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G002082F04AtanP5 := by
  have hBridge1 : q11EdgeS004G002082F04AtanP5 = N3.frac (48980556243915466251727237590020777686044428428567680316345826102489252121034212944457196472002034535511201401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d9e4284be8ef0697
  have hBridge2 : q11EdgeS004G002082F04AtanP4 = N3.frac (5649616521831867737172616531773384519718772376923582313770846642287461404654967082212321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_70be8e0707188faa
  have hBridge3 : q11EdgeS004G002082F04AtanDown = N3.frac (93111295941) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (93111295941 : Int) * (93111295941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8669713431812483075481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082F04AtanDown * q11EdgeS004G002082F04AtanDown) = N3.frac (8669713431812483075481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F04AtanDown ^ 2) = (q11EdgeS004G002082F04AtanDown * q11EdgeS004G002082F04AtanDown) := pow_two q11EdgeS004G002082F04AtanDown
  have hBridge10 : (q11EdgeS004G002082F04AtanDown ^ 2) = N3.frac (8669713431812483075481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5649616521831867737172616531773384519718772376923582313770846642287461404654967082212321 : Int) * (8669713431812483075481 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (48980556243915466251727237590020777686044428428567680316345826102489252121034212944457196472002034535511201401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082F04AtanP4 * (q11EdgeS004G002082F04AtanDown ^ 2)) = N3.frac (48980556243915466251727237590020777686044428428567680316345826102489252121034212944457196472002034535511201401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48980556243915466251727237590020777686044428428567680316345826102489252121034212944457196472002034535511201401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (48980556243915466251727237590020777686044428428567680316345826102489252121034212944457196472002034535511201401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082F04AtanP4 * (q11EdgeS004G002082F04AtanDown ^ 2)) = q11EdgeS004G002082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F04AtanDown ^ 2) 4 q11EdgeS004G002082F04AtanP4 q11EdgeS004G002082F04AtanP5 q11EdgeS004G002082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cf852d9dce0442b2 : q11EdgeS004G002082F04AtanP6 = N3.frac (424647386365520702767053394296316617199240954458920197994385194224724135434203628648120093041456697893582585165897033053809675948881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G002082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F04AtanP6_exact : (q11EdgeS004G002082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G002082F04AtanP6 := by
  have hBridge1 : q11EdgeS004G002082F04AtanP6 = N3.frac (424647386365520702767053394296316617199240954458920197994385194224724135434203628648120093041456697893582585165897033053809675948881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cf852d9dce0442b2
  have hBridge2 : q11EdgeS004G002082F04AtanP5 = N3.frac (48980556243915466251727237590020777686044428428567680316345826102489252121034212944457196472002034535511201401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d9e4284be8ef0697
  have hBridge3 : q11EdgeS004G002082F04AtanDown = N3.frac (93111295941) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (93111295941 : Int) * (93111295941 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8669713431812483075481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082F04AtanDown * q11EdgeS004G002082F04AtanDown) = N3.frac (8669713431812483075481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F04AtanDown ^ 2) = (q11EdgeS004G002082F04AtanDown * q11EdgeS004G002082F04AtanDown) := pow_two q11EdgeS004G002082F04AtanDown
  have hBridge10 : (q11EdgeS004G002082F04AtanDown ^ 2) = N3.frac (8669713431812483075481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48980556243915466251727237590020777686044428428567680316345826102489252121034212944457196472002034535511201401 : Int) * (8669713431812483075481 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (424647386365520702767053394296316617199240954458920197994385194224724135434203628648120093041456697893582585165897033053809675948881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082F04AtanP5 * (q11EdgeS004G002082F04AtanDown ^ 2)) = N3.frac (424647386365520702767053394296316617199240954458920197994385194224724135434203628648120093041456697893582585165897033053809675948881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (424647386365520702767053394296316617199240954458920197994385194224724135434203628648120093041456697893582585165897033053809675948881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (424647386365520702767053394296316617199240954458920197994385194224724135434203628648120093041456697893582585165897033053809675948881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082F04AtanP5 * (q11EdgeS004G002082F04AtanDown ^ 2)) = q11EdgeS004G002082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F04AtanDown ^ 2) 5 q11EdgeS004G002082F04AtanP5 q11EdgeS004G002082F04AtanP6 q11EdgeS004G002082F04AtanP5_exact hBridge19
def q11EdgeS004G002082F04AtanSeries : QI := ⟨((1451340834839975646942172297435006444737536788462552340655631571964331783456027418254967726571494066079629565463767526759275280126815275411542528104283325600811 : Rat) / (5005 * 2 ^ 520)), ((1451340834855630443827219926721317846035410857954276585751674570277385587325098775238596448114118745730779441257044526169085241644330556021237735460200977787861 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G002082F04AtanShifted : QI := ⟨((1451340834839975646942172297435006444737536788462552340655631571964331783456027418254967726571494066079629565463767526759275280126815275411542528104283325600811 : Rat) / (5005 * 2 ^ 520)), ((1451340834855630443827219926721317846035410857954276585751674570277385587325098775238596448114118745730779441257044526169085241644330556021237735460200977787861 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G002082F04AtanPositive : QI := ⟨((487015047728053763270883297769406678749537302020234741532796904833548210493168064167679358310967555752114023470691781208719121982786529143746382032862075459398141292848687423 : Rat) / (95462799072265625 * 2 ^ 520)), ((487015047728352354826878159563090601619345214908575313465153296883453928587118709252378756935862419853587515202279256976407174763201133041716289721589723368424379401082951361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS004G002082F04AtanValue : QI := ⟨((1634219157421 : Rat) / 1099511627776), ((1634219157423 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e7601d3cd8eb92cd : q11EdgeS004G002082F04AtanSeries.lo = N3.frac (1451340834839975646942172297435006444737536788462552340655631571964331783456027418254967726571494066079629565463767526759275280126815275411542528104283325600811) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7611de48cbdde3da : q11EdgeS004G002082F04AtanSeries.hi = N3.frac (1451340834855630443827219926721317846035410857954276585751674570277385587325098775238596448114118745730779441257044526169085241644330556021237735460200977787861) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F04AtanSeries_exact : atser q11EdgeS004G002082F04AtanRatio = q11EdgeS004G002082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G002082F04AtanRatio q11EdgeS004G002082F04AtanDown q11EdgeS004G002082F04AtanUp q11EdgeS004G002082F04AtanH0 q11EdgeS004G002082F04AtanP6 q11EdgeS004G002082F04AtanSeries
    q11EdgeS004G002082F04AtanDown_exact q11EdgeS004G002082F04AtanUp_exact q11EdgeS004G002082F04AtanH0_exact q11EdgeS004G002082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082F04AtanDown = N3.frac (93111295941) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G002082F04AtanUp = N3.frac (46555647971) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G002082F04AtanH0 = N3.frac (991799849394854801129216976559880456447577533800003105706514656595968116014026298294067548426417905410184971513208684965237) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f8a8e2d45b0ce519
  have hBridge7 : q11EdgeS004G002082F04AtanP6 = N3.frac (424647386365520702767053394296316617199240954458920197994385194224724135434203628648120093041456697893582585165897033053809675948881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cf852d9dce0442b2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (93111295941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93111295941 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G002082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (93111295941 : Int) * (991799849394854801129216976559880456447577533800003105706514656595968116014026298294067548426417905410184971513208684965237 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (92347769291243555150667222886068289287872553302195019482158392081961174917582223967415666946176546453189077878117028456289619604203017 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G002082F04AtanDown * q11EdgeS004G002082F04AtanH0) = N3.frac (92347769291243555150667222886068289287872553302195019482158392081961174917582223967415666946176546453189077878117028456289619604203017) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (93111295941 : Int) * (424647386365520702767053394296316617199240954458920197994385194224724135434203628648120093041456697893582585165897033053809675948881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (39539468462452166553905406180872897990274535071191822082757514475807053033499498600711175736491529379305999412105675225407131714765568778792021 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G002082F04AtanDown * q11EdgeS004G002082F04AtanP6) = N3.frac (39539468462452166553905406180872897990274535071191822082757514475807053033499498600711175736491529379305999412105675225407131714765568778792021) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (39539468462452166553905406180872897990274535071191822082757514475807053033499498600711175736491529379305999412105675225407131714765568778792021 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (39539468462452166553905406180872897990274535071191822082757514475807053033499498600711175736491529379305999412105675225407131714765568778792021 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G002082F04AtanDown * q11EdgeS004G002082F04AtanP6) / (13 : Rat)) = N3.frac (39539468462452166553905406180872897990274535071191822082757514475807053033499498600711175736491529379305999412105675225407131714765568778792021) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((92347769291243555150667222886068289287872553302195019482158392081961174917582223967415666946176546453189077878117028456289619604203017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (39539468462452166553905406180872897990274535071191822082757514475807053033499498600711175736491529379305999412105675225407131714765568778792021 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1451340834839975646942172297435006444737536788462552340655631571964331783456027418254967726571494066079629565463767526759275280126815275411542528104283325600811 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G002082F04AtanDown * q11EdgeS004G002082F04AtanH0) - ((q11EdgeS004G002082F04AtanDown * q11EdgeS004G002082F04AtanP6) / (13 : Rat))) = N3.frac (1451340834839975646942172297435006444737536788462552340655631571964331783456027418254967726571494066079629565463767526759275280126815275411542528104283325600811) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((92347769291243555150667222886068289287872553302195019482158392081961174917582223967415666946176546453189077878117028456289619604203017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (39539468462452166553905406180872897990274535071191822082757514475807053033499498600711175736491529379305999412105675225407131714765568778792021 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1451340834840006092332888385603252951900296060594004852047636389667335506742173789685803521185416613684946663941389592378822601496738838902962897592242995456981 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G002082F04AtanDown * q11EdgeS004G002082F04AtanH0) + ((q11EdgeS004G002082F04AtanDown * q11EdgeS004G002082F04AtanP6) / (13 : Rat))) = N3.frac (1451340834840006092332888385603252951900296060594004852047636389667335506742173789685803521185416613684946663941389592378822601496738838902962897592242995456981) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((46555647971 : Int) * 1099511627776 - (93111295941 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G002082F04AtanUp - q11EdgeS004G002082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1451340834840006092332888385603252951900296060594004852047636389667335506742173789685803521185416613684946663941389592378822601496738838902962897592242995456981 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1451340834855630443827219926721317846035410857954276585751674570277385587325098775238596448114118745730779441257044526169085241644330556021237735460200977787861 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G002082F04AtanDown * q11EdgeS004G002082F04AtanH0) + ((q11EdgeS004G002082F04AtanDown * q11EdgeS004G002082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G002082F04AtanUp - q11EdgeS004G002082F04AtanDown)) = N3.frac (1451340834855630443827219926721317846035410857954276585751674570277385587325098775238596448114118745730779441257044526169085241644330556021237735460200977787861) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G002082F04AtanSeries.lo = N3.frac (1451340834839975646942172297435006444737536788462552340655631571964331783456027418254967726571494066079629565463767526759275280126815275411542528104283325600811) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7601d3cd8eb92cd
  have hBridge52 : q11EdgeS004G002082F04AtanSeries.hi = N3.frac (1451340834855630443827219926721317846035410857954276585751674570277385587325098775238596448114118745730779441257044526169085241644330556021237735460200977787861) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7611de48cbdde3da
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1451340834839975646942172297435006444737536788462552340655631571964331783456027418254967726571494066079629565463767526759275280126815275411542528104283325600811 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1451340834839975646942172297435006444737536788462552340655631571964331783456027418254967726571494066079629565463767526759275280126815275411542528104283325600811 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G002082F04AtanDown * q11EdgeS004G002082F04AtanH0) - ((q11EdgeS004G002082F04AtanDown * q11EdgeS004G002082F04AtanP6) / (13 : Rat))) = q11EdgeS004G002082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1451340834855630443827219926721317846035410857954276585751674570277385587325098775238596448114118745730779441257044526169085241644330556021237735460200977787861 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1451340834855630443827219926721317846035410857954276585751674570277385587325098775238596448114118745730779441257044526169085241644330556021237735460200977787861 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G002082F04AtanDown * q11EdgeS004G002082F04AtanH0) + ((q11EdgeS004G002082F04AtanDown * q11EdgeS004G002082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G002082F04AtanUp - q11EdgeS004G002082F04AtanDown)) = q11EdgeS004G002082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a410bb8aae4ba4df : q11EdgeS004G002082F04AtanShifted.lo = N3.frac (1451340834839975646942172297435006444737536788462552340655631571964331783456027418254967726571494066079629565463767526759275280126815275411542528104283325600811) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b49cc974076be202 : q11EdgeS004G002082F04AtanShifted.hi = N3.frac (1451340834855630443827219926721317846035410857954276585751674570277385587325098775238596448114118745730779441257044526169085241644330556021237735460200977787861) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F04AtanShifted_exact : atanS q11EdgeS004G002082F04AtanReduced = q11EdgeS004G002082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G002082F04AtanReduced q11EdgeS004G002082F04AtanRatio q11EdgeS004G002082F04AtanIndex q11EdgeS004G002082F04AtanSeries q11EdgeS004G002082F04AtanShifted
    q11EdgeS004G002082F04AtanIndex_exact q11EdgeS004G002082F04AtanRatio_exact q11EdgeS004G002082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082F04AtanSeries.lo = N3.frac (1451340834839975646942172297435006444737536788462552340655631571964331783456027418254967726571494066079629565463767526759275280126815275411542528104283325600811) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7601d3cd8eb92cd
  have hBridge5 : q11EdgeS004G002082F04AtanSeries.hi = N3.frac (1451340834855630443827219926721317846035410857954276585751674570277385587325098775238596448114118745730779441257044526169085241644330556021237735460200977787861) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7611de48cbdde3da
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1451340834839975646942172297435006444737536788462552340655631571964331783456027418254967726571494066079629565463767526759275280126815275411542528104283325600811 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1451340834839975646942172297435006444737536788462552340655631571964331783456027418254967726571494066079629565463767526759275280126815275411542528104283325600811 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G002082F04AtanSeries.lo) = N3.frac (1451340834839975646942172297435006444737536788462552340655631571964331783456027418254967726571494066079629565463767526759275280126815275411542528104283325600811) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1451340834855630443827219926721317846035410857954276585751674570277385587325098775238596448114118745730779441257044526169085241644330556021237735460200977787861 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1451340834855630443827219926721317846035410857954276585751674570277385587325098775238596448114118745730779441257044526169085241644330556021237735460200977787861 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G002082F04AtanSeries.hi) = N3.frac (1451340834855630443827219926721317846035410857954276585751674570277385587325098775238596448114118745730779441257044526169085241644330556021237735460200977787861) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G002082F04AtanShifted.lo = N3.frac (1451340834839975646942172297435006444737536788462552340655631571964331783456027418254967726571494066079629565463767526759275280126815275411542528104283325600811) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a410bb8aae4ba4df
  have hBridge17 : q11EdgeS004G002082F04AtanShifted.hi = N3.frac (1451340834855630443827219926721317846035410857954276585751674570277385587325098775238596448114118745730779441257044526169085241644330556021237735460200977787861) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b49cc974076be202
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1451340834839975646942172297435006444737536788462552340655631571964331783456027418254967726571494066079629565463767526759275280126815275411542528104283325600811 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1451340834839975646942172297435006444737536788462552340655631571964331783456027418254967726571494066079629565463767526759275280126815275411542528104283325600811 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G002082F04AtanSeries.lo) = q11EdgeS004G002082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1451340834855630443827219926721317846035410857954276585751674570277385587325098775238596448114118745730779441257044526169085241644330556021237735460200977787861 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1451340834855630443827219926721317846035410857954276585751674570277385587325098775238596448114118745730779441257044526169085241644330556021237735460200977787861 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G002082F04AtanSeries.hi) = q11EdgeS004G002082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G002082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e4eb5339ef54b525 : q11EdgeS004G002082F04AtanPositive.lo = N3.frac (487015047728053763270883297769406678749537302020234741532796904833548210493168064167679358310967555752114023470691781208719121982786529143746382032862075459398141292848687423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b6872739dfef8a6e : q11EdgeS004G002082F04AtanPositive.hi = N3.frac (487015047728352354826878159563090601619345214908575313465153296883453928587118709252378756935862419853587515202279256976407174763201133041716289721589723368424379401082951361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F04AtanPositive_exact : atanP q11EdgeS004G002082F04AtanMagnitude = q11EdgeS004G002082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G002082F04AtanMagnitude q11EdgeS004G002082F04AtanReduced q11EdgeS004G002082F04AtanShifted q11EdgeS004G002082F04AtanPositive
    q11EdgeS004G002082F04AtanReduced_exact q11EdgeS004G002082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082F04AtanMagnitude = N3.frac (1443230499804727249261) (122218864070000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt7 : (1 : Int) * 122218864070000000000 < (1443230499804727249261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1321011635734727249260 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G002082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G002082F04AtanShifted.lo = N3.frac (1451340834839975646942172297435006444737536788462552340655631571964331783456027418254967726571494066079629565463767526759275280126815275411542528104283325600811) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a410bb8aae4ba4df
  have hBridge24 : q11EdgeS004G002082F04AtanShifted.hi = N3.frac (1451340834855630443827219926721317846035410857954276585751674570277385587325098775238596448114118745730779441257044526169085241644330556021237735460200977787861) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b49cc974076be202
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1451340834855630443827219926721317846035410857954276585751674570277385587325098775238596448114118745730779441257044526169085241644330556021237735460200977787861 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (487015047728053763270883297769406678749537302020234741532796904833548210493168064167679358310967555752114023470691781208719121982786529143746382032862075459398141292848687423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G002082F04AtanShifted.hi) = N3.frac (487015047728053763270883297769406678749537302020234741532796904833548210493168064167679358310967555752114023470691781208719121982786529143746382032862075459398141292848687423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1451340834839975646942172297435006444737536788462552340655631571964331783456027418254967726571494066079629565463767526759275280126815275411542528104283325600811 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (487015047728352354826878159563090601619345214908575313465153296883453928587118709252378756935862419853587515202279256976407174763201133041716289721589723368424379401082951361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G002082F04AtanShifted.lo) = N3.frac (487015047728352354826878159563090601619345214908575313465153296883453928587118709252378756935862419853587515202279256976407174763201133041716289721589723368424379401082951361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G002082F04AtanPositive.lo = N3.frac (487015047728053763270883297769406678749537302020234741532796904833548210493168064167679358310967555752114023470691781208719121982786529143746382032862075459398141292848687423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4eb5339ef54b525
  have hBridge46 : q11EdgeS004G002082F04AtanPositive.hi = N3.frac (487015047728352354826878159563090601619345214908575313465153296883453928587118709252378756935862419853587515202279256976407174763201133041716289721589723368424379401082951361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6872739dfef8a6e
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (487015047728053763270883297769406678749537302020234741532796904833548210493168064167679358310967555752114023470691781208719121982786529143746382032862075459398141292848687423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (487015047728053763270883297769406678749537302020234741532796904833548210493168064167679358310967555752114023470691781208719121982786529143746382032862075459398141292848687423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G002082F04AtanShifted.hi) = q11EdgeS004G002082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (487015047728352354826878159563090601619345214908575313465153296883453928587118709252378756935862419853587515202279256976407174763201133041716289721589723368424379401082951361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (487015047728352354826878159563090601619345214908575313465153296883453928587118709252378756935862419853587515202279256976407174763201133041716289721589723368424379401082951361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G002082F04AtanShifted.lo) = q11EdgeS004G002082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G002082F04AtanValue_exact : atanI q11EdgeS004G002082F04AtanArgument = q11EdgeS004G002082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G002082F04AtanArgument q11EdgeS004G002082F04AtanMagnitude q11EdgeS004G002082F04AtanPositive q11EdgeS004G002082F04AtanValue
    q11EdgeS004G002082F04AtanMagnitude_exact q11EdgeS004G002082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082F04AtanArgument = N3.frac (1443230499804727249261) (122218864070000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt7 : (0 : Int) * 122218864070000000000 ≤ (1443230499804727249261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1443230499804727249261 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G002082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G002082F04AtanPositive.lo = N3.frac (487015047728053763270883297769406678749537302020234741532796904833548210493168064167679358310967555752114023470691781208719121982786529143746382032862075459398141292848687423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4eb5339ef54b525
  have hBridge10 : q11EdgeS004G002082F04AtanPositive.hi = N3.frac (487015047728352354826878159563090601619345214908575313465153296883453928587118709252378756935862419853587515202279256976407174763201133041716289721589723368424379401082951361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6872739dfef8a6e
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1634219157421 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (487015047728053763270883297769406678749537302020234741532796904833548210493168064167679358310967555752114023470691781208719121982786529143746382032862075459398141292848687423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 179343409819076087896871169924816788359905334627452254605751270933368016415657148797293438435488688728211033286090608144403922775648516914019353445547800568901416527748661248 rfl
  have hInt13 : (487015047728053763270883297769406678749537302020234741532796904833548210493168064167679358310967555752114023470691781208719121982786529143746382032862075459398141292848687423 : Int) * 1099511627776 < ((1634219157421 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 148322990031327713291449118727625886776980534181458530821526195013054976604450774146521897806334317402592723795078154963618724604594610930618832166148737031098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS004G002082F04AtanPositive.lo) = N3.frac (1634219157421) 1099511627776 := root129_rdn_cert (1634219157421 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1634219157423 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (487015047728352354826878159563090601619345214908575313465153296883453928587118709252378756935862419853587515202279256976407174763201133041716289721589723368424379401082951361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 179981897740751428574111991496105737527571442626535855328735333796794899078638399559926167267092216509629634070567981817845099414573213766775246623093088447319828135344603135 rfl
  have hInt17 : (487015047728352354826878159563090601619345214908575313465153296883453928587118709252378756935862419853587515202279256976407174763201133041716289721589723368424379401082951361 : Int) * 1099511627776 ≤ (1634219157423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 147684502109652372614208297156336937609314426182374930098542132149628093941469523383889168974730789621174123010600781290177547965669914077862938988603449152680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS004G002082F04AtanPositive.hi) = N3.frac (1634219157423) 1099511627776 := root129_rup_cert (1634219157423 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G002082F04AtanValue.lo = N3.frac (1634219157421) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G002082F04AtanValue.hi = N3.frac (1634219157423) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1634219157421 : Int) * 1099511627776 = (1634219157421 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G002082F04AtanPositive.lo) = q11EdgeS004G002082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1634219157423 : Int) * 1099511627776 = (1634219157423 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G002082F04AtanPositive.hi) = q11EdgeS004G002082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G002082F04 : EV := ⟨⟨((7680648579453 : Rat) / 1099511627776), ((3840324290319 : Rat) / 549755813888)⟩, ⟨((1050641240249 : Rat) / 549755813888), ((4202564961347 : Rat) / 2199023255552)⟩, ⟨((1634219157421 : Rat) / 1099511627776), ((1634219157423 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G002082F04AtU_exact : edge q11EdgeS004G002082F04U q11EdgeS004G002082Y = q11EdgeS004G002082F04 := by
  refine q11Edge082_exact q11EdgeS004G002082F04U q11EdgeS004G002082Y q11EdgeS004G002082F04LogArgument q11EdgeS004G002082F04AtanArgument q11EdgeS004G002082F04LogValue q11EdgeS004G002082F04AtanValue q11EdgeS004G002082F04
    q11EdgeS004G002082F04LogArgument_exact q11EdgeS004G002082F04AtanArgument_exact q11EdgeS004G002082F04LogValue_exact q11EdgeS004G002082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082F04U = N3.frac (1443230499804727249261) (214242149019432445000) := rfl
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
  have hInt18 : (0 : Int) * 214242149019432445000 ≤ (1443230499804727249261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1443230499804727249261 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G002082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42848429803886489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42848429803886488 rfl
  have hInt22 : (0 : Int) * 42848429803886489 ≤ (24443772814000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24443772814000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G002082F04LogValue.lo = N3.frac (1050641240249) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G002082F04LogValue.hi = N3.frac (4202564961347) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1050641240249 : Int) * (549755813888 : Int) = (1050641240249 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F04LogValue.lo) = N3.frac (1050641240249) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4202564961347 : Int) * (2199023255552 : Int) = (4202564961347 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F04LogValue.hi) = N3.frac (4202564961347) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G002082F04AtanValue.lo = N3.frac (1634219157421) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G002082F04AtanValue.hi = N3.frac (1634219157423) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1050641240249 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (500885426361 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F04LogValue.lo) - (1 : Rat)) = N3.frac (500885426361) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (117780867003292264928808796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1443230499804727249261 : Int) * (500885426361 : Int) * (117780867003292264928808796160000 : Int) = (722893124231889935489410707169221 : Int) * 214242149019432445000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F04LogValue.lo) - (1 : Rat))) = N3.frac (722893124231889935489410707169221) (117780867003292264928808796160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (368065209385288327902527488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (24443772814000000 : Int) * (1634219157421 : Int) * (368065209385288327902527488 : Int) = (312081889158479891817921875 : Int) * 42848429803886489 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G002082Y * q11EdgeS004G002082F04AtanValue.lo) = N3.frac (312081889158479891817921875) (368065209385288327902527488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (117780867003292264928808796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (368065209385288327902527488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (117780867003292264928808796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((722893124231889935489410707169221 : Int) * 368065209385288327902527488 + (312081889158479891817921875 : Int) * 117780867003292264928808796160000) * (117780867003292264928808796160000 : Int) = (822759328762603500871145707169221 : Int) * 117780867003292264928808796160000 * 368065209385288327902527488 := rfl
  have hBridge57 : ((q11EdgeS004G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082F04AtanValue.lo)) = N3.frac (822759328762603500871145707169221) (117780867003292264928808796160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4202564961347 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2003541705795 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F04LogValue.hi) - (1 : Rat)) = N3.frac (2003541705795) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (94224693602633811943047036928000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1443230499804727249261 : Int) * (2003541705795 : Int) * (94224693602633811943047036928000 : Int) = (578314499486826729477820418633499 : Int) * 214242149019432445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F04LogValue.hi) - (1 : Rat))) = N3.frac (578314499486826729477820418633499) (94224693602633811943047036928000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (368065209385288327902527488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (24443772814000000 : Int) * (1634219157423 : Int) * (368065209385288327902527488 : Int) = (312081889158861825768140625 : Int) * 42848429803886489 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G002082Y * q11EdgeS004G002082F04AtanValue.hi) = N3.frac (312081889158861825768140625) (368065209385288327902527488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (94224693602633811943047036928000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (368065209385288327902527488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (94224693602633811943047036928000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((578314499486826729477820418633499 : Int) * 368065209385288327902527488 + (312081889158861825768140625 : Int) * 94224693602633811943047036928000) * (94224693602633811943047036928000 : Int) = (658207463111495356874464418633499 : Int) * 94224693602633811943047036928000 * 368065209385288327902527488 := rfl
  have hBridge77 : ((q11EdgeS004G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082F04AtanValue.hi)) = N3.frac (658207463111495356874464418633499) (94224693602633811943047036928000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (117780867003292264928808796160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7680648579453 : Int) * 117780867003292264928808796160000 ≤ (822759328762603500871145707169221 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79855418871438117949773495402496 rfl
  have hInt80 : (822759328762603500871145707169221 : Int) * 1099511627776 < ((7680648579453 : Int)+1) * 117780867003292264928808796160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37925448131854146979035300757503 rfl
  have hBridge81 : (rdn ((q11EdgeS004G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082F04AtanValue.lo))) = N3.frac (7680648579453) 1099511627776 := root129_rdn_cert (7680648579453 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (94224693602633811943047036928000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7680648580638 : Int)-1) * 94224693602633811943047036928000 < (658207463111495356874464418633499 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6131829279401357940266289332223 rfl
  have hInt84 : (658207463111495356874464418633499 : Int) * 1099511627776 ≤ (7680648580638 : Int) * 94224693602633811943047036928000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88092864323232454002780747595776 rfl
  have hBridge85 : (rup ((q11EdgeS004G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082F04AtanValue.hi))) = N3.frac (7680648580638) 1099511627776 := root129_rup_cert (7680648580638 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G002082F04.g.lo = N3.frac (7680648579453) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7680648579453 : Int) * 1099511627776 = (7680648579453 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082F04AtanValue.lo))) = q11EdgeS004G002082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G002082F04.g.hi = N3.frac (3840324290319) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7680648580638 : Int) * 549755813888 = (3840324290319 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082F04AtanValue.hi))) = q11EdgeS004G002082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G002082F04.l.lo = N3.frac (1050641240249) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1050641240249 : Int) * 549755813888 = (1050641240249 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F04LogValue.lo) = q11EdgeS004G002082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G002082F04.l.hi = N3.frac (4202564961347) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4202564961347 : Int) * 2199023255552 = (4202564961347 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F04LogValue.hi) = q11EdgeS004G002082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G002082F04.a.lo = N3.frac (1634219157421) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1634219157421 : Int) * 1099511627776 = (1634219157421 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G002082F04AtanValue.lo = q11EdgeS004G002082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G002082F04.a.hi = N3.frac (1634219157423) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1634219157423 : Int) * 1099511627776 = (1634219157423 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G002082F04AtanValue.hi = q11EdgeS004G002082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G002082F04_exact : edge (q11EdgeS004G002082X + frequencyEdge 4) q11EdgeS004G002082Y = q11EdgeS004G002082F04 := by
  rw [q11EdgeS004G002082F04U_exact]
  exact q11EdgeS004G002082F04AtU_exact

end Li2Lean.P0.Q11Data
end
