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
def q11EdgeS004G002082F00U : Rat := ((586261903726997469261 : Rat) / 214242149019432445000)
def q11EdgeS004G002082F00LogArgument : Rat := ((358640470496164386103701047677898639886121 : Rat) / 45899698416464698554626229918678025000000)
def q11EdgeS004G002082F00AtanArgument : Rat := ((586261903726997469261 : Rat) / 122218864070000000000)
theorem q11EdgeS004G002082F00U_exact : q11EdgeS004G002082X + frequencyEdge 0 = q11EdgeS004G002082F00U := by
  have hBridge1 : q11EdgeS004G002082X = N3.frac (479140829217281246761) (214242149019432445000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((479140829217281246761 : Int) * 2 + (1 : Int) * 214242149019432445000) * (214242149019432445000 : Int) = (586261903726997469261 : Int) * 214242149019432445000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G002082X + frequencyEdge 0) = N3.frac (586261903726997469261) (214242149019432445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G002082F00U = N3.frac (586261903726997469261) (214242149019432445000) := rfl
  have hInt9 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (586261903726997469261 : Int) * 214242149019432445000 = (586261903726997469261 : Int) * 214242149019432445000 := rfl
  have hBridge12 : (q11EdgeS004G002082X + frequencyEdge 0) = q11EdgeS004G002082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G002082F00LogArgument_exact : q11EdgeS004G002082F00U ^ 2 + q11EdgeS004G002082Y ^ 2 = q11EdgeS004G002082F00LogArgument := by
  have hBridge1 : q11EdgeS004G002082F00U = N3.frac (586261903726997469261) (214242149019432445000) := rfl
  have hInt2 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (586261903726997469261 : Int) * (586261903726997469261 : Int) * (45899698416464698554626229918678025000000 : Int) = (343703019761603249138801047677898639886121 : Int) * 214242149019432445000 * 214242149019432445000 := rfl
  have hBridge6 : (q11EdgeS004G002082F00U * q11EdgeS004G002082F00U) = N3.frac (343703019761603249138801047677898639886121) (45899698416464698554626229918678025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F00U ^ 2) = (q11EdgeS004G002082F00U * q11EdgeS004G002082F00U) := pow_two q11EdgeS004G002082F00U
  have hBridge8 : (q11EdgeS004G002082F00U ^ 2) = N3.frac (343703019761603249138801047677898639886121) (45899698416464698554626229918678025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((343703019761603249138801047677898639886121 : Int) * 1835987936658587942185049196747121 + (597498029382445478596000000000000 : Int) * 45899698416464698554626229918678025000000) * (45899698416464698554626229918678025000000 : Int) = (358640470496164386103701047677898639886121 : Int) * 45899698416464698554626229918678025000000 * 1835987936658587942185049196747121 := rfl
  have hBridge21 : ((q11EdgeS004G002082F00U ^ 2) + (q11EdgeS004G002082Y ^ 2)) = N3.frac (358640470496164386103701047677898639886121) (45899698416464698554626229918678025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G002082F00LogArgument = N3.frac (358640470496164386103701047677898639886121) (45899698416464698554626229918678025000000) := rfl
  have hInt23 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (358640470496164386103701047677898639886121 : Int) * 45899698416464698554626229918678025000000 = (358640470496164386103701047677898639886121 : Int) * 45899698416464698554626229918678025000000 := rfl
  have hBridge26 : ((q11EdgeS004G002082F00U ^ 2) + (q11EdgeS004G002082Y ^ 2)) = q11EdgeS004G002082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G002082F00AtanArgument_exact : q11EdgeS004G002082F00U / q11EdgeS004G002082Y = q11EdgeS004G002082F00AtanArgument := by
  have hBridge1 : q11EdgeS004G002082F00U = N3.frac (586261903726997469261) (214242149019432445000) := rfl
  have hBridge2 : q11EdgeS004G002082Y = N3.frac (24443772814000000) (42848429803886489) := rfl
  have hInt3 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (24443772814000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (586261903726997469261 : Int) * 42848429803886489 * (122218864070000000000 : Int) = (586261903726997469261 : Int) * 214242149019432445000 * (24443772814000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G002082F00U / q11EdgeS004G002082Y) = N3.frac (586261903726997469261) (122218864070000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G002082F00AtanArgument = N3.frac (586261903726997469261) (122218864070000000000) := rfl
  have hInt10 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (586261903726997469261 : Int) * 122218864070000000000 = (586261903726997469261 : Int) * 122218864070000000000 := rfl
  have hBridge13 : (q11EdgeS004G002082F00U / q11EdgeS004G002082Y) = q11EdgeS004G002082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G002082F00LogK : Int := 3
def q11EdgeS004G002082F00LogDown : Rat := ((1073888775705 : Rat) / 1099511627776)
def q11EdgeS004G002082F00LogUp : Rat := ((536944387853 : Rat) / 549755813888)
def q11EdgeS004G002082F00LogY : Rat := ((-25622852071 : Rat) / 2173400403481)
theorem q11EdgeS004G002082F00LogK_exact : logRed q11EdgeS004G002082F00LogArgument = q11EdgeS004G002082F00LogK := by
  have hBridge1 : q11EdgeS004G002082F00LogArgument = N3.frac (358640470496164386103701047677898639886121) (45899698416464698554626229918678025000000) := rfl
  have hInt2 : (45899698416464698554626229918678025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7636562197888555412637703818270522999719 : Int) * 358640470496164386103701047677898639886121 + (59668807293111664334429885146168547791659 : Int) * 45899698416464698554626229918678025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G002082F00LogArgument.num = (358640470496164386103701047677898639886121 : Int) ∧ q11EdgeS004G002082F00LogArgument.den = (45899698416464698554626229918678025000000 : Nat) := N3.canonical hInt2 (-7636562197888555412637703818270522999719) (59668807293111664334429885146168547791659) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 358640470496164386103701047677898639886121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (358640470496164386103701047677898639886121 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 358640470496164386103701047677898639886121 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 45899698416464698554626229918678025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (45899698416464698554626229918678025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 45899698416464698554626229918678025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (367197587331717588437009839349424200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (358640470496164386103701047677898639886121 : Int) * 1 * (367197587331717588437009839349424200000000 : Int) = (358640470496164386103701047677898639886121 : Int) * 45899698416464698554626229918678025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G002082F00LogArgument / pow2z (3 : Int)) = N3.frac (358640470496164386103701047677898639886121) (367197587331717588437009839349424200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (367197587331717588437009839349424200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 367197587331717588437009839349424199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (358640470496164386103701047677898639886121 : Int) * 3 ≤ (4 : Int) * 367197587331717588437009839349424200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 392868937838377195436936214364000880341637 rfl
  have hBridge42 : (q11EdgeS004G002082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (367197587331717588437009839349424200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 367197587331717588437009839349424199999999 rfl
  have hInt45 : (2 : Int) * 367197587331717588437009839349424200000000 ≤ (358640470496164386103701047677898639886121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 341526236825057981437083464334847519658363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G002082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 135 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G002082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G002082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 358640470496164386103701047677898639886121 : Int) - (Nat.log2 45899698416464698554626229918678025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G002082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS004G002082F00LogDown_exact : rdn (q11EdgeS004G002082F00LogArgument / pow2z q11EdgeS004G002082F00LogK) = q11EdgeS004G002082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G002082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G002082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G002082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082F00LogArgument = N3.frac (358640470496164386103701047677898639886121) (45899698416464698554626229918678025000000) := rfl
  have hInt10 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (367197587331717588437009839349424200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (358640470496164386103701047677898639886121 : Int) * 1 * (367197587331717588437009839349424200000000 : Int) = (358640470496164386103701047677898639886121 : Int) * 45899698416464698554626229918678025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082F00LogArgument / pow2z q11EdgeS004G002082F00LogK) = N3.frac (358640470496164386103701047677898639886121) (367197587331717588437009839349424200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (367197587331717588437009839349424200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1073888775705 : Int) * 367197587331717588437009839349424200000000 ≤ (358640470496164386103701047677898639886121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100187767924532380411030645626278980496896 rfl
  have hInt18 : (358640470496164386103701047677898639886121 : Int) * 1099511627776 < ((1073888775705 : Int)+1) * 367197587331717588437009839349424200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 267009819407185208025979193723145219503103 rfl
  have hBridge19 : (rdn (q11EdgeS004G002082F00LogArgument / pow2z q11EdgeS004G002082F00LogK)) = N3.frac (1073888775705) 1099511627776 := root129_rdn_cert (1073888775705 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G002082F00LogDown = N3.frac (1073888775705) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1073888775705 : Int) * 1099511627776 = (1073888775705 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G002082F00LogArgument / pow2z q11EdgeS004G002082F00LogK)) = q11EdgeS004G002082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G002082F00LogUp_exact : rup (q11EdgeS004G002082F00LogArgument / pow2z q11EdgeS004G002082F00LogK) = q11EdgeS004G002082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G002082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G002082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G002082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082F00LogArgument = N3.frac (358640470496164386103701047677898639886121) (45899698416464698554626229918678025000000) := rfl
  have hInt10 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (367197587331717588437009839349424200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (358640470496164386103701047677898639886121 : Int) * 1 * (367197587331717588437009839349424200000000 : Int) = (358640470496164386103701047677898639886121 : Int) * 45899698416464698554626229918678025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082F00LogArgument / pow2z q11EdgeS004G002082F00LogK) = N3.frac (358640470496164386103701047677898639886121) (367197587331717588437009839349424200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (367197587331717588437009839349424200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1073888775706 : Int)-1) * 367197587331717588437009839349424200000000 < (358640470496164386103701047677898639886121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100187767924532380411030645626278980496895 rfl
  have hInt18 : (358640470496164386103701047677898639886121 : Int) * 1099511627776 ≤ (1073888775706 : Int) * 367197587331717588437009839349424200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 267009819407185208025979193723145219503104 rfl
  have hBridge19 : (rup (q11EdgeS004G002082F00LogArgument / pow2z q11EdgeS004G002082F00LogK)) = N3.frac (1073888775706) 1099511627776 := root129_rup_cert (1073888775706 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G002082F00LogUp = N3.frac (536944387853) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1073888775706 : Int) * 549755813888 = (536944387853 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G002082F00LogArgument / pow2z q11EdgeS004G002082F00LogK)) = q11EdgeS004G002082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G002082F00LogY_exact : logCoordinate q11EdgeS004G002082F00LogDown = q11EdgeS004G002082F00LogY := by
  have hBridge1 : q11EdgeS004G002082F00LogDown = N3.frac (1073888775705) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1073888775705 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-25622852071 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G002082F00LogDown - (1 : Rat)) = N3.frac (-25622852071) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1073888775705 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2173400403481 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G002082F00LogDown + (1 : Rat)) = N3.frac (2173400403481) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2173400403481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2173400403481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-25622852071 : Int) * 1099511627776 * (2173400403481 : Int) = (-25622852071 : Int) * 1099511627776 * (2173400403481 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G002082F00LogDown - (1 : Rat)) / (q11EdgeS004G002082F00LogDown + (1 : Rat))) = N3.frac (-25622852071) (2173400403481) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G002082F00LogDown = ((q11EdgeS004G002082F00LogDown - (1 : Rat)) / (q11EdgeS004G002082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G002082F00LogDown = N3.frac (-25622852071) (2173400403481) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G002082F00LogY = N3.frac (-25622852071) (2173400403481) := rfl
  have hInt23 : (2173400403481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2173400403481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-25622852071 : Int) * 2173400403481 = (-25622852071 : Int) * 2173400403481 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G002082F00LogDown = q11EdgeS004G002082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G002082F00LogH0 : Rat := ((8149309163966731353414152783437216946046691997257941779282162647155523943641198191071728751987524799655475399259918578827638188 : Rat) / 8148931599523289871669243307450998457001667390156544646889285922868152037030698255571718978100291785225010931920630936576305465)
def q11EdgeS004G002082F00LogH1 : Rat := ((575090442396837645951384673919616054068043991845125683489586493543824123478597692031295712760285901603 : Rat) / 1725127450312388518623617107562599936338070639585497193876986453532548883396236810125283123512991157065)
def q11EdgeS004G002082F00LogH2 : Rat := ((73049090407857984491201201502590465998456605539797753401820204633153895372128 : Rat) / 365209191349136055781604706771590161314822695315967344831255742975257579992665)
def q11EdgeS004G002082F00LogH3 : Rat := ((2209230948987265980983727266568763517798415573849359 : Rat) / 15462944888128426899467871842022095820963811200594453)
def q11EdgeS004G002082F00LogH4 : Rat := ((51966271227299380706992340 : Rat) / 467643262071285986094818739)
def q11EdgeS004G002082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G002082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G002082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G002082F00LogP1 : Rat := ((656530548252348989041 : Rat) / 4723669313851373596917361)
def q11EdgeS004G002082F00LogP2 : Rat := ((431032360788529944188347461206014738099681 : Rat) / 22313051786621106637038776106813991083641863204321)
def q11EdgeS004G002082F00LogP3 : Rat := ((282985912142997856861326274924479232028436831343188885834595921 : Rat) / 105399478022838688537259655633936554492012321880510056228356635779295116881)
def q11EdgeS004G002082F00LogP4 : Rat := ((185788896046933446170122854288952319625891547290903477437479834834162154207092301761 : Rat) / 497872280032435358910134807377373719000886187470561960714859005348498956247110190512347221793071041)
def q11EdgeS004G002082F00LogP5 : Rat := ((121976085780891889226086355182890712328444201284110410744301006569481357825667289866153182329562054001201 : Rat) / 2351784011406432863396607015137373292063973272772451557543805461145209823096882613440611537691281900497838652790946879242801)
def q11EdgeS004G002082F00LogP6 : Rat := ((80081026471404501896344133945065331204470749372550561000885003888360819289076754452503509965717351677924014803626521349838241 : Rat) / 11109049967486855700585108202655299445823083723119706942017997067819120994568481513978805704066841889445768917318428717269357405054590064571451168161)
theorem q11EdgeS004G002082F00LogH6_exact : hsum (q11EdgeS004G002082F00LogY ^ 2) 6 0 = q11EdgeS004G002082F00LogH6 := by
  have hBridge1 : q11EdgeS004G002082F00LogY = N3.frac (-25622852071) (2173400403481) := rfl
  have hInt2 : (2173400403481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2173400403481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4723669313851373596917361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25622852071 : Int) * (-25622852071 : Int) * (4723669313851373596917361 : Int) = (656530548252348989041 : Int) * 2173400403481 * 2173400403481 := rfl
  have hBridge6 : (q11EdgeS004G002082F00LogY * q11EdgeS004G002082F00LogY) = N3.frac (656530548252348989041) (4723669313851373596917361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F00LogY ^ 2) = (q11EdgeS004G002082F00LogY * q11EdgeS004G002082F00LogY) := pow_two q11EdgeS004G002082F00LogY
  have hBridge8 : (q11EdgeS004G002082F00LogY ^ 2) = N3.frac (656530548252348989041) (4723669313851373596917361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G002082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G002082F00LogH5_exact : hsum (q11EdgeS004G002082F00LogY ^ 2) 5 1 = q11EdgeS004G002082F00LogH5 := by
  have hBridge1 : q11EdgeS004G002082F00LogY = N3.frac (-25622852071) (2173400403481) := rfl
  have hInt2 : (2173400403481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2173400403481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4723669313851373596917361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25622852071 : Int) * (-25622852071 : Int) * (4723669313851373596917361 : Int) = (656530548252348989041 : Int) * 2173400403481 * 2173400403481 := rfl
  have hBridge6 : (q11EdgeS004G002082F00LogY * q11EdgeS004G002082F00LogY) = N3.frac (656530548252348989041) (4723669313851373596917361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F00LogY ^ 2) = (q11EdgeS004G002082F00LogY * q11EdgeS004G002082F00LogY) := pow_two q11EdgeS004G002082F00LogY
  have hBridge8 : (q11EdgeS004G002082F00LogY ^ 2) = N3.frac (656530548252348989041) (4723669313851373596917361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4723669313851373596917361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (656530548252348989041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4723669313851373596917361 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G002082F00LogY ^ 2) * q11EdgeS004G002082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G002082F00LogY ^ 2) * q11EdgeS004G002082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G002082F00LogY ^ 2) * q11EdgeS004G002082F00LogH6)) = q11EdgeS004G002082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082F00LogY ^ 2) 5 0 q11EdgeS004G002082F00LogH6 q11EdgeS004G002082F00LogH5 q11EdgeS004G002082F00LogH6_exact hBridge32
theorem q11EdgeS004G002082F00LogH4_exact : hsum (q11EdgeS004G002082F00LogY ^ 2) 4 2 = q11EdgeS004G002082F00LogH4 := by
  have hBridge1 : q11EdgeS004G002082F00LogY = N3.frac (-25622852071) (2173400403481) := rfl
  have hInt2 : (2173400403481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2173400403481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4723669313851373596917361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25622852071 : Int) * (-25622852071 : Int) * (4723669313851373596917361 : Int) = (656530548252348989041 : Int) * 2173400403481 * 2173400403481 := rfl
  have hBridge6 : (q11EdgeS004G002082F00LogY * q11EdgeS004G002082F00LogY) = N3.frac (656530548252348989041) (4723669313851373596917361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F00LogY ^ 2) = (q11EdgeS004G002082F00LogY * q11EdgeS004G002082F00LogY) := pow_two q11EdgeS004G002082F00LogY
  have hBridge8 : (q11EdgeS004G002082F00LogY ^ 2) = N3.frac (656530548252348989041) (4723669313851373596917361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082F00LogH4 = N3.frac (51966271227299380706992340) (467643262071285986094818739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4723669313851373596917361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51960362452365109566090971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (656530548252348989041 : Int) * (1 : Int) * (51960362452365109566090971 : Int) = (656530548252348989041 : Int) * 4723669313851373596917361 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G002082F00LogY ^ 2) * q11EdgeS004G002082F00LogH5) = N3.frac (656530548252348989041) (51960362452365109566090971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51960362452365109566090971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (467643262071285986094818739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51960362452365109566090971 + (656530548252348989041 : Int) * 9) * (467643262071285986094818739 : Int) = (51966271227299380706992340 : Int) * 9 * 51960362452365109566090971 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G002082F00LogY ^ 2) * q11EdgeS004G002082F00LogH5)) = N3.frac (51966271227299380706992340) (467643262071285986094818739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (467643262071285986094818739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (467643262071285986094818739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51966271227299380706992340 : Int) * 467643262071285986094818739 = (51966271227299380706992340 : Int) * 467643262071285986094818739 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G002082F00LogY ^ 2) * q11EdgeS004G002082F00LogH5)) = q11EdgeS004G002082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082F00LogY ^ 2) 4 1 q11EdgeS004G002082F00LogH5 q11EdgeS004G002082F00LogH4 q11EdgeS004G002082F00LogH5_exact hBridge32
theorem q11EdgeS004G002082F00LogH3_exact : hsum (q11EdgeS004G002082F00LogY ^ 2) 3 3 = q11EdgeS004G002082F00LogH3 := by
  have hBridge1 : q11EdgeS004G002082F00LogY = N3.frac (-25622852071) (2173400403481) := rfl
  have hInt2 : (2173400403481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2173400403481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4723669313851373596917361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25622852071 : Int) * (-25622852071 : Int) * (4723669313851373596917361 : Int) = (656530548252348989041 : Int) * 2173400403481 * 2173400403481 := rfl
  have hBridge6 : (q11EdgeS004G002082F00LogY * q11EdgeS004G002082F00LogY) = N3.frac (656530548252348989041) (4723669313851373596917361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F00LogY ^ 2) = (q11EdgeS004G002082F00LogY * q11EdgeS004G002082F00LogY) := pow_two q11EdgeS004G002082F00LogY
  have hBridge8 : (q11EdgeS004G002082F00LogY ^ 2) = N3.frac (656530548252348989041) (4723669313851373596917361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082F00LogH3 = N3.frac (2209230948987265980983727266568763517798415573849359) (15462944888128426899467871842022095820963811200594453) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082F00LogH4 = N3.frac (51966271227299380706992340) (467643262071285986094818739) := rfl
  have hInt19 : (4723669313851373596917361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (467643262071285986094818739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2208992126875489557066838834574585117280544457227779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (656530548252348989041 : Int) * (51966271227299380706992340 : Int) * (2208992126875489557066838834574585117280544457227779 : Int) = (34117444539489130984061713454057216838730945940 : Int) * 4723669313851373596917361 * 467643262071285986094818739 := rfl
  have hBridge23 : ((q11EdgeS004G002082F00LogY ^ 2) * q11EdgeS004G002082F00LogH4) = N3.frac (34117444539489130984061713454057216838730945940) (2208992126875489557066838834574585117280544457227779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2208992126875489557066838834574585117280544457227779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15462944888128426899467871842022095820963811200594453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2208992126875489557066838834574585117280544457227779 + (34117444539489130984061713454057216838730945940 : Int) * 7) * (15462944888128426899467871842022095820963811200594453 : Int) = (2209230948987265980983727266568763517798415573849359 : Int) * 7 * 2208992126875489557066838834574585117280544457227779 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G002082F00LogY ^ 2) * q11EdgeS004G002082F00LogH4)) = N3.frac (2209230948987265980983727266568763517798415573849359) (15462944888128426899467871842022095820963811200594453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15462944888128426899467871842022095820963811200594453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15462944888128426899467871842022095820963811200594453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2209230948987265980983727266568763517798415573849359 : Int) * 15462944888128426899467871842022095820963811200594453 = (2209230948987265980983727266568763517798415573849359 : Int) * 15462944888128426899467871842022095820963811200594453 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G002082F00LogY ^ 2) * q11EdgeS004G002082F00LogH4)) = q11EdgeS004G002082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082F00LogY ^ 2) 3 2 q11EdgeS004G002082F00LogH4 q11EdgeS004G002082F00LogH3 q11EdgeS004G002082F00LogH4_exact hBridge32
theorem q11EdgeS004G002082F00LogH2_exact : hsum (q11EdgeS004G002082F00LogY ^ 2) 2 4 = q11EdgeS004G002082F00LogH2 := by
  have hBridge1 : q11EdgeS004G002082F00LogY = N3.frac (-25622852071) (2173400403481) := rfl
  have hInt2 : (2173400403481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2173400403481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4723669313851373596917361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25622852071 : Int) * (-25622852071 : Int) * (4723669313851373596917361 : Int) = (656530548252348989041 : Int) * 2173400403481 * 2173400403481 := rfl
  have hBridge6 : (q11EdgeS004G002082F00LogY * q11EdgeS004G002082F00LogY) = N3.frac (656530548252348989041) (4723669313851373596917361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F00LogY ^ 2) = (q11EdgeS004G002082F00LogY * q11EdgeS004G002082F00LogY) := pow_two q11EdgeS004G002082F00LogY
  have hBridge8 : (q11EdgeS004G002082F00LogY ^ 2) = N3.frac (656530548252348989041) (4723669313851373596917361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082F00LogH2 = N3.frac (73049090407857984491201201502590465998456605539797753401820204633153895372128) (365209191349136055781604706771590161314822695315967344831255742975257579992665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082F00LogH3 = N3.frac (2209230948987265980983727266568763517798415573849359) (15462944888128426899467871842022095820963811200594453) := rfl
  have hInt19 : (4723669313851373596917361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15462944888128426899467871842022095820963811200594453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (73041838269827211156320941354318032262964539063193468966251148595051515998533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (656530548252348989041 : Int) * (2209230948987265980983727266568763517798415573849359 : Int) * (73041838269827211156320941354318032262964539063193468966251148595051515998533 : Int) = (1450427606154666976052029654486747098413295320856887113811207620475874719 : Int) * 4723669313851373596917361 * 15462944888128426899467871842022095820963811200594453 := rfl
  have hBridge23 : ((q11EdgeS004G002082F00LogY ^ 2) * q11EdgeS004G002082F00LogH3) = N3.frac (1450427606154666976052029654486747098413295320856887113811207620475874719) (73041838269827211156320941354318032262964539063193468966251148595051515998533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (73041838269827211156320941354318032262964539063193468966251148595051515998533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (365209191349136055781604706771590161314822695315967344831255742975257579992665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 73041838269827211156320941354318032262964539063193468966251148595051515998533 + (1450427606154666976052029654486747098413295320856887113811207620475874719 : Int) * 5) * (365209191349136055781604706771590161314822695315967344831255742975257579992665 : Int) = (73049090407857984491201201502590465998456605539797753401820204633153895372128 : Int) * 5 * 73041838269827211156320941354318032262964539063193468966251148595051515998533 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G002082F00LogY ^ 2) * q11EdgeS004G002082F00LogH3)) = N3.frac (73049090407857984491201201502590465998456605539797753401820204633153895372128) (365209191349136055781604706771590161314822695315967344831255742975257579992665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (365209191349136055781604706771590161314822695315967344831255742975257579992665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (365209191349136055781604706771590161314822695315967344831255742975257579992665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73049090407857984491201201502590465998456605539797753401820204633153895372128 : Int) * 365209191349136055781604706771590161314822695315967344831255742975257579992665 = (73049090407857984491201201502590465998456605539797753401820204633153895372128 : Int) * 365209191349136055781604706771590161314822695315967344831255742975257579992665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G002082F00LogY ^ 2) * q11EdgeS004G002082F00LogH3)) = q11EdgeS004G002082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082F00LogY ^ 2) 2 3 q11EdgeS004G002082F00LogH3 q11EdgeS004G002082F00LogH2 q11EdgeS004G002082F00LogH3_exact hBridge32
theorem q11EdgeS004G002082F00LogH1_exact : hsum (q11EdgeS004G002082F00LogY ^ 2) 1 5 = q11EdgeS004G002082F00LogH1 := by
  have hBridge1 : q11EdgeS004G002082F00LogY = N3.frac (-25622852071) (2173400403481) := rfl
  have hInt2 : (2173400403481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2173400403481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4723669313851373596917361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25622852071 : Int) * (-25622852071 : Int) * (4723669313851373596917361 : Int) = (656530548252348989041 : Int) * 2173400403481 * 2173400403481 := rfl
  have hBridge6 : (q11EdgeS004G002082F00LogY * q11EdgeS004G002082F00LogY) = N3.frac (656530548252348989041) (4723669313851373596917361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F00LogY ^ 2) = (q11EdgeS004G002082F00LogY * q11EdgeS004G002082F00LogY) := pow_two q11EdgeS004G002082F00LogY
  have hBridge8 : (q11EdgeS004G002082F00LogY ^ 2) = N3.frac (656530548252348989041) (4723669313851373596917361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082F00LogH1 = N3.frac (575090442396837645951384673919616054068043991845125683489586493543824123478597692031295712760285901603) (1725127450312388518623617107562599936338070639585497193876986453532548883396236810125283123512991157065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082F00LogH2 = N3.frac (73049090407857984491201201502590465998456605539797753401820204633153895372128) (365209191349136055781604706771590161314822695315967344831255742975257579992665) := rfl
  have hInt19 : (4723669313851373596917361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (365209191349136055781604706771590161314822695315967344831255742975257579992665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1725127450312388518623617107562599936338070639585497193876986453532548883396236810125283123512991157065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (656530548252348989041 : Int) * (73049090407857984491201201502590465998456605539797753401820204633153895372128 : Int) * (1725127450312388518623617107562599936338070639585497193876986453532548883396236810125283123512991157065 : Int) = (47958959374806410178971398749408622020445316626618863924342366307829013185421989534671589288849248 : Int) * 4723669313851373596917361 * 365209191349136055781604706771590161314822695315967344831255742975257579992665 := rfl
  have hBridge23 : ((q11EdgeS004G002082F00LogY ^ 2) * q11EdgeS004G002082F00LogH2) = N3.frac (47958959374806410178971398749408622020445316626618863924342366307829013185421989534671589288849248) (1725127450312388518623617107562599936338070639585497193876986453532548883396236810125283123512991157065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1725127450312388518623617107562599936338070639585497193876986453532548883396236810125283123512991157065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1725127450312388518623617107562599936338070639585497193876986453532548883396236810125283123512991157065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1725127450312388518623617107562599936338070639585497193876986453532548883396236810125283123512991157065 + (47958959374806410178971398749408622020445316626618863924342366307829013185421989534671589288849248 : Int) * 3) * (1725127450312388518623617107562599936338070639585497193876986453532548883396236810125283123512991157065 : Int) = (575090442396837645951384673919616054068043991845125683489586493543824123478597692031295712760285901603 : Int) * 3 * 1725127450312388518623617107562599936338070639585497193876986453532548883396236810125283123512991157065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G002082F00LogY ^ 2) * q11EdgeS004G002082F00LogH2)) = N3.frac (575090442396837645951384673919616054068043991845125683489586493543824123478597692031295712760285901603) (1725127450312388518623617107562599936338070639585497193876986453532548883396236810125283123512991157065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1725127450312388518623617107562599936338070639585497193876986453532548883396236810125283123512991157065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1725127450312388518623617107562599936338070639585497193876986453532548883396236810125283123512991157065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (575090442396837645951384673919616054068043991845125683489586493543824123478597692031295712760285901603 : Int) * 1725127450312388518623617107562599936338070639585497193876986453532548883396236810125283123512991157065 = (575090442396837645951384673919616054068043991845125683489586493543824123478597692031295712760285901603 : Int) * 1725127450312388518623617107562599936338070639585497193876986453532548883396236810125283123512991157065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G002082F00LogY ^ 2) * q11EdgeS004G002082F00LogH2)) = q11EdgeS004G002082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082F00LogY ^ 2) 1 4 q11EdgeS004G002082F00LogH2 q11EdgeS004G002082F00LogH1 q11EdgeS004G002082F00LogH2_exact hBridge32
theorem q11EdgeS004G002082F00LogH0_exact : hsum (q11EdgeS004G002082F00LogY ^ 2) 0 6 = q11EdgeS004G002082F00LogH0 := by
  have hBridge1 : q11EdgeS004G002082F00LogY = N3.frac (-25622852071) (2173400403481) := rfl
  have hInt2 : (2173400403481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2173400403481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4723669313851373596917361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25622852071 : Int) * (-25622852071 : Int) * (4723669313851373596917361 : Int) = (656530548252348989041 : Int) * 2173400403481 * 2173400403481 := rfl
  have hBridge6 : (q11EdgeS004G002082F00LogY * q11EdgeS004G002082F00LogY) = N3.frac (656530548252348989041) (4723669313851373596917361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F00LogY ^ 2) = (q11EdgeS004G002082F00LogY * q11EdgeS004G002082F00LogY) := pow_two q11EdgeS004G002082F00LogY
  have hBridge8 : (q11EdgeS004G002082F00LogY ^ 2) = N3.frac (656530548252348989041) (4723669313851373596917361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082F00LogH0 = N3.frac (8149309163966731353414152783437216946046691997257941779282162647155523943641198191071728751987524799655475399259918578827638188) (8148931599523289871669243307450998457001667390156544646889285922868152037030698255571718978100291785225010931920630936576305465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082F00LogH1 = N3.frac (575090442396837645951384673919616054068043991845125683489586493543824123478597692031295712760285901603) (1725127450312388518623617107562599936338070639585497193876986453532548883396236810125283123512991157065) := rfl
  have hInt19 : (4723669313851373596917361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1725127450312388518623617107562599936338070639585497193876986453532548883396236810125283123512991157065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8148931599523289871669243307450998457001667390156544646889285922868152037030698255571718978100291785225010931920630936576305465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (656530548252348989041 : Int) * (575090442396837645951384673919616054068043991845125683489586493543824123478597692031295712760285901603 : Int) * (8148931599523289871669243307450998457001667390156544646889285922868152037030698255571718978100291785225010931920630936576305465 : Int) = (377564443441481744909475986218489045024607101397132392876724287371906610499935500009773887233014430464467339287642251332723 : Int) * 4723669313851373596917361 * 1725127450312388518623617107562599936338070639585497193876986453532548883396236810125283123512991157065 := rfl
  have hBridge23 : ((q11EdgeS004G002082F00LogY ^ 2) * q11EdgeS004G002082F00LogH1) = N3.frac (377564443441481744909475986218489045024607101397132392876724287371906610499935500009773887233014430464467339287642251332723) (8148931599523289871669243307450998457001667390156544646889285922868152037030698255571718978100291785225010931920630936576305465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8148931599523289871669243307450998457001667390156544646889285922868152037030698255571718978100291785225010931920630936576305465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8148931599523289871669243307450998457001667390156544646889285922868152037030698255571718978100291785225010931920630936576305465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8148931599523289871669243307450998457001667390156544646889285922868152037030698255571718978100291785225010931920630936576305465 + (377564443441481744909475986218489045024607101397132392876724287371906610499935500009773887233014430464467339287642251332723 : Int) * 1) * (8148931599523289871669243307450998457001667390156544646889285922868152037030698255571718978100291785225010931920630936576305465 : Int) = (8149309163966731353414152783437216946046691997257941779282162647155523943641198191071728751987524799655475399259918578827638188 : Int) * 1 * 8148931599523289871669243307450998457001667390156544646889285922868152037030698255571718978100291785225010931920630936576305465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G002082F00LogY ^ 2) * q11EdgeS004G002082F00LogH1)) = N3.frac (8149309163966731353414152783437216946046691997257941779282162647155523943641198191071728751987524799655475399259918578827638188) (8148931599523289871669243307450998457001667390156544646889285922868152037030698255571718978100291785225010931920630936576305465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8148931599523289871669243307450998457001667390156544646889285922868152037030698255571718978100291785225010931920630936576305465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8148931599523289871669243307450998457001667390156544646889285922868152037030698255571718978100291785225010931920630936576305465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8149309163966731353414152783437216946046691997257941779282162647155523943641198191071728751987524799655475399259918578827638188 : Int) * 8148931599523289871669243307450998457001667390156544646889285922868152037030698255571718978100291785225010931920630936576305465 = (8149309163966731353414152783437216946046691997257941779282162647155523943641198191071728751987524799655475399259918578827638188 : Int) * 8148931599523289871669243307450998457001667390156544646889285922868152037030698255571718978100291785225010931920630936576305465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G002082F00LogY ^ 2) * q11EdgeS004G002082F00LogH1)) = q11EdgeS004G002082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082F00LogY ^ 2) 0 5 q11EdgeS004G002082F00LogH1 q11EdgeS004G002082F00LogH0 q11EdgeS004G002082F00LogH1_exact hBridge32
theorem q11EdgeS004G002082F00LogP0_exact : (q11EdgeS004G002082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G002082F00LogP0 := by
  have hBridge1 : q11EdgeS004G002082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G002082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G002082F00LogP1_exact : (q11EdgeS004G002082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G002082F00LogP1 := by
  have hBridge1 : q11EdgeS004G002082F00LogP1 = N3.frac (656530548252348989041) (4723669313851373596917361) := rfl
  have hBridge2 : q11EdgeS004G002082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G002082F00LogY = N3.frac (-25622852071) (2173400403481) := rfl
  have hInt4 : (2173400403481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2173400403481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4723669313851373596917361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25622852071 : Int) * (-25622852071 : Int) * (4723669313851373596917361 : Int) = (656530548252348989041 : Int) * 2173400403481 * 2173400403481 := rfl
  have hBridge8 : (q11EdgeS004G002082F00LogY * q11EdgeS004G002082F00LogY) = N3.frac (656530548252348989041) (4723669313851373596917361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F00LogY ^ 2) = (q11EdgeS004G002082F00LogY * q11EdgeS004G002082F00LogY) := pow_two q11EdgeS004G002082F00LogY
  have hBridge10 : (q11EdgeS004G002082F00LogY ^ 2) = N3.frac (656530548252348989041) (4723669313851373596917361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4723669313851373596917361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4723669313851373596917361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (656530548252348989041 : Int) * (4723669313851373596917361 : Int) = (656530548252348989041 : Int) * 1 * 4723669313851373596917361 := rfl
  have hBridge15 : (q11EdgeS004G002082F00LogP0 * (q11EdgeS004G002082F00LogY ^ 2)) = N3.frac (656530548252348989041) (4723669313851373596917361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4723669313851373596917361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4723669313851373596917361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (656530548252348989041 : Int) * 4723669313851373596917361 = (656530548252348989041 : Int) * 4723669313851373596917361 := rfl
  have hBridge19 : (q11EdgeS004G002082F00LogP0 * (q11EdgeS004G002082F00LogY ^ 2)) = q11EdgeS004G002082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F00LogY ^ 2) 0 q11EdgeS004G002082F00LogP0 q11EdgeS004G002082F00LogP1 q11EdgeS004G002082F00LogP0_exact hBridge19
theorem q11EdgeS004G002082F00LogP2_exact : (q11EdgeS004G002082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G002082F00LogP2 := by
  have hBridge1 : q11EdgeS004G002082F00LogP2 = N3.frac (431032360788529944188347461206014738099681) (22313051786621106637038776106813991083641863204321) := rfl
  have hBridge2 : q11EdgeS004G002082F00LogP1 = N3.frac (656530548252348989041) (4723669313851373596917361) := rfl
  have hBridge3 : q11EdgeS004G002082F00LogY = N3.frac (-25622852071) (2173400403481) := rfl
  have hInt4 : (2173400403481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2173400403481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4723669313851373596917361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25622852071 : Int) * (-25622852071 : Int) * (4723669313851373596917361 : Int) = (656530548252348989041 : Int) * 2173400403481 * 2173400403481 := rfl
  have hBridge8 : (q11EdgeS004G002082F00LogY * q11EdgeS004G002082F00LogY) = N3.frac (656530548252348989041) (4723669313851373596917361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F00LogY ^ 2) = (q11EdgeS004G002082F00LogY * q11EdgeS004G002082F00LogY) := pow_two q11EdgeS004G002082F00LogY
  have hBridge10 : (q11EdgeS004G002082F00LogY ^ 2) = N3.frac (656530548252348989041) (4723669313851373596917361) := hBridge9.trans hBridge8
  have hInt11 : (4723669313851373596917361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4723669313851373596917361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22313051786621106637038776106813991083641863204321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (656530548252348989041 : Int) * (656530548252348989041 : Int) * (22313051786621106637038776106813991083641863204321 : Int) = (431032360788529944188347461206014738099681 : Int) * 4723669313851373596917361 * 4723669313851373596917361 := rfl
  have hBridge15 : (q11EdgeS004G002082F00LogP1 * (q11EdgeS004G002082F00LogY ^ 2)) = N3.frac (431032360788529944188347461206014738099681) (22313051786621106637038776106813991083641863204321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22313051786621106637038776106813991083641863204321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22313051786621106637038776106813991083641863204321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (431032360788529944188347461206014738099681 : Int) * 22313051786621106637038776106813991083641863204321 = (431032360788529944188347461206014738099681 : Int) * 22313051786621106637038776106813991083641863204321 := rfl
  have hBridge19 : (q11EdgeS004G002082F00LogP1 * (q11EdgeS004G002082F00LogY ^ 2)) = q11EdgeS004G002082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F00LogY ^ 2) 1 q11EdgeS004G002082F00LogP1 q11EdgeS004G002082F00LogP2 q11EdgeS004G002082F00LogP1_exact hBridge19
theorem q11EdgeS004G002082F00LogP3_exact : (q11EdgeS004G002082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G002082F00LogP3 := by
  have hBridge1 : q11EdgeS004G002082F00LogP3 = N3.frac (282985912142997856861326274924479232028436831343188885834595921) (105399478022838688537259655633936554492012321880510056228356635779295116881) := rfl
  have hBridge2 : q11EdgeS004G002082F00LogP2 = N3.frac (431032360788529944188347461206014738099681) (22313051786621106637038776106813991083641863204321) := rfl
  have hBridge3 : q11EdgeS004G002082F00LogY = N3.frac (-25622852071) (2173400403481) := rfl
  have hInt4 : (2173400403481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2173400403481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4723669313851373596917361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25622852071 : Int) * (-25622852071 : Int) * (4723669313851373596917361 : Int) = (656530548252348989041 : Int) * 2173400403481 * 2173400403481 := rfl
  have hBridge8 : (q11EdgeS004G002082F00LogY * q11EdgeS004G002082F00LogY) = N3.frac (656530548252348989041) (4723669313851373596917361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F00LogY ^ 2) = (q11EdgeS004G002082F00LogY * q11EdgeS004G002082F00LogY) := pow_two q11EdgeS004G002082F00LogY
  have hBridge10 : (q11EdgeS004G002082F00LogY ^ 2) = N3.frac (656530548252348989041) (4723669313851373596917361) := hBridge9.trans hBridge8
  have hInt11 : (22313051786621106637038776106813991083641863204321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4723669313851373596917361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (105399478022838688537259655633936554492012321880510056228356635779295116881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (431032360788529944188347461206014738099681 : Int) * (656530548252348989041 : Int) * (105399478022838688537259655633936554492012321880510056228356635779295116881 : Int) = (282985912142997856861326274924479232028436831343188885834595921 : Int) * 22313051786621106637038776106813991083641863204321 * 4723669313851373596917361 := rfl
  have hBridge15 : (q11EdgeS004G002082F00LogP2 * (q11EdgeS004G002082F00LogY ^ 2)) = N3.frac (282985912142997856861326274924479232028436831343188885834595921) (105399478022838688537259655633936554492012321880510056228356635779295116881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (105399478022838688537259655633936554492012321880510056228356635779295116881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (105399478022838688537259655633936554492012321880510056228356635779295116881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (282985912142997856861326274924479232028436831343188885834595921 : Int) * 105399478022838688537259655633936554492012321880510056228356635779295116881 = (282985912142997856861326274924479232028436831343188885834595921 : Int) * 105399478022838688537259655633936554492012321880510056228356635779295116881 := rfl
  have hBridge19 : (q11EdgeS004G002082F00LogP2 * (q11EdgeS004G002082F00LogY ^ 2)) = q11EdgeS004G002082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F00LogY ^ 2) 2 q11EdgeS004G002082F00LogP2 q11EdgeS004G002082F00LogP3 q11EdgeS004G002082F00LogP2_exact hBridge19
theorem q11EdgeS004G002082F00LogP4_exact : (q11EdgeS004G002082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G002082F00LogP4 := by
  have hBridge1 : q11EdgeS004G002082F00LogP4 = N3.frac (185788896046933446170122854288952319625891547290903477437479834834162154207092301761) (497872280032435358910134807377373719000886187470561960714859005348498956247110190512347221793071041) := rfl
  have hBridge2 : q11EdgeS004G002082F00LogP3 = N3.frac (282985912142997856861326274924479232028436831343188885834595921) (105399478022838688537259655633936554492012321880510056228356635779295116881) := rfl
  have hBridge3 : q11EdgeS004G002082F00LogY = N3.frac (-25622852071) (2173400403481) := rfl
  have hInt4 : (2173400403481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2173400403481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4723669313851373596917361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25622852071 : Int) * (-25622852071 : Int) * (4723669313851373596917361 : Int) = (656530548252348989041 : Int) * 2173400403481 * 2173400403481 := rfl
  have hBridge8 : (q11EdgeS004G002082F00LogY * q11EdgeS004G002082F00LogY) = N3.frac (656530548252348989041) (4723669313851373596917361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F00LogY ^ 2) = (q11EdgeS004G002082F00LogY * q11EdgeS004G002082F00LogY) := pow_two q11EdgeS004G002082F00LogY
  have hBridge10 : (q11EdgeS004G002082F00LogY ^ 2) = N3.frac (656530548252348989041) (4723669313851373596917361) := hBridge9.trans hBridge8
  have hInt11 : (105399478022838688537259655633936554492012321880510056228356635779295116881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4723669313851373596917361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (497872280032435358910134807377373719000886187470561960714859005348498956247110190512347221793071041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (282985912142997856861326274924479232028436831343188885834595921 : Int) * (656530548252348989041 : Int) * (497872280032435358910134807377373719000886187470561960714859005348498956247110190512347221793071041 : Int) = (185788896046933446170122854288952319625891547290903477437479834834162154207092301761 : Int) * 105399478022838688537259655633936554492012321880510056228356635779295116881 * 4723669313851373596917361 := rfl
  have hBridge15 : (q11EdgeS004G002082F00LogP3 * (q11EdgeS004G002082F00LogY ^ 2)) = N3.frac (185788896046933446170122854288952319625891547290903477437479834834162154207092301761) (497872280032435358910134807377373719000886187470561960714859005348498956247110190512347221793071041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (497872280032435358910134807377373719000886187470561960714859005348498956247110190512347221793071041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (497872280032435358910134807377373719000886187470561960714859005348498956247110190512347221793071041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (185788896046933446170122854288952319625891547290903477437479834834162154207092301761 : Int) * 497872280032435358910134807377373719000886187470561960714859005348498956247110190512347221793071041 = (185788896046933446170122854288952319625891547290903477437479834834162154207092301761 : Int) * 497872280032435358910134807377373719000886187470561960714859005348498956247110190512347221793071041 := rfl
  have hBridge19 : (q11EdgeS004G002082F00LogP3 * (q11EdgeS004G002082F00LogY ^ 2)) = q11EdgeS004G002082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F00LogY ^ 2) 3 q11EdgeS004G002082F00LogP3 q11EdgeS004G002082F00LogP4 q11EdgeS004G002082F00LogP3_exact hBridge19
theorem q11EdgeS004G002082F00LogP5_exact : (q11EdgeS004G002082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G002082F00LogP5 := by
  have hBridge1 : q11EdgeS004G002082F00LogP5 = N3.frac (121976085780891889226086355182890712328444201284110410744301006569481357825667289866153182329562054001201) (2351784011406432863396607015137373292063973272772451557543805461145209823096882613440611537691281900497838652790946879242801) := rfl
  have hBridge2 : q11EdgeS004G002082F00LogP4 = N3.frac (185788896046933446170122854288952319625891547290903477437479834834162154207092301761) (497872280032435358910134807377373719000886187470561960714859005348498956247110190512347221793071041) := rfl
  have hBridge3 : q11EdgeS004G002082F00LogY = N3.frac (-25622852071) (2173400403481) := rfl
  have hInt4 : (2173400403481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2173400403481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4723669313851373596917361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25622852071 : Int) * (-25622852071 : Int) * (4723669313851373596917361 : Int) = (656530548252348989041 : Int) * 2173400403481 * 2173400403481 := rfl
  have hBridge8 : (q11EdgeS004G002082F00LogY * q11EdgeS004G002082F00LogY) = N3.frac (656530548252348989041) (4723669313851373596917361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F00LogY ^ 2) = (q11EdgeS004G002082F00LogY * q11EdgeS004G002082F00LogY) := pow_two q11EdgeS004G002082F00LogY
  have hBridge10 : (q11EdgeS004G002082F00LogY ^ 2) = N3.frac (656530548252348989041) (4723669313851373596917361) := hBridge9.trans hBridge8
  have hInt11 : (497872280032435358910134807377373719000886187470561960714859005348498956247110190512347221793071041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4723669313851373596917361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2351784011406432863396607015137373292063973272772451557543805461145209823096882613440611537691281900497838652790946879242801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (185788896046933446170122854288952319625891547290903477437479834834162154207092301761 : Int) * (656530548252348989041 : Int) * (2351784011406432863396607015137373292063973272772451557543805461145209823096882613440611537691281900497838652790946879242801 : Int) = (121976085780891889226086355182890712328444201284110410744301006569481357825667289866153182329562054001201 : Int) * 497872280032435358910134807377373719000886187470561960714859005348498956247110190512347221793071041 * 4723669313851373596917361 := rfl
  have hBridge15 : (q11EdgeS004G002082F00LogP4 * (q11EdgeS004G002082F00LogY ^ 2)) = N3.frac (121976085780891889226086355182890712328444201284110410744301006569481357825667289866153182329562054001201) (2351784011406432863396607015137373292063973272772451557543805461145209823096882613440611537691281900497838652790946879242801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2351784011406432863396607015137373292063973272772451557543805461145209823096882613440611537691281900497838652790946879242801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2351784011406432863396607015137373292063973272772451557543805461145209823096882613440611537691281900497838652790946879242801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (121976085780891889226086355182890712328444201284110410744301006569481357825667289866153182329562054001201 : Int) * 2351784011406432863396607015137373292063973272772451557543805461145209823096882613440611537691281900497838652790946879242801 = (121976085780891889226086355182890712328444201284110410744301006569481357825667289866153182329562054001201 : Int) * 2351784011406432863396607015137373292063973272772451557543805461145209823096882613440611537691281900497838652790946879242801 := rfl
  have hBridge19 : (q11EdgeS004G002082F00LogP4 * (q11EdgeS004G002082F00LogY ^ 2)) = q11EdgeS004G002082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F00LogY ^ 2) 4 q11EdgeS004G002082F00LogP4 q11EdgeS004G002082F00LogP5 q11EdgeS004G002082F00LogP4_exact hBridge19
theorem q11EdgeS004G002082F00LogP6_exact : (q11EdgeS004G002082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G002082F00LogP6 := by
  have hBridge1 : q11EdgeS004G002082F00LogP6 = N3.frac (80081026471404501896344133945065331204470749372550561000885003888360819289076754452503509965717351677924014803626521349838241) (11109049967486855700585108202655299445823083723119706942017997067819120994568481513978805704066841889445768917318428717269357405054590064571451168161) := rfl
  have hBridge2 : q11EdgeS004G002082F00LogP5 = N3.frac (121976085780891889226086355182890712328444201284110410744301006569481357825667289866153182329562054001201) (2351784011406432863396607015137373292063973272772451557543805461145209823096882613440611537691281900497838652790946879242801) := rfl
  have hBridge3 : q11EdgeS004G002082F00LogY = N3.frac (-25622852071) (2173400403481) := rfl
  have hInt4 : (2173400403481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2173400403481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4723669313851373596917361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25622852071 : Int) * (-25622852071 : Int) * (4723669313851373596917361 : Int) = (656530548252348989041 : Int) * 2173400403481 * 2173400403481 := rfl
  have hBridge8 : (q11EdgeS004G002082F00LogY * q11EdgeS004G002082F00LogY) = N3.frac (656530548252348989041) (4723669313851373596917361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F00LogY ^ 2) = (q11EdgeS004G002082F00LogY * q11EdgeS004G002082F00LogY) := pow_two q11EdgeS004G002082F00LogY
  have hBridge10 : (q11EdgeS004G002082F00LogY ^ 2) = N3.frac (656530548252348989041) (4723669313851373596917361) := hBridge9.trans hBridge8
  have hInt11 : (2351784011406432863396607015137373292063973272772451557543805461145209823096882613440611537691281900497838652790946879242801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4723669313851373596917361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11109049967486855700585108202655299445823083723119706942017997067819120994568481513978805704066841889445768917318428717269357405054590064571451168161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (121976085780891889226086355182890712328444201284110410744301006569481357825667289866153182329562054001201 : Int) * (656530548252348989041 : Int) * (11109049967486855700585108202655299445823083723119706942017997067819120994568481513978805704066841889445768917318428717269357405054590064571451168161 : Int) = (80081026471404501896344133945065331204470749372550561000885003888360819289076754452503509965717351677924014803626521349838241 : Int) * 2351784011406432863396607015137373292063973272772451557543805461145209823096882613440611537691281900497838652790946879242801 * 4723669313851373596917361 := rfl
  have hBridge15 : (q11EdgeS004G002082F00LogP5 * (q11EdgeS004G002082F00LogY ^ 2)) = N3.frac (80081026471404501896344133945065331204470749372550561000885003888360819289076754452503509965717351677924014803626521349838241) (11109049967486855700585108202655299445823083723119706942017997067819120994568481513978805704066841889445768917318428717269357405054590064571451168161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11109049967486855700585108202655299445823083723119706942017997067819120994568481513978805704066841889445768917318428717269357405054590064571451168161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11109049967486855700585108202655299445823083723119706942017997067819120994568481513978805704066841889445768917318428717269357405054590064571451168161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80081026471404501896344133945065331204470749372550561000885003888360819289076754452503509965717351677924014803626521349838241 : Int) * 11109049967486855700585108202655299445823083723119706942017997067819120994568481513978805704066841889445768917318428717269357405054590064571451168161 = (80081026471404501896344133945065331204470749372550561000885003888360819289076754452503509965717351677924014803626521349838241 : Int) * 11109049967486855700585108202655299445823083723119706942017997067819120994568481513978805704066841889445768917318428717269357405054590064571451168161 := rfl
  have hBridge19 : (q11EdgeS004G002082F00LogP5 * (q11EdgeS004G002082F00LogY ^ 2)) = q11EdgeS004G002082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F00LogY ^ 2) 5 q11EdgeS004G002082F00LogP5 q11EdgeS004G002082F00LogP6 q11EdgeS004G002082F00LogP5_exact hBridge19
def q11EdgeS004G002082F00LogPositive : QI := ⟨((565111006455 : Rat) / 274877906944), ((1130222012911 : Rat) / 549755813888)⟩
theorem q11EdgeS004G002082F00LogPositive_exact : logPos q11EdgeS004G002082F00LogArgument q11EdgeS004G002082F00LogK = q11EdgeS004G002082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G002082F00LogArgument q11EdgeS004G002082F00LogK q11EdgeS004G002082F00LogDown q11EdgeS004G002082F00LogUp q11EdgeS004G002082F00LogY q11EdgeS004G002082F00LogH0 q11EdgeS004G002082F00LogP6 q11EdgeS004G002082F00LogPositive
    q11EdgeS004G002082F00LogDown_exact q11EdgeS004G002082F00LogUp_exact q11EdgeS004G002082F00LogY_exact q11EdgeS004G002082F00LogH0_exact q11EdgeS004G002082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082F00LogDown = N3.frac (1073888775705) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G002082F00LogUp = N3.frac (536944387853) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G002082F00LogY = N3.frac (-25622852071) (2173400403481) := rfl
  have hBridge7 : q11EdgeS004G002082F00LogH0 = N3.frac (8149309163966731353414152783437216946046691997257941779282162647155523943641198191071728751987524799655475399259918578827638188) (8148931599523289871669243307450998457001667390156544646889285922868152037030698255571718978100291785225010931920630936576305465) := rfl
  have hBridge8 : q11EdgeS004G002082F00LogP6 = N3.frac (80081026471404501896344133945065331204470749372550561000885003888360819289076754452503509965717351677924014803626521349838241) (11109049967486855700585108202655299445823083723119706942017997067819120994568481513978805704066841889445768917318428717269357405054590064571451168161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1073888775705 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1073888775704 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G002082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2173400403481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2173400403480 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-25622852071 : Int) * 1 < (0 : Int) * 2173400403481 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25622852070 rfl
  have hBridge16 : q11EdgeS004G002082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G002082F00LogY) = N3.frac (25622852071) (2173400403481) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-25622852071) (2173400403481))
  have hInt18 : (2173400403481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8148931599523289871669243307450998457001667390156544646889285922868152037030698255571718978100291785225010931920630936576305465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17710891226342988914342454115391958980083732335255994383301964696297615082047371641842736883335919168891868553808935099823033218375305323665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-25622852071 : Int) * (8149309163966731353414152783437216946046691997257941779282162647155523943641198191071728751987524799655475399259918578827638188 : Int) * (17710891226342988914342454115391958980083732335255994383301964696297615082047371641842736883335919168891868553808935099823033218375305323665 : Int) = (-208808543189164241033928457567804708724488777304639779840477386077027758938416962351023698762413795179016157920416556624805125897434487348 : Int) * 2173400403481 * 8148931599523289871669243307450998457001667390156544646889285922868152037030698255571718978100291785225010931920630936576305465 := rfl
  have hBridge22 : (q11EdgeS004G002082F00LogY * q11EdgeS004G002082F00LogH0) = N3.frac (-208808543189164241033928457567804708724488777304639779840477386077027758938416962351023698762413795179016157920416556624805125897434487348) (17710891226342988914342454115391958980083732335255994383301964696297615082047371641842736883335919168891868553808935099823033218375305323665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (17710891226342988914342454115391958980083732335255994383301964696297615082047371641842736883335919168891868553808935099823033218375305323665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17710891226342988914342454115391958980083732335255994383301964696297615082047371641842736883335919168891868553808935099823033218375305323665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-208808543189164241033928457567804708724488777304639779840477386077027758938416962351023698762413795179016157920416556624805125897434487348 : Int) * (17710891226342988914342454115391958980083732335255994383301964696297615082047371641842736883335919168891868553808935099823033218375305323665 : Int) = (-417617086378328482067856915135609417448977554609279559680954772154055517876833924702047397524827590358032315840833113249610251794868974696 : Int) * 1 * 17710891226342988914342454115391958980083732335255994383301964696297615082047371641842736883335919168891868553808935099823033218375305323665 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G002082F00LogY * q11EdgeS004G002082F00LogH0)) = N3.frac (-417617086378328482067856915135609417448977554609279559680954772154055517876833924702047397524827590358032315840833113249610251794868974696) (17710891226342988914342454115391958980083732335255994383301964696297615082047371641842736883335919168891868553808935099823033218375305323665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2173400403481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11109049967486855700585108202655299445823083723119706942017997067819120994568481513978805704066841889445768917318428717269357405054590064571451168161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24144413681626522111215699095431070531114765863972014755844391499561552490321895731967026058901378445114866560368161502670158656703241195170645812234806180768441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25622852071 : Int) * (80081026471404501896344133945065331204470749372550561000885003888360819289076754452503509965717351677924014803626521349838241 : Int) * (24144413681626522111215699095431070531114765863972014755844391499561552490321895731967026058901378445114866560368161502670158656703241195170645812234806180768441 : Int) = (2051904294970632663693464719783018621882774265019379092493738154713729071316377065501288031459849983441330667691736470879228488921847111 : Int) * 2173400403481 * 11109049967486855700585108202655299445823083723119706942017997067819120994568481513978805704066841889445768917318428717269357405054590064571451168161 := rfl
  have hBridge32 : ((-q11EdgeS004G002082F00LogY) * q11EdgeS004G002082F00LogP6) = N3.frac (2051904294970632663693464719783018621882774265019379092493738154713729071316377065501288031459849983441330667691736470879228488921847111) (24144413681626522111215699095431070531114765863972014755844391499561552490321895731967026058901378445114866560368161502670158656703241195170645812234806180768441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2173400403481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2173400403481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4723669313851373596917361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-25622852071 : Int) * (-25622852071 : Int) * (4723669313851373596917361 : Int) = (656530548252348989041 : Int) * 2173400403481 * 2173400403481 := rfl
  have hBridge37 : (q11EdgeS004G002082F00LogY * q11EdgeS004G002082F00LogY) = N3.frac (656530548252348989041) (4723669313851373596917361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G002082F00LogY ^ 2) = (q11EdgeS004G002082F00LogY * q11EdgeS004G002082F00LogY) := pow_two q11EdgeS004G002082F00LogY
  have hBridge39 : (q11EdgeS004G002082F00LogY ^ 2) = N3.frac (656530548252348989041) (4723669313851373596917361) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4723669313851373596917361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4723669313851373596917361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4723669313851373596917361 - (656530548252348989041 : Int) * 1) * (4723669313851373596917361 : Int) = (4723012783303121247928320 : Int) * 1 * 4723669313851373596917361 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G002082F00LogY ^ 2)) = N3.frac (4723012783303121247928320) (4723669313851373596917361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (24144413681626522111215699095431070531114765863972014755844391499561552490321895731967026058901378445114866560368161502670158656703241195170645812234806180768441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4723669313851373596917361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (24141057912181538365171291030086165559540372217599132906199056419274078218505604418365989210336262551877679066753082569448172395755421493662860453302232856657920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4723012783303121247928320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2051904294970632663693464719783018621882774265019379092493738154713729071316377065501288031459849983441330667691736470879228488921847111 : Int) * 4723669313851373596917361 * (24141057912181538365171291030086165559540372217599132906199056419274078218505604418365989210336262551877679066753082569448172395755421493662860453302232856657920 : Int) = (2051904294970632663693464719783018621882774265019379092493738154713729071316377065501288031459849983441330667691736470879228488921847111 : Int) * 24144413681626522111215699095431070531114765863972014755844391499561552490321895731967026058901378445114866560368161502670158656703241195170645812234806180768441 * (4723012783303121247928320 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G002082F00LogY) * q11EdgeS004G002082F00LogP6) / ((1 : Rat) - (q11EdgeS004G002082F00LogY ^ 2))) = N3.frac (2051904294970632663693464719783018621882774265019379092493738154713729071316377065501288031459849983441330667691736470879228488921847111) (24141057912181538365171291030086165559540372217599132906199056419274078218505604418365989210336262551877679066753082569448172395755421493662860453302232856657920) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24141057912181538365171291030086165559540372217599132906199056419274078218505604418365989210336262551877679066753082569448172395755421493662860453302232856657920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12070528956090769182585645515043082779770186108799566453099528209637039109252802209182994605168131275938839533376541284724086197877710746831430226651116428328960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2051904294970632663693464719783018621882774265019379092493738154713729071316377065501288031459849983441330667691736470879228488921847111 : Int) * (12070528956090769182585645515043082779770186108799566453099528209637039109252802209182994605168131275938839533376541284724086197877710746831430226651116428328960 : Int) = (2051904294970632663693464719783018621882774265019379092493738154713729071316377065501288031459849983441330667691736470879228488921847111 : Int) * 1 * 24141057912181538365171291030086165559540372217599132906199056419274078218505604418365989210336262551877679066753082569448172395755421493662860453302232856657920 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G002082F00LogY) * q11EdgeS004G002082F00LogP6) / ((1 : Rat) - (q11EdgeS004G002082F00LogY ^ 2)))) = N3.frac (2051904294970632663693464719783018621882774265019379092493738154713729071316377065501288031459849983441330667691736470879228488921847111) (12070528956090769182585645515043082779770186108799566453099528209637039109252802209182994605168131275938839533376541284724086197877710746831430226651116428328960) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS004G002082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS004G002082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G002082F00LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G002082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((536944387853 : Int) * 1099511627776 - (1073888775705 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G002082F00LogUp - q11EdgeS004G002082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1073888775705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1073888775705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1073888775705 : Int) = (1 : Int) * 1099511627776 * (1073888775705 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G002082F00LogUp - q11EdgeS004G002082F00LogDown) / q11EdgeS004G002082F00LogDown) = N3.frac (1) (1073888775705) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (17710891226342988914342454115391958980083732335255994383301964696297615082047371641842736883335919168891868553808935099823033218375305323665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12070528956090769182585645515043082779770186108799566453099528209637039109252802209182994605168131275938839533376541284724086197877710746831430226651116428328960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (557658437771393536235456822794990424425382598226539970133198203285231206847479462064254350758767664948374386441996207354252782341950236503612076471281578988797952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-417617086378328482067856915135609417448977554609279559680954772154055517876833924702047397524827590358032315840833113249610251794868974696 : Int) * 12070528956090769182585645515043082779770186108799566453099528209637039109252802209182994605168131275938839533376541284724086197877710746831430226651116428328960 - (2051904294970632663693464719783018621882774265019379092493738154713729071316377065501288031459849983441330667691736470879228488921847111 : Int) * 17710891226342988914342454115391958980083732335255994383301964696297615082047371641842736883335919168891868553808935099823033218375305323665) * (557658437771393536235456822794990424425382598226539970133198203285231206847479462064254350758767664948374386441996207354252782341950236503612076471281578988797952 : Int) = (-13149405583270994715724510934559662845318504457273217311648137997007343827000298308755673339647457807969154607259907231554139224433454950086517285194026406015133 : Int) * 17710891226342988914342454115391958980083732335255994383301964696297615082047371641842736883335919168891868553808935099823033218375305323665 * 12070528956090769182585645515043082779770186108799566453099528209637039109252802209182994605168131275938839533376541284724086197877710746831430226651116428328960 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G002082F00LogY * q11EdgeS004G002082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G002082F00LogY) * q11EdgeS004G002082F00LogP6) / ((1 : Rat) - (q11EdgeS004G002082F00LogY ^ 2))))) = N3.frac (-13149405583270994715724510934559662845318504457273217311648137997007343827000298308755673339647457807969154607259907231554139224433454950086517285194026406015133) (557658437771393536235456822794990424425382598226539970133198203285231206847479462064254350758767664948374386441996207354252782341950236503612076471281578988797952) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G002082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (557658437771393536235456822794990424425382598226539970133198203285231206847479462064254350758767664948374386441996207354252782341950236503612076471281578988797952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (265912264714905517690399562261100017750445651162404999796485044138541797088374835044982123736747581934153741093633750607611075564360731365018881068840779776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-13149405583270994715724510934559662845318504457273217311648137997007343827000298308755673339647457807969154607259907231554139224433454950086517285194026406015133 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 557658437771393536235456822794990424425382598226539970133198203285231206847479462064254350758767664948374386441996207354252782341950236503612076471281578988797952) * (265912264714905517690399562261100017750445651162404999796485044138541797088374835044982123736747581934153741093633750607611075564360731365018881068840779776000000000000000000000 : Int) = (546678884499952520218129638642154858410790756499954875579540966072235925733085966815136729378809638885260737732713723328397693723845027382964244751710740649047570629105789961151 : Int) * 557658437771393536235456822794990424425382598226539970133198203285231206847479462064254350758767664948374386441996207354252782341950236503612076471281578988797952 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G002082F00LogY * q11EdgeS004G002082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G002082F00LogY) * q11EdgeS004G002082F00LogP6) / ((1 : Rat) - (q11EdgeS004G002082F00LogY ^ 2))))) + ((q11EdgeS004G002082F00LogK : Rat) * L2.lo)) = N3.frac (546678884499952520218129638642154858410790756499954875579540966072235925733085966815136729378809638885260737732713723328397693723845027382964244751710740649047570629105789961151) (265912264714905517690399562261100017750445651162404999796485044138541797088374835044982123736747581934153741093633750607611075564360731365018881068840779776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (17710891226342988914342454115391958980083732335255994383301964696297615082047371641842736883335919168891868553808935099823033218375305323665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12070528956090769182585645515043082779770186108799566453099528209637039109252802209182994605168131275938839533376541284724086197877710746831430226651116428328960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2788292188856967681177284113974952122126912991132699850665991016426156034237397310321271753793838324741871932209981036771263911709751182518060382356407894943989760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-417617086378328482067856915135609417448977554609279559680954772154055517876833924702047397524827590358032315840833113249610251794868974696 : Int) * 12070528956090769182585645515043082779770186108799566453099528209637039109252802209182994605168131275938839533376541284724086197877710746831430226651116428328960 + (2051904294970632663693464719783018621882774265019379092493738154713729071316377065501288031459849983441330667691736470879228488921847111 : Int) * 17710891226342988914342454115391958980083732335255994383301964696297615082047371641842736883335919168891868553808935099823033218375305323665) * (2788292188856967681177284113974952122126912991132699850665991016426156034237397310321271753793838324741871932209981036771263911709751182518060382356407894943989760 : Int) = (-65747027916354973578621606693014037794301895905665546803637380143326280181860759436750888955406340873641511441229001707078346227398801168183040222408250136710383 : Int) * 17710891226342988914342454115391958980083732335255994383301964696297615082047371641842736883335919168891868553808935099823033218375305323665 * 12070528956090769182585645515043082779770186108799566453099528209637039109252802209182994605168131275938839533376541284724086197877710746831430226651116428328960 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G002082F00LogY * q11EdgeS004G002082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082F00LogY) * q11EdgeS004G002082F00LogP6) / ((1 : Rat) - (q11EdgeS004G002082F00LogY ^ 2))))) = N3.frac (-65747027916354973578621606693014037794301895905665546803637380143326280181860759436750888955406340873641511441229001707078346227398801168183040222408250136710383) (2788292188856967681177284113974952122126912991132699850665991016426156034237397310321271753793838324741871932209981036771263911709751182518060382356407894943989760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2788292188856967681177284113974952122126912991132699850665991016426156034237397310321271753793838324741871932209981036771263911709751182518060382356407894943989760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1073888775705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2788292188856967681177284113974952122126912991132699850665991016426156034237397310321271753793838324741871932209981036771263911709751182518060382356407894943989760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-65747027916354973578621606693014037794301895905665546803637380143326280181860759436750888955406340873641511441229001707078346227398801168183040222408250136710383 : Int) * 1073888775705 + (1 : Int) * 2788292188856967681177284113974952122126912991132699850665991016426156034237397310321271753793838324741871932209981036771263911709751182518060382356407894943989760) * (2788292188856967681177284113974952122126912991132699850665991016426156034237397310321271753793838324741871932209981036771263911709751182518060382356407894943989760 : Int) = (-65747027913758529466402932480628198493352935511738442096342072924920165984932082604829743170251016966601571508642673779647854323865525927719899951674396445494511 : Int) * 2788292188856967681177284113974952122126912991132699850665991016426156034237397310321271753793838324741871932209981036771263911709751182518060382356407894943989760 * 1073888775705 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G002082F00LogY * q11EdgeS004G002082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082F00LogY) * q11EdgeS004G002082F00LogP6) / ((1 : Rat) - (q11EdgeS004G002082F00LogY ^ 2))))) + ((q11EdgeS004G002082F00LogUp - q11EdgeS004G002082F00LogDown) / q11EdgeS004G002082F00LogDown)) = N3.frac (-65747027913758529466402932480628198493352935511738442096342072924920165984932082604829743170251016966601571508642673779647854323865525927719899951674396445494511) (2788292188856967681177284113974952122126912991132699850665991016426156034237397310321271753793838324741871932209981036771263911709751182518060382356407894943989760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G002082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2788292188856967681177284113974952122126912991132699850665991016426156034237397310321271753793838324741871932209981036771263911709751182518060382356407894943989760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (265912264714905517690399562261100017750445651162404999796485044138541797088374835044982123736747581934153741093633750607611075564360731365018881068840779776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-65747027913758529466402932480628198493352935511738442096342072924920165984932082604829743170251016966601571508642673779647854323865525927719899951674396445494511 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 2788292188856967681177284113974952122126912991132699850665991016426156034237397310321271753793838324741871932209981036771263911709751182518060382356407894943989760) * (265912264714905517690399562261100017750445651162404999796485044138541797088374835044982123736747581934153741093633750607611075564360731365018881068840779776000000000000000000000 : Int) = (546678884500200136425308183521948122683172676276542600344200786250603030521109665811511535938438932708904232986184943092377458432834332109853519178116169452695120749179988081729 : Int) * 2788292188856967681177284113974952122126912991132699850665991016426156034237397310321271753793838324741871932209981036771263911709751182518060382356407894943989760 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G002082F00LogY * q11EdgeS004G002082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082F00LogY) * q11EdgeS004G002082F00LogP6) / ((1 : Rat) - (q11EdgeS004G002082F00LogY ^ 2))))) + ((q11EdgeS004G002082F00LogUp - q11EdgeS004G002082F00LogDown) / q11EdgeS004G002082F00LogDown)) + ((q11EdgeS004G002082F00LogK : Rat) * L2.hi)) = N3.frac (546678884500200136425308183521948122683172676276542600344200786250603030521109665811511535938438932708904232986184943092377458432834332109853519178116169452695120749179988081729) (265912264714905517690399562261100017750445651162404999796485044138541797088374835044982123736747581934153741093633750607611075564360731365018881068840779776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (265912264714905517690399562261100017750445651162404999796485044138541797088374835044982123736747581934153741093633750607611075564360731365018881068840779776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2260444025820 : Int) * 265912264714905517690399562261100017750445651162404999796485044138541797088374835044982123736747581934153741093633750607611075564360731365018881068840779776000000000000000000000 ≤ (546678884499952520218129638642154858410790756499954875579540966072235925733085966815136729378809638885260737732713723328397693723845027382964244751710740649047570629105789961151 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 236128330731254687779692638024521349941717345745705111013898267908031022395891225872701391582995166171244746526002050665344961943486635397704614287387310146435483491495812530176 rfl
  have hInt115 : (546678884499952520218129638642154858410790756499954875579540966072235925733085966815136729378809638885260737732713723328397693723845027382964244751710740649047570629105789961151 : Int) * 1099511627776 < ((2260444025820 : Int)+1) * 265912264714905517690399562261100017750445651162404999796485044138541797088374835044982123736747581934153741093633750607611075564360731365018881068840779776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29783933983650829910706924236578667808728305416699888782586776230510774692483609172280732153752415762908994567631699942266113620874095967314266781453469629564516508504187469823 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G002082F00LogY * q11EdgeS004G002082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G002082F00LogY) * q11EdgeS004G002082F00LogP6) / ((1 : Rat) - (q11EdgeS004G002082F00LogY ^ 2))))) + ((q11EdgeS004G002082F00LogK : Rat) * L2.lo))) = N3.frac (2260444025820) 1099511627776 := root129_rdn_cert (2260444025820 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (265912264714905517690399562261100017750445651162404999796485044138541797088374835044982123736747581934153741093633750607611075564360731365018881068840779776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2260444025822 : Int)-1) * 265912264714905517690399562261100017750445651162404999796485044138541797088374835044982123736747581934153741093633750607611075564360731365018881068840779776000000000000000000000 < (546678884500200136425308183521948122683172676276542600344200786250603030521109665811511535938438932708904232986184943092377458432834332109853519178116169452695120749179988081729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 242472965034950307133855326250610186499087205434685514437279270941789938876237474202846527013890125495361562493981927164043266415643145525287473640340649087761312946132514504703 rfl
  have hInt119 : (546678884500200136425308183521948122683172676276542600344200786250603030521109665811511535938438932708904232986184943092377458432834332109853519178116169452695120749179988081729 : Int) * 1099511627776 ≤ (2260444025822 : Int) * 265912264714905517690399562261100017750445651162404999796485044138541797088374835044982123736747581934153741093633750607611075564360731365018881068840779776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23439299679955210556544236010489831251358445727719485359205773196751858212137360842135596722857456438792178599651823443567809148717585839731407428500130688238687053867485495296 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G002082F00LogY * q11EdgeS004G002082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082F00LogY) * q11EdgeS004G002082F00LogP6) / ((1 : Rat) - (q11EdgeS004G002082F00LogY ^ 2))))) + ((q11EdgeS004G002082F00LogUp - q11EdgeS004G002082F00LogDown) / q11EdgeS004G002082F00LogDown)) + ((q11EdgeS004G002082F00LogK : Rat) * L2.hi))) = N3.frac (2260444025822) 1099511627776 := root129_rup_cert (2260444025822 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G002082F00LogPositive.lo = N3.frac (565111006455) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G002082F00LogPositive.hi = N3.frac (1130222012911) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2260444025820 : Int) * 274877906944 = (565111006455 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G002082F00LogY * q11EdgeS004G002082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G002082F00LogY) * q11EdgeS004G002082F00LogP6) / ((1 : Rat) - (q11EdgeS004G002082F00LogY ^ 2))))) + ((q11EdgeS004G002082F00LogK : Rat) * L2.lo))) = q11EdgeS004G002082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2260444025822 : Int) * 549755813888 = (1130222012911 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G002082F00LogY * q11EdgeS004G002082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082F00LogY) * q11EdgeS004G002082F00LogP6) / ((1 : Rat) - (q11EdgeS004G002082F00LogY ^ 2))))) + ((q11EdgeS004G002082F00LogUp - q11EdgeS004G002082F00LogDown) / q11EdgeS004G002082F00LogDown)) + ((q11EdgeS004G002082F00LogK : Rat) * L2.hi))) = q11EdgeS004G002082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G002082F00LogValue : QI := ⟨((565111006455 : Rat) / 274877906944), ((1130222012911 : Rat) / 549755813888)⟩
theorem q11EdgeS004G002082F00LogValue_exact : logI q11EdgeS004G002082F00LogArgument = q11EdgeS004G002082F00LogValue := by
  refine q11LogI082_exact q11EdgeS004G002082F00LogArgument q11EdgeS004G002082F00LogK q11EdgeS004G002082F00LogPositive q11EdgeS004G002082F00LogValue q11EdgeS004G002082F00LogK_exact q11EdgeS004G002082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082F00LogArgument = N3.frac (358640470496164386103701047677898639886121) (45899698416464698554626229918678025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (45899698416464698554626229918678025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45899698416464698554626229918678024999999 rfl
  have hInt7 : (0 : Int) * 45899698416464698554626229918678025000000 < (358640470496164386103701047677898639886121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 358640470496164386103701047677898639886120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G002082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G002082F00LogPositive.lo = N3.frac (565111006455) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G002082F00LogPositive.hi = N3.frac (1130222012911) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G002082F00LogValue.lo = N3.frac (565111006455) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G002082F00LogValue.hi = N3.frac (1130222012911) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (565111006455 : Int) * 274877906944 = (565111006455 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G002082F00LogPositive.lo = q11EdgeS004G002082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1130222012911 : Int) * 549755813888 = (1130222012911 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G002082F00LogPositive.hi = q11EdgeS004G002082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G002082F00AtanMagnitude : Rat := ((586261903726997469261 : Rat) / 122218864070000000000)
def q11EdgeS004G002082F00AtanReduced : Rat := ((122218864070000000000 : Rat) / 586261903726997469261)
def q11EdgeS004G002082F00AtanRatio : Rat := ((-97386447446997469261 : Rat) / 2467266478977989877044)
def q11EdgeS004G002082F00AtanDown : Rat := ((-1356226773 : Rat) / 34359738368)
def q11EdgeS004G002082F00AtanUp : Rat := ((-43399256735 : Rat) / 1099511627776)
def q11EdgeS004G002082F00AtanIndex : Nat := 1
theorem q11EdgeS004G002082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G002082F00AtanArgument = q11EdgeS004G002082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G002082F00AtanArgument = N3.frac (586261903726997469261) (122218864070000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt5 : (0 : Int) * 122218864070000000000 ≤ (586261903726997469261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 586261903726997469261 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G002082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G002082F00AtanMagnitude = N3.frac (586261903726997469261) (122218864070000000000) := rfl
  have hInt8 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (586261903726997469261 : Int) * 122218864070000000000 = (586261903726997469261 : Int) * 122218864070000000000 := rfl
  have hBridge11 : q11EdgeS004G002082F00AtanArgument = q11EdgeS004G002082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G002082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G002082F00AtanMagnitude = q11EdgeS004G002082F00AtanReduced := by
  have hBridge1 : q11EdgeS004G002082F00AtanMagnitude = N3.frac (586261903726997469261) (122218864070000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt5 : (1 : Int) * 122218864070000000000 < (586261903726997469261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 464043039656997469260 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G002082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (586261903726997469261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (586261903726997469261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 122218864070000000000 * (586261903726997469261 : Int) = (122218864070000000000 : Int) * 1 * (586261903726997469261 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G002082F00AtanMagnitude) = N3.frac (122218864070000000000) (586261903726997469261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G002082F00AtanReduced = N3.frac (122218864070000000000) (586261903726997469261) := rfl
  have hInt14 : (586261903726997469261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (586261903726997469261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (122218864070000000000 : Int) * 586261903726997469261 = (122218864070000000000 : Int) * 586261903726997469261 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G002082F00AtanMagnitude) = q11EdgeS004G002082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G002082F00AtanIndex_exact : atIdx q11EdgeS004G002082F00AtanReduced = q11EdgeS004G002082F00AtanIndex := by
  have hBridge1 : q11EdgeS004G002082F00AtanReduced = N3.frac (122218864070000000000) (586261903726997469261) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (586261903726997469261 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 586261903726997469260 rfl
  have hInt12 : (1 : Int) * 586261903726997469261 ≤ (122218864070000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 391489008833002530739 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G002082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (586261903726997469261 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 586261903726997469260 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (122218864070000000000 : Int) * 8 < (3 : Int) * 586261903726997469261 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 781034798620992407782 rfl
  have hBridge25 : q11EdgeS004G002082F00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G002082F00AtanIndex]
theorem q11EdgeS004G002082F00AtanRatio_exact : (q11EdgeS004G002082F00AtanReduced - (q11EdgeS004G002082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G002082F00AtanReduced * ((q11EdgeS004G002082F00AtanIndex : Rat) / 4)) = q11EdgeS004G002082F00AtanRatio := by
  have hBridge1 : q11EdgeS004G002082F00AtanReduced = N3.frac (122218864070000000000) (586261903726997469261) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G002082F00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G002082F00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G002082F00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G002082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (586261903726997469261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2345047614907989877044 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((122218864070000000000 : Int) * 4 - (1 : Int) * 586261903726997469261) * (2345047614907989877044 : Int) = (-97386447446997469261 : Int) * 586261903726997469261 * 4 := rfl
  have hBridge16 : (q11EdgeS004G002082F00AtanReduced - ((q11EdgeS004G002082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-97386447446997469261) (2345047614907989877044) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (586261903726997469261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (586261903726997469261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (122218864070000000000 : Int) * (1 : Int) * (586261903726997469261 : Int) = (30554716017500000000 : Int) * 586261903726997469261 * 4 := rfl
  have hBridge22 : (q11EdgeS004G002082F00AtanReduced * ((q11EdgeS004G002082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (30554716017500000000) (586261903726997469261) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (586261903726997469261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (586261903726997469261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 586261903726997469261 + (30554716017500000000 : Int) * 1) * (586261903726997469261 : Int) = (616816619744497469261 : Int) * 1 * 586261903726997469261 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G002082F00AtanReduced * ((q11EdgeS004G002082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (616816619744497469261) (586261903726997469261) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2345047614907989877044 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (586261903726997469261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2467266478977989877044 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (616816619744497469261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-97386447446997469261 : Int) * 586261903726997469261 * (2467266478977989877044 : Int) = (-97386447446997469261 : Int) * 2345047614907989877044 * (616816619744497469261 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G002082F00AtanReduced - ((q11EdgeS004G002082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G002082F00AtanReduced * ((q11EdgeS004G002082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-97386447446997469261) (2467266478977989877044) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G002082F00AtanRatio = N3.frac (-97386447446997469261) (2467266478977989877044) := rfl
  have hInt35 : (2467266478977989877044 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2467266478977989877044 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-97386447446997469261 : Int) * 2467266478977989877044 = (-97386447446997469261 : Int) * 2467266478977989877044 := rfl
  have hBridge38 : ((q11EdgeS004G002082F00AtanReduced - ((q11EdgeS004G002082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G002082F00AtanReduced * ((q11EdgeS004G002082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G002082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G002082F00AtanDown_exact : rdn q11EdgeS004G002082F00AtanRatio = q11EdgeS004G002082F00AtanDown := by
  have hBridge1 : q11EdgeS004G002082F00AtanRatio = N3.frac (-97386447446997469261) (2467266478977989877044) := rfl
  have hInt2 : 0 < (2467266478977989877044 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-43399256736 : Int) * 2467266478977989877044 ≤ (-97386447446997469261 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1522462656126994974848 rfl
  have hInt4 : (-97386447446997469261 : Int) * 1099511627776 < ((-43399256736 : Int)+1) * 2467266478977989877044 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 944803822850994902195 rfl
  have hBridge5 : (rdn q11EdgeS004G002082F00AtanRatio) = N3.frac (-43399256736) 1099511627776 := root129_rdn_cert (-43399256736 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G002082F00AtanDown = N3.frac (-1356226773) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-43399256736 : Int) * 34359738368 = (-1356226773 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G002082F00AtanRatio) = q11EdgeS004G002082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G002082F00AtanUp_exact : rup q11EdgeS004G002082F00AtanRatio = q11EdgeS004G002082F00AtanUp := by
  have hBridge1 : q11EdgeS004G002082F00AtanRatio = N3.frac (-97386447446997469261) (2467266478977989877044) := rfl
  have hInt2 : 0 < (2467266478977989877044 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-43399256735 : Int)-1) * 2467266478977989877044 < (-97386447446997469261 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1522462656126994974847 rfl
  have hInt4 : (-97386447446997469261 : Int) * 1099511627776 ≤ (-43399256735 : Int) * 2467266478977989877044 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 944803822850994902196 rfl
  have hBridge5 : (rup q11EdgeS004G002082F00AtanRatio) = N3.frac (-43399256735) 1099511627776 := root129_rup_cert (-43399256735 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G002082F00AtanUp = N3.frac (-43399256735) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-43399256735 : Int) * 1099511627776 = (-43399256735 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G002082F00AtanRatio) = q11EdgeS004G002082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G002082F00AtanH0 : Rat := ((80230802568309451196061490893604223781591210228168318999054251789609940860700066063655211359401161360771423 : Rat) / (35 * 2 ^ 350))
def q11EdgeS004G002082F00AtanH1 : Rat := ((67929922003364433912312947802551215594310500552923586635386892874824629491069380749819 : Rat) / (105 * 2 ^ 280))
def q11EdgeS004G002082F00AtanH2 : Rat := ((11505729008381574941601927710811229360457764584248551072530435343 : Rat) / (35 * 2 ^ 210))
def q11EdgeS004G002082F00AtanH3 : Rat := ((1392109765956868200338585081526524426176485 : Rat) / (7 * 2 ^ 140))
def q11EdgeS004G002082F00AtanH4 : Rat := ((1179086697123027854173 : Rat) / (9 * 2 ^ 70))
def q11EdgeS004G002082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G002082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G002082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G002082F00AtanP1 : Rat := ((1839351059801993529 : Rat) / (1 * 2 ^ 70))
def q11EdgeS004G002082F00AtanP2 : Rat := ((3383212321194716775397788042557873841 : Rat) / (1 * 2 ^ 140))
def q11EdgeS004G002082F00AtanP3 : Rat := ((6222915168524664834864218985193134729276739047480374889 : Rat) / (1 * 2 ^ 210))
def q11EdgeS004G002082F00AtanP4 : Rat := ((11446125610283743428300286986077854903588689139154790400100041866472093281 : Rat) / (1 * 2 ^ 280))
def q11EdgeS004G002082F00AtanP5 : Rat := ((21053443271902143436897161521239326305041550991405209654541768143271335899893835449446378649 : Rat) / (1 * 2 ^ 350))
def q11EdgeS004G002082F00AtanP6 : Rat := ((38724673194654357742260800275806949210126469612006476247428938153889418922936400504411185349199941599981762321 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS004G002082F00AtanH6_exact : hsum (-q11EdgeS004G002082F00AtanDown ^ 2) 6 0 = q11EdgeS004G002082F00AtanH6 := by
  have hBridge1 : q11EdgeS004G002082F00AtanDown = N3.frac (-1356226773) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1356226773 : Int) * (-1356226773 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1839351059801993529 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G002082F00AtanDown * q11EdgeS004G002082F00AtanDown) = N3.frac (1839351059801993529) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F00AtanDown ^ 2) = (q11EdgeS004G002082F00AtanDown * q11EdgeS004G002082F00AtanDown) := pow_two q11EdgeS004G002082F00AtanDown
  have hBridge8 : (q11EdgeS004G002082F00AtanDown ^ 2) = N3.frac (1839351059801993529) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082F00AtanDown ^ 2)) = N3.frac (-1839351059801993529) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1839351059801993529) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G002082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G002082F00AtanH5_exact : hsum (-q11EdgeS004G002082F00AtanDown ^ 2) 5 1 = q11EdgeS004G002082F00AtanH5 := by
  have hBridge1 : q11EdgeS004G002082F00AtanDown = N3.frac (-1356226773) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1356226773 : Int) * (-1356226773 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1839351059801993529 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G002082F00AtanDown * q11EdgeS004G002082F00AtanDown) = N3.frac (1839351059801993529) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F00AtanDown ^ 2) = (q11EdgeS004G002082F00AtanDown * q11EdgeS004G002082F00AtanDown) := pow_two q11EdgeS004G002082F00AtanDown
  have hBridge8 : (q11EdgeS004G002082F00AtanDown ^ 2) = N3.frac (1839351059801993529) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082F00AtanDown ^ 2)) = N3.frac (-1839351059801993529) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1839351059801993529) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1839351059801993529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G002082F00AtanDown ^ 2)) * q11EdgeS004G002082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G002082F00AtanDown ^ 2)) * q11EdgeS004G002082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G002082F00AtanDown ^ 2)) * q11EdgeS004G002082F00AtanH6)) = q11EdgeS004G002082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082F00AtanDown ^ 2) 5 0 q11EdgeS004G002082F00AtanH6 q11EdgeS004G002082F00AtanH5 q11EdgeS004G002082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6adc53842550f35a : q11EdgeS004G002082F00AtanH4 = N3.frac (1179086697123027854173) (((9 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS004G002082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F00AtanH4_exact : hsum (-q11EdgeS004G002082F00AtanDown ^ 2) 4 2 = q11EdgeS004G002082F00AtanH4 := by
  have hBridge1 : q11EdgeS004G002082F00AtanDown = N3.frac (-1356226773) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1356226773 : Int) * (-1356226773 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1839351059801993529 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G002082F00AtanDown * q11EdgeS004G002082F00AtanDown) = N3.frac (1839351059801993529) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F00AtanDown ^ 2) = (q11EdgeS004G002082F00AtanDown * q11EdgeS004G002082F00AtanDown) := pow_two q11EdgeS004G002082F00AtanDown
  have hBridge8 : (q11EdgeS004G002082F00AtanDown ^ 2) = N3.frac (1839351059801993529) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082F00AtanDown ^ 2)) = N3.frac (-1839351059801993529) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1839351059801993529) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082F00AtanH4 = N3.frac (1179086697123027854173) (((9 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_6adc53842550f35a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1839351059801993529 : Int) * (1 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (-167213732709272139 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G002082F00AtanDown ^ 2)) * q11EdgeS004G002082F00AtanH5) = N3.frac (-167213732709272139) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 70 : Nat) : Int) + (-167213732709272139 : Int) * 9) * (((9 * 2 ^ 70 : Nat) : Int) : Int) = (1179086697123027854173 : Int) * 9 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G002082F00AtanDown ^ 2)) * q11EdgeS004G002082F00AtanH5)) = N3.frac (1179086697123027854173) (((9 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1179086697123027854173 : Int) * ((9 * 2 ^ 70 : Nat) : Int) = (1179086697123027854173 : Int) * ((9 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G002082F00AtanDown ^ 2)) * q11EdgeS004G002082F00AtanH5)) = q11EdgeS004G002082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082F00AtanDown ^ 2) 4 1 q11EdgeS004G002082F00AtanH5 q11EdgeS004G002082F00AtanH4 q11EdgeS004G002082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fec75600c04e6338 : q11EdgeS004G002082F00AtanH3 = N3.frac (1392109765956868200338585081526524426176485) (((7 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS004G002082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F00AtanH3_exact : hsum (-q11EdgeS004G002082F00AtanDown ^ 2) 3 3 = q11EdgeS004G002082F00AtanH3 := by
  have hBridge1 : q11EdgeS004G002082F00AtanDown = N3.frac (-1356226773) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1356226773 : Int) * (-1356226773 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1839351059801993529 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G002082F00AtanDown * q11EdgeS004G002082F00AtanDown) = N3.frac (1839351059801993529) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F00AtanDown ^ 2) = (q11EdgeS004G002082F00AtanDown * q11EdgeS004G002082F00AtanDown) := pow_two q11EdgeS004G002082F00AtanDown
  have hBridge8 : (q11EdgeS004G002082F00AtanDown ^ 2) = N3.frac (1839351059801993529) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082F00AtanDown ^ 2)) = N3.frac (-1839351059801993529) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1839351059801993529) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082F00AtanH3 = N3.frac (1392109765956868200338585081526524426176485) (((7 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_fec75600c04e6338
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082F00AtanH4 = N3.frac (1179086697123027854173) (((9 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_6adc53842550f35a
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1839351059801993529 : Int) * (1179086697123027854173 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (-240972707327963715342472930571166849613 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((9 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082F00AtanDown ^ 2)) * q11EdgeS004G002082F00AtanH4) = N3.frac (-240972707327963715342472930571166849613) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 140 : Nat) : Int) + (-240972707327963715342472930571166849613 : Int) * 7) * (((7 * 2 ^ 140 : Nat) : Int) : Int) = (1392109765956868200338585081526524426176485 : Int) * 7 * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G002082F00AtanDown ^ 2)) * q11EdgeS004G002082F00AtanH4)) = N3.frac (1392109765956868200338585081526524426176485) (((7 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1392109765956868200338585081526524426176485 : Int) * ((7 * 2 ^ 140 : Nat) : Int) = (1392109765956868200338585081526524426176485 : Int) * ((7 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G002082F00AtanDown ^ 2)) * q11EdgeS004G002082F00AtanH4)) = q11EdgeS004G002082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082F00AtanDown ^ 2) 3 2 q11EdgeS004G002082F00AtanH4 q11EdgeS004G002082F00AtanH3 q11EdgeS004G002082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5cf0b907404e72f9 : q11EdgeS004G002082F00AtanH2 = N3.frac (11505729008381574941601927710811229360457764584248551072530435343) (((35 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS004G002082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F00AtanH2_exact : hsum (-q11EdgeS004G002082F00AtanDown ^ 2) 2 4 = q11EdgeS004G002082F00AtanH2 := by
  have hBridge1 : q11EdgeS004G002082F00AtanDown = N3.frac (-1356226773) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1356226773 : Int) * (-1356226773 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1839351059801993529 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G002082F00AtanDown * q11EdgeS004G002082F00AtanDown) = N3.frac (1839351059801993529) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F00AtanDown ^ 2) = (q11EdgeS004G002082F00AtanDown * q11EdgeS004G002082F00AtanDown) := pow_two q11EdgeS004G002082F00AtanDown
  have hBridge8 : (q11EdgeS004G002082F00AtanDown ^ 2) = N3.frac (1839351059801993529) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082F00AtanDown ^ 2)) = N3.frac (-1839351059801993529) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1839351059801993529) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082F00AtanH2 = N3.frac (11505729008381574941601927710811229360457764584248551072530435343) (((35 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_5cf0b907404e72f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082F00AtanH3 = N3.frac (1392109765956868200338585081526524426176485) (((7 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_fec75600c04e6338
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-1839351059801993529 : Int) * (1392109765956868200338585081526524426176485 : Int) * (((7 * 2 ^ 210 : Nat) : Int) : Int) = (-2560578573373470696571313418044834884277295037301594181965565 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((7 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082F00AtanDown ^ 2)) * q11EdgeS004G002082F00AtanH3) = N3.frac (-2560578573373470696571313418044834884277295037301594181965565) (((7 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 210 : Nat) : Int) + (-2560578573373470696571313418044834884277295037301594181965565 : Int) * 5) * (((35 * 2 ^ 210 : Nat) : Int) : Int) = (11505729008381574941601927710811229360457764584248551072530435343 : Int) * 5 * ((7 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G002082F00AtanDown ^ 2)) * q11EdgeS004G002082F00AtanH3)) = N3.frac (11505729008381574941601927710811229360457764584248551072530435343) (((35 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (11505729008381574941601927710811229360457764584248551072530435343 : Int) * ((35 * 2 ^ 210 : Nat) : Int) = (11505729008381574941601927710811229360457764584248551072530435343 : Int) * ((35 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G002082F00AtanDown ^ 2)) * q11EdgeS004G002082F00AtanH3)) = q11EdgeS004G002082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082F00AtanDown ^ 2) 2 3 q11EdgeS004G002082F00AtanH3 q11EdgeS004G002082F00AtanH2 q11EdgeS004G002082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1529080a6c5758af : q11EdgeS004G002082F00AtanH1 = N3.frac (67929922003364433912312947802551215594310500552923586635386892874824629491069380749819) (((105 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS004G002082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F00AtanH1_exact : hsum (-q11EdgeS004G002082F00AtanDown ^ 2) 1 5 = q11EdgeS004G002082F00AtanH1 := by
  have hBridge1 : q11EdgeS004G002082F00AtanDown = N3.frac (-1356226773) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1356226773 : Int) * (-1356226773 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1839351059801993529 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G002082F00AtanDown * q11EdgeS004G002082F00AtanDown) = N3.frac (1839351059801993529) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F00AtanDown ^ 2) = (q11EdgeS004G002082F00AtanDown * q11EdgeS004G002082F00AtanDown) := pow_two q11EdgeS004G002082F00AtanDown
  have hBridge8 : (q11EdgeS004G002082F00AtanDown ^ 2) = N3.frac (1839351059801993529) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082F00AtanDown ^ 2)) = N3.frac (-1839351059801993529) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1839351059801993529) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082F00AtanH1 = N3.frac (67929922003364433912312947802551215594310500552923586635386892874824629491069380749819) (((105 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_1529080a6c5758af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082F00AtanH2 = N3.frac (11505729008381574941601927710811229360457764584248551072530435343) (((35 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_5cf0b907404e72f9
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-1839351059801993529 : Int) * (11505729008381574941601927710811229360457764584248551072530435343 : Int) * (((35 * 2 ^ 280 : Nat) : Int) : Int) = (-21163074845361189956072978757315379391246271300432202808847155345673497037638895447 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((35 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082F00AtanDown ^ 2)) * q11EdgeS004G002082F00AtanH2) = N3.frac (-21163074845361189956072978757315379391246271300432202808847155345673497037638895447) (((35 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 280 : Nat) : Int) + (-21163074845361189956072978757315379391246271300432202808847155345673497037638895447 : Int) * 3) * (((105 * 2 ^ 280 : Nat) : Int) : Int) = (67929922003364433912312947802551215594310500552923586635386892874824629491069380749819 : Int) * 3 * ((35 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G002082F00AtanDown ^ 2)) * q11EdgeS004G002082F00AtanH2)) = N3.frac (67929922003364433912312947802551215594310500552923586635386892874824629491069380749819) (((105 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (67929922003364433912312947802551215594310500552923586635386892874824629491069380749819 : Int) * ((105 * 2 ^ 280 : Nat) : Int) = (67929922003364433912312947802551215594310500552923586635386892874824629491069380749819 : Int) * ((105 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G002082F00AtanDown ^ 2)) * q11EdgeS004G002082F00AtanH2)) = q11EdgeS004G002082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082F00AtanDown ^ 2) 1 4 q11EdgeS004G002082F00AtanH2 q11EdgeS004G002082F00AtanH1 q11EdgeS004G002082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_00dabc1f30450b28 : q11EdgeS004G002082F00AtanH0 = N3.frac (80230802568309451196061490893604223781591210228168318999054251789609940860700066063655211359401161360771423) (((35 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS004G002082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F00AtanH0_exact : hsum (-q11EdgeS004G002082F00AtanDown ^ 2) 0 6 = q11EdgeS004G002082F00AtanH0 := by
  have hBridge1 : q11EdgeS004G002082F00AtanDown = N3.frac (-1356226773) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1356226773 : Int) * (-1356226773 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1839351059801993529 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G002082F00AtanDown * q11EdgeS004G002082F00AtanDown) = N3.frac (1839351059801993529) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F00AtanDown ^ 2) = (q11EdgeS004G002082F00AtanDown * q11EdgeS004G002082F00AtanDown) := pow_two q11EdgeS004G002082F00AtanDown
  have hBridge8 : (q11EdgeS004G002082F00AtanDown ^ 2) = N3.frac (1839351059801993529) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082F00AtanDown ^ 2)) = N3.frac (-1839351059801993529) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1839351059801993529) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082F00AtanH0 = N3.frac (80230802568309451196061490893604223781591210228168318999054251789609940860700066063655211359401161360771423) (((35 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_00dabc1f30450b28
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082F00AtanH1 = N3.frac (67929922003364433912312947802551215594310500552923586635386892874824629491069380749819) (((105 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_1529080a6c5758af
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-1839351059801993529 : Int) * (67929922003364433912312947802551215594310500552923586635386892874824629491069380749819 : Int) * (((35 * 2 ^ 350 : Nat) : Int) : Int) = (-41648991343051710317240441968819146288564392721520331761357588932359802396902218795437999453237668640417 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((105 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082F00AtanDown ^ 2)) * q11EdgeS004G002082F00AtanH1) = N3.frac (-41648991343051710317240441968819146288564392721520331761357588932359802396902218795437999453237668640417) (((35 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 350 : Nat) : Int) + (-41648991343051710317240441968819146288564392721520331761357588932359802396902218795437999453237668640417 : Int) * 1) * (((35 * 2 ^ 350 : Nat) : Int) : Int) = (80230802568309451196061490893604223781591210228168318999054251789609940860700066063655211359401161360771423 : Int) * 1 * ((35 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G002082F00AtanDown ^ 2)) * q11EdgeS004G002082F00AtanH1)) = N3.frac (80230802568309451196061490893604223781591210228168318999054251789609940860700066063655211359401161360771423) (((35 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (80230802568309451196061490893604223781591210228168318999054251789609940860700066063655211359401161360771423 : Int) * ((35 * 2 ^ 350 : Nat) : Int) = (80230802568309451196061490893604223781591210228168318999054251789609940860700066063655211359401161360771423 : Int) * ((35 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G002082F00AtanDown ^ 2)) * q11EdgeS004G002082F00AtanH1)) = q11EdgeS004G002082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082F00AtanDown ^ 2) 0 5 q11EdgeS004G002082F00AtanH1 q11EdgeS004G002082F00AtanH0 q11EdgeS004G002082F00AtanH1_exact hBridge33
theorem q11EdgeS004G002082F00AtanP0_exact : (q11EdgeS004G002082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G002082F00AtanP0 := by
  have hBridge1 : q11EdgeS004G002082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G002082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dcfc731e648e4de9 : q11EdgeS004G002082F00AtanP1 = N3.frac (1839351059801993529) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS004G002082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F00AtanP1_exact : (q11EdgeS004G002082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G002082F00AtanP1 := by
  have hBridge1 : q11EdgeS004G002082F00AtanP1 = N3.frac (1839351059801993529) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_dcfc731e648e4de9
  have hBridge2 : q11EdgeS004G002082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G002082F00AtanDown = N3.frac (-1356226773) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1356226773 : Int) * (-1356226773 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1839351059801993529 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G002082F00AtanDown * q11EdgeS004G002082F00AtanDown) = N3.frac (1839351059801993529) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F00AtanDown ^ 2) = (q11EdgeS004G002082F00AtanDown * q11EdgeS004G002082F00AtanDown) := pow_two q11EdgeS004G002082F00AtanDown
  have hBridge10 : (q11EdgeS004G002082F00AtanDown ^ 2) = N3.frac (1839351059801993529) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1839351059801993529 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1839351059801993529 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082F00AtanP0 * (q11EdgeS004G002082F00AtanDown ^ 2)) = N3.frac (1839351059801993529) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1839351059801993529 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (1839351059801993529 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082F00AtanP0 * (q11EdgeS004G002082F00AtanDown ^ 2)) = q11EdgeS004G002082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F00AtanDown ^ 2) 0 q11EdgeS004G002082F00AtanP0 q11EdgeS004G002082F00AtanP1 q11EdgeS004G002082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ca0ecf1f2742385b : q11EdgeS004G002082F00AtanP2 = N3.frac (3383212321194716775397788042557873841) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS004G002082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F00AtanP2_exact : (q11EdgeS004G002082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G002082F00AtanP2 := by
  have hBridge1 : q11EdgeS004G002082F00AtanP2 = N3.frac (3383212321194716775397788042557873841) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_ca0ecf1f2742385b
  have hBridge2 : q11EdgeS004G002082F00AtanP1 = N3.frac (1839351059801993529) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_dcfc731e648e4de9
  have hBridge3 : q11EdgeS004G002082F00AtanDown = N3.frac (-1356226773) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1356226773 : Int) * (-1356226773 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1839351059801993529 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G002082F00AtanDown * q11EdgeS004G002082F00AtanDown) = N3.frac (1839351059801993529) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F00AtanDown ^ 2) = (q11EdgeS004G002082F00AtanDown * q11EdgeS004G002082F00AtanDown) := pow_two q11EdgeS004G002082F00AtanDown
  have hBridge10 : (q11EdgeS004G002082F00AtanDown ^ 2) = N3.frac (1839351059801993529) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1839351059801993529 : Int) * (1839351059801993529 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (3383212321194716775397788042557873841 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082F00AtanP1 * (q11EdgeS004G002082F00AtanDown ^ 2)) = N3.frac (3383212321194716775397788042557873841) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3383212321194716775397788042557873841 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (3383212321194716775397788042557873841 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082F00AtanP1 * (q11EdgeS004G002082F00AtanDown ^ 2)) = q11EdgeS004G002082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F00AtanDown ^ 2) 1 q11EdgeS004G002082F00AtanP1 q11EdgeS004G002082F00AtanP2 q11EdgeS004G002082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c6808607200472ec : q11EdgeS004G002082F00AtanP3 = N3.frac (6222915168524664834864218985193134729276739047480374889) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS004G002082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F00AtanP3_exact : (q11EdgeS004G002082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G002082F00AtanP3 := by
  have hBridge1 : q11EdgeS004G002082F00AtanP3 = N3.frac (6222915168524664834864218985193134729276739047480374889) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_c6808607200472ec
  have hBridge2 : q11EdgeS004G002082F00AtanP2 = N3.frac (3383212321194716775397788042557873841) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_ca0ecf1f2742385b
  have hBridge3 : q11EdgeS004G002082F00AtanDown = N3.frac (-1356226773) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1356226773 : Int) * (-1356226773 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1839351059801993529 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G002082F00AtanDown * q11EdgeS004G002082F00AtanDown) = N3.frac (1839351059801993529) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F00AtanDown ^ 2) = (q11EdgeS004G002082F00AtanDown * q11EdgeS004G002082F00AtanDown) := pow_two q11EdgeS004G002082F00AtanDown
  have hBridge10 : (q11EdgeS004G002082F00AtanDown ^ 2) = N3.frac (1839351059801993529) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3383212321194716775397788042557873841 : Int) * (1839351059801993529 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (6222915168524664834864218985193134729276739047480374889 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082F00AtanP2 * (q11EdgeS004G002082F00AtanDown ^ 2)) = N3.frac (6222915168524664834864218985193134729276739047480374889) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6222915168524664834864218985193134729276739047480374889 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (6222915168524664834864218985193134729276739047480374889 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082F00AtanP2 * (q11EdgeS004G002082F00AtanDown ^ 2)) = q11EdgeS004G002082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F00AtanDown ^ 2) 2 q11EdgeS004G002082F00AtanP2 q11EdgeS004G002082F00AtanP3 q11EdgeS004G002082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5fee3fa460bdb415 : q11EdgeS004G002082F00AtanP4 = N3.frac (11446125610283743428300286986077854903588689139154790400100041866472093281) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS004G002082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F00AtanP4_exact : (q11EdgeS004G002082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G002082F00AtanP4 := by
  have hBridge1 : q11EdgeS004G002082F00AtanP4 = N3.frac (11446125610283743428300286986077854903588689139154790400100041866472093281) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_5fee3fa460bdb415
  have hBridge2 : q11EdgeS004G002082F00AtanP3 = N3.frac (6222915168524664834864218985193134729276739047480374889) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_c6808607200472ec
  have hBridge3 : q11EdgeS004G002082F00AtanDown = N3.frac (-1356226773) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1356226773 : Int) * (-1356226773 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1839351059801993529 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G002082F00AtanDown * q11EdgeS004G002082F00AtanDown) = N3.frac (1839351059801993529) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F00AtanDown ^ 2) = (q11EdgeS004G002082F00AtanDown * q11EdgeS004G002082F00AtanDown) := pow_two q11EdgeS004G002082F00AtanDown
  have hBridge10 : (q11EdgeS004G002082F00AtanDown ^ 2) = N3.frac (1839351059801993529) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6222915168524664834864218985193134729276739047480374889 : Int) * (1839351059801993529 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (11446125610283743428300286986077854903588689139154790400100041866472093281 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082F00AtanP3 * (q11EdgeS004G002082F00AtanDown ^ 2)) = N3.frac (11446125610283743428300286986077854903588689139154790400100041866472093281) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11446125610283743428300286986077854903588689139154790400100041866472093281 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (11446125610283743428300286986077854903588689139154790400100041866472093281 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082F00AtanP3 * (q11EdgeS004G002082F00AtanDown ^ 2)) = q11EdgeS004G002082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F00AtanDown ^ 2) 3 q11EdgeS004G002082F00AtanP3 q11EdgeS004G002082F00AtanP4 q11EdgeS004G002082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4e5e0b09c465ab12 : q11EdgeS004G002082F00AtanP5 = N3.frac (21053443271902143436897161521239326305041550991405209654541768143271335899893835449446378649) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS004G002082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F00AtanP5_exact : (q11EdgeS004G002082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G002082F00AtanP5 := by
  have hBridge1 : q11EdgeS004G002082F00AtanP5 = N3.frac (21053443271902143436897161521239326305041550991405209654541768143271335899893835449446378649) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_4e5e0b09c465ab12
  have hBridge2 : q11EdgeS004G002082F00AtanP4 = N3.frac (11446125610283743428300286986077854903588689139154790400100041866472093281) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_5fee3fa460bdb415
  have hBridge3 : q11EdgeS004G002082F00AtanDown = N3.frac (-1356226773) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1356226773 : Int) * (-1356226773 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1839351059801993529 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G002082F00AtanDown * q11EdgeS004G002082F00AtanDown) = N3.frac (1839351059801993529) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F00AtanDown ^ 2) = (q11EdgeS004G002082F00AtanDown * q11EdgeS004G002082F00AtanDown) := pow_two q11EdgeS004G002082F00AtanDown
  have hBridge10 : (q11EdgeS004G002082F00AtanDown ^ 2) = N3.frac (1839351059801993529) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11446125610283743428300286986077854903588689139154790400100041866472093281 : Int) * (1839351059801993529 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (21053443271902143436897161521239326305041550991405209654541768143271335899893835449446378649 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082F00AtanP4 * (q11EdgeS004G002082F00AtanDown ^ 2)) = N3.frac (21053443271902143436897161521239326305041550991405209654541768143271335899893835449446378649) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21053443271902143436897161521239326305041550991405209654541768143271335899893835449446378649 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (21053443271902143436897161521239326305041550991405209654541768143271335899893835449446378649 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082F00AtanP4 * (q11EdgeS004G002082F00AtanDown ^ 2)) = q11EdgeS004G002082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F00AtanDown ^ 2) 4 q11EdgeS004G002082F00AtanP4 q11EdgeS004G002082F00AtanP5 q11EdgeS004G002082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_848af897db9e2284 : q11EdgeS004G002082F00AtanP6 = N3.frac (38724673194654357742260800275806949210126469612006476247428938153889418922936400504411185349199941599981762321) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS004G002082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F00AtanP6_exact : (q11EdgeS004G002082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G002082F00AtanP6 := by
  have hBridge1 : q11EdgeS004G002082F00AtanP6 = N3.frac (38724673194654357742260800275806949210126469612006476247428938153889418922936400504411185349199941599981762321) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_848af897db9e2284
  have hBridge2 : q11EdgeS004G002082F00AtanP5 = N3.frac (21053443271902143436897161521239326305041550991405209654541768143271335899893835449446378649) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_4e5e0b09c465ab12
  have hBridge3 : q11EdgeS004G002082F00AtanDown = N3.frac (-1356226773) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1356226773 : Int) * (-1356226773 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1839351059801993529 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G002082F00AtanDown * q11EdgeS004G002082F00AtanDown) = N3.frac (1839351059801993529) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F00AtanDown ^ 2) = (q11EdgeS004G002082F00AtanDown * q11EdgeS004G002082F00AtanDown) := pow_two q11EdgeS004G002082F00AtanDown
  have hBridge10 : (q11EdgeS004G002082F00AtanDown ^ 2) = N3.frac (1839351059801993529) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21053443271902143436897161521239326305041550991405209654541768143271335899893835449446378649 : Int) * (1839351059801993529 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (38724673194654357742260800275806949210126469612006476247428938153889418922936400504411185349199941599981762321 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082F00AtanP5 * (q11EdgeS004G002082F00AtanDown ^ 2)) = N3.frac (38724673194654357742260800275806949210126469612006476247428938153889418922936400504411185349199941599981762321) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38724673194654357742260800275806949210126469612006476247428938153889418922936400504411185349199941599981762321 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (38724673194654357742260800275806949210126469612006476247428938153889418922936400504411185349199941599981762321 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082F00AtanP5 * (q11EdgeS004G002082F00AtanDown ^ 2)) = q11EdgeS004G002082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F00AtanDown ^ 2) 5 q11EdgeS004G002082F00AtanP5 q11EdgeS004G002082F00AtanP6 q11EdgeS004G002082F00AtanP5_exact hBridge19
def q11EdgeS004G002082F00AtanSeries : QI := ⟨((-1670000106367477717554564206316585521137577104222542338143069923177667093132436169173789494247638114888545972773363130969669713785689765903 : Rat) / (455 * 2 ^ 455)), ((-1670000106328977814255859428555028342015573357091074240531499728702341773765035892143565039737837185449216162596317373826111787395652487153 : Rat) / (455 * 2 ^ 455))⟩
def q11EdgeS004G002082F00AtanShifted : QI := ⟨((829716975195140062921180657049206894772575166161048341763172392544495434245560698557677645348734418963687419764591823289574413436629200032045019562146593 : Rat) / (43392181396484375 * 2 ^ 455)), ((829716975198811699825264572031765094629637409076608383741348732663684136545535927385229040649528020910362200015540246413894972452545563095447015258948831 : Rat) / (43392181396484375 * 2 ^ 455))⟩
def q11EdgeS004G002082F00AtanPositive : QI := ⟨((5511598908890564377553270615253008475822978282300887702732102879870527399545247020189970714605634780104480403782014671689193449141785726821311366426688289 : Rat) / (43392181396484375 * 2 ^ 455)), ((5511598908894236014477539565608766207857771380477009394071296481898452046512463340364396553027253336586886197709401230942063016173501107887628293992449247 : Rat) / (43392181396484375 * 2 ^ 455))⟩
def q11EdgeS004G002082F00AtanValue : QI := ⟨((187641084593 : Rat) / 137438953472), ((750564338373 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_65dc0f8d4a510508 : q11EdgeS004G002082F00AtanSeries.lo = N3.frac (-1670000106367477717554564206316585521137577104222542338143069923177667093132436169173789494247638114888545972773363130969669713785689765903) (((455 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G002082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2a99e0aa13a345a9 : q11EdgeS004G002082F00AtanSeries.hi = N3.frac (-1670000106328977814255859428555028342015573357091074240531499728702341773765035892143565039737837185449216162596317373826111787395652487153) (((455 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G002082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F00AtanSeries_exact : atser q11EdgeS004G002082F00AtanRatio = q11EdgeS004G002082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G002082F00AtanRatio q11EdgeS004G002082F00AtanDown q11EdgeS004G002082F00AtanUp q11EdgeS004G002082F00AtanH0 q11EdgeS004G002082F00AtanP6 q11EdgeS004G002082F00AtanSeries
    q11EdgeS004G002082F00AtanDown_exact q11EdgeS004G002082F00AtanUp_exact q11EdgeS004G002082F00AtanH0_exact q11EdgeS004G002082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082F00AtanDown = N3.frac (-1356226773) (34359738368) := rfl
  have hBridge5 : q11EdgeS004G002082F00AtanUp = N3.frac (-43399256735) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G002082F00AtanH0 = N3.frac (80230802568309451196061490893604223781591210228168318999054251789609940860700066063655211359401161360771423) (((35 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_00dabc1f30450b28
  have hBridge7 : q11EdgeS004G002082F00AtanP6 = N3.frac (38724673194654357742260800275806949210126469612006476247428938153889418922936400504411185349199941599981762321) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_848af897db9e2284
  have hInt8 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-1356226773 : Int) * 1 < (0 : Int) * 34359738368 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1356226772 rfl
  have hBridge11 : q11EdgeS004G002082F00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (-1356226773 : Int) * (80230802568309451196061490893604223781591210228168318999054251789609940860700066063655211359401161360771423 : Int) * (((35 * 2 ^ 385 : Nat) : Int) : Int) = (-108811162462418439061035466104201742758477303852913312976921937956552165022228093118397919886593580284771315805907979 : Int) * 34359738368 * ((35 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G002082F00AtanDown * q11EdgeS004G002082F00AtanH0) = N3.frac (-108811162462418439061035466104201742758477303852913312976921937956552165022228093118397919886593580284771315805907979) (((35 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G002082F00AtanDown) = N3.frac (1356226773) (34359738368) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-1356226773) (34359738368))
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1356226773 : Int) * (38724673194654357742260800275806949210126469612006476247428938153889418922936400504411185349199941599981762321 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (52519438562265680451173930882455168698224720803774105336151698339266024024699170140333154171250314927931722371462820133 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G002082F00AtanDown) * q11EdgeS004G002082F00AtanP6) = N3.frac (52519438562265680451173930882455168698224720803774105336151698339266024024699170140333154171250314927931722371462820133) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (52519438562265680451173930882455168698224720803774105336151698339266024024699170140333154171250314927931722371462820133 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (52519438562265680451173930882455168698224720803774105336151698339266024024699170140333154171250314927931722371462820133 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G002082F00AtanDown) * q11EdgeS004G002082F00AtanP6) / (13 : Rat)) = N3.frac (52519438562265680451173930882455168698224720803774105336151698339266024024699170140333154171250314927931722371462820133) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((35 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((455 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt33 : ((-108811162462418439061035466104201742758477303852913312976921937956552165022228093118397919886593580284771315805907979 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (52519438562265680451173930882455168698224720803774105336151698339266024024699170140333154171250314927931722371462820133 : Int) * ((35 * 2 ^ 385 : Nat) : Int)) * (((455 * 2 ^ 455 : Nat) : Int) : Int) = (-1670000106367477717554564206316585521137577104222542338143069923177667093132436169173789494247638114888545972773363130969669713785689765903 : Int) * ((35 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G002082F00AtanDown * q11EdgeS004G002082F00AtanH0) - (((-q11EdgeS004G002082F00AtanDown) * q11EdgeS004G002082F00AtanP6) / (13 : Rat))) = N3.frac (-1670000106367477717554564206316585521137577104222542338143069923177667093132436169173789494247638114888545972773363130969669713785689765903) (((455 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((35 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt36 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((455 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt38 : ((-108811162462418439061035466104201742758477303852913312976921937956552165022228093118397919886593580284771315805907979 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (52519438562265680451173930882455168698224720803774105336151698339266024024699170140333154171250314927931722371462820133 : Int) * ((35 * 2 ^ 385 : Nat) : Int)) * (((455 * 2 ^ 455 : Nat) : Int) : Int) = (-1670000106367477713878203506957987889555401942450680529267339466913479719601817285425167812518696205065225180785841086014449147783292356593 : Int) * ((35 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G002082F00AtanDown * q11EdgeS004G002082F00AtanH0) + (((-q11EdgeS004G002082F00AtanDown) * q11EdgeS004G002082F00AtanP6) / (13 : Rat))) = N3.frac (-1670000106367477713878203506957987889555401942450680529267339466913479719601817285425167812518696205065225180785841086014449147783292356593) (((455 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-43399256735 : Int) * 34359738368 - (-1356226773 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge44 : (q11EdgeS004G002082F00AtanUp - q11EdgeS004G002082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((455 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((455 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt48 : ((-1670000106367477713878203506957987889555401942450680529267339466913479719601817285425167812518696205065225180785841086014449147783292356593 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 455 : Nat) : Int)) * (((455 * 2 ^ 455 : Nat) : Int) : Int) = (-1670000106328977814255859428555028342015573357091074240531499728702341773765035892143565039737837185449216162596317373826111787395652487153 : Int) * ((455 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G002082F00AtanDown * q11EdgeS004G002082F00AtanH0) + (((-q11EdgeS004G002082F00AtanDown) * q11EdgeS004G002082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G002082F00AtanUp - q11EdgeS004G002082F00AtanDown)) = N3.frac (-1670000106328977814255859428555028342015573357091074240531499728702341773765035892143565039737837185449216162596317373826111787395652487153) (((455 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G002082F00AtanSeries.lo = N3.frac (-1670000106367477717554564206316585521137577104222542338143069923177667093132436169173789494247638114888545972773363130969669713785689765903) (((455 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_65dc0f8d4a510508
  have hBridge53 : q11EdgeS004G002082F00AtanSeries.hi = N3.frac (-1670000106328977814255859428555028342015573357091074240531499728702341773765035892143565039737837185449216162596317373826111787395652487153) (((455 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_2a99e0aa13a345a9
  have hInt54 : (((455 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (((455 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt56 : (-1670000106367477717554564206316585521137577104222542338143069923177667093132436169173789494247638114888545972773363130969669713785689765903 : Int) * ((455 * 2 ^ 455 : Nat) : Int) = (-1670000106367477717554564206316585521137577104222542338143069923177667093132436169173789494247638114888545972773363130969669713785689765903 : Int) * ((455 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G002082F00AtanDown * q11EdgeS004G002082F00AtanH0) - (((-q11EdgeS004G002082F00AtanDown) * q11EdgeS004G002082F00AtanP6) / (13 : Rat))) = q11EdgeS004G002082F00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((455 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (((455 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt60 : (-1670000106328977814255859428555028342015573357091074240531499728702341773765035892143565039737837185449216162596317373826111787395652487153 : Int) * ((455 * 2 ^ 455 : Nat) : Int) = (-1670000106328977814255859428555028342015573357091074240531499728702341773765035892143565039737837185449216162596317373826111787395652487153 : Int) * ((455 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G002082F00AtanDown * q11EdgeS004G002082F00AtanH0) + (((-q11EdgeS004G002082F00AtanDown) * q11EdgeS004G002082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G002082F00AtanUp - q11EdgeS004G002082F00AtanDown)) = q11EdgeS004G002082F00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_d987b5735bb747df : q11EdgeS004G002082F00AtanShifted.lo = N3.frac (829716975195140062921180657049206894772575166161048341763172392544495434245560698557677645348734418963687419764591823289574413436629200032045019562146593) (((43392181396484375 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G002082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_168aaba21c379d35 : q11EdgeS004G002082F00AtanShifted.hi = N3.frac (829716975198811699825264572031765094629637409076608383741348732663684136545535927385229040649528020910362200015540246413894972452545563095447015258948831) (((43392181396484375 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G002082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F00AtanShifted_exact : atanS q11EdgeS004G002082F00AtanReduced = q11EdgeS004G002082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G002082F00AtanReduced q11EdgeS004G002082F00AtanRatio q11EdgeS004G002082F00AtanIndex q11EdgeS004G002082F00AtanSeries q11EdgeS004G002082F00AtanShifted
    q11EdgeS004G002082F00AtanIndex_exact q11EdgeS004G002082F00AtanRatio_exact q11EdgeS004G002082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G002082F00AtanSeries.lo = N3.frac (-1670000106367477717554564206316585521137577104222542338143069923177667093132436169173789494247638114888545972773363130969669713785689765903) (((455 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_65dc0f8d4a510508
  have hBridge9 : q11EdgeS004G002082F00AtanSeries.hi = N3.frac (-1670000106328977814255859428555028342015573357091074240531499728702341773765035892143565039737837185449216162596317373826111787395652487153) (((455 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_2a99e0aa13a345a9
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((455 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt12 : (((43392181396484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt13 : ((244978663126864154172 : Int) * ((455 * 2 ^ 455 : Nat) : Int) + (-1670000106367477717554564206316585521137577104222542338143069923177667093132436169173789494247638114888545972773363130969669713785689765903 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 455 : Nat) : Int) : Int) = (829716975195140062921180657049206894772575166161048341763172392544495434245560698557677645348734418963687419764591823289574413436629200032045019562146593 : Int) * 1000000000000000000000 * ((455 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G002082F00AtanSeries.lo) = N3.frac (829716975195140062921180657049206894772575166161048341763172392544495434245560698557677645348734418963687419764591823289574413436629200032045019562146593) (((43392181396484375 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((455 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt17 : (((43392181396484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt18 : ((244978663126864154174 : Int) * ((455 * 2 ^ 455 : Nat) : Int) + (-1670000106328977814255859428555028342015573357091074240531499728702341773765035892143565039737837185449216162596317373826111787395652487153 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 455 : Nat) : Int) : Int) = (829716975198811699825264572031765094629637409076608383741348732663684136545535927385229040649528020910362200015540246413894972452545563095447015258948831 : Int) * 1000000000000000000000 * ((455 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G002082F00AtanSeries.hi) = N3.frac (829716975198811699825264572031765094629637409076608383741348732663684136545535927385229040649528020910362200015540246413894972452545563095447015258948831) (((43392181396484375 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G002082F00AtanShifted.lo = N3.frac (829716975195140062921180657049206894772575166161048341763172392544495434245560698557677645348734418963687419764591823289574413436629200032045019562146593) (((43392181396484375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_d987b5735bb747df
  have hBridge21 : q11EdgeS004G002082F00AtanShifted.hi = N3.frac (829716975198811699825264572031765094629637409076608383741348732663684136545535927385229040649528020910362200015540246413894972452545563095447015258948831) (((43392181396484375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_168aaba21c379d35
  have hInt22 : (((43392181396484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt23 : (((43392181396484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt24 : (829716975195140062921180657049206894772575166161048341763172392544495434245560698557677645348734418963687419764591823289574413436629200032045019562146593 : Int) * ((43392181396484375 * 2 ^ 455 : Nat) : Int) = (829716975195140062921180657049206894772575166161048341763172392544495434245560698557677645348734418963687419764591823289574413436629200032045019562146593 : Int) * ((43392181396484375 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G002082F00AtanSeries.lo) = q11EdgeS004G002082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((43392181396484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt27 : (((43392181396484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt28 : (829716975198811699825264572031765094629637409076608383741348732663684136545535927385229040649528020910362200015540246413894972452545563095447015258948831 : Int) * ((43392181396484375 * 2 ^ 455 : Nat) : Int) = (829716975198811699825264572031765094629637409076608383741348732663684136545535927385229040649528020910362200015540246413894972452545563095447015258948831 : Int) * ((43392181396484375 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G002082F00AtanSeries.hi) = q11EdgeS004G002082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G002082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_fbe02193e5675873 : q11EdgeS004G002082F00AtanPositive.lo = N3.frac (5511598908890564377553270615253008475822978282300887702732102879870527399545247020189970714605634780104480403782014671689193449141785726821311366426688289) (((43392181396484375 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G002082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2380e645e405d46b : q11EdgeS004G002082F00AtanPositive.hi = N3.frac (5511598908894236014477539565608766207857771380477009394071296481898452046512463340364396553027253336586886197709401230942063016173501107887628293992449247) (((43392181396484375 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G002082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F00AtanPositive_exact : atanP q11EdgeS004G002082F00AtanMagnitude = q11EdgeS004G002082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G002082F00AtanMagnitude q11EdgeS004G002082F00AtanReduced q11EdgeS004G002082F00AtanShifted q11EdgeS004G002082F00AtanPositive
    q11EdgeS004G002082F00AtanReduced_exact q11EdgeS004G002082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082F00AtanMagnitude = N3.frac (586261903726997469261) (122218864070000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt7 : (1 : Int) * 122218864070000000000 < (586261903726997469261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 464043039656997469260 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G002082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G002082F00AtanShifted.lo = N3.frac (829716975195140062921180657049206894772575166161048341763172392544495434245560698557677645348734418963687419764591823289574413436629200032045019562146593) (((43392181396484375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_d987b5735bb747df
  have hBridge24 : q11EdgeS004G002082F00AtanShifted.hi = N3.frac (829716975198811699825264572031765094629637409076608383741348732663684136545535927385229040649528020910362200015540246413894972452545563095447015258948831) (((43392181396484375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_168aaba21c379d35
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((43392181396484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt32 : (((43392181396484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt33 : ((157079632679489661923 : Int) * ((43392181396484375 * 2 ^ 455 : Nat) : Int) - (829716975198811699825264572031765094629637409076608383741348732663684136545535927385229040649528020910362200015540246413894972452545563095447015258948831 : Int) * 100000000000000000000) * (((43392181396484375 * 2 ^ 455 : Nat) : Int) : Int) = (5511598908890564377553270615253008475822978282300887702732102879870527399545247020189970714605634780104480403782014671689193449141785726821311366426688289 : Int) * 100000000000000000000 * ((43392181396484375 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G002082F00AtanShifted.hi) = N3.frac (5511598908890564377553270615253008475822978282300887702732102879870527399545247020189970714605634780104480403782014671689193449141785726821311366426688289) (((43392181396484375 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((43392181396484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt42 : (((43392181396484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt43 : ((314159265358979323847 : Int) * ((43392181396484375 * 2 ^ 455 : Nat) : Int) - (829716975195140062921180657049206894772575166161048341763172392544495434245560698557677645348734418963687419764591823289574413436629200032045019562146593 : Int) * 200000000000000000000) * (((43392181396484375 * 2 ^ 455 : Nat) : Int) : Int) = (5511598908894236014477539565608766207857771380477009394071296481898452046512463340364396553027253336586886197709401230942063016173501107887628293992449247 : Int) * 200000000000000000000 * ((43392181396484375 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G002082F00AtanShifted.lo) = N3.frac (5511598908894236014477539565608766207857771380477009394071296481898452046512463340364396553027253336586886197709401230942063016173501107887628293992449247) (((43392181396484375 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G002082F00AtanPositive.lo = N3.frac (5511598908890564377553270615253008475822978282300887702732102879870527399545247020189970714605634780104480403782014671689193449141785726821311366426688289) (((43392181396484375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_fbe02193e5675873
  have hBridge46 : q11EdgeS004G002082F00AtanPositive.hi = N3.frac (5511598908894236014477539565608766207857771380477009394071296481898452046512463340364396553027253336586886197709401230942063016173501107887628293992449247) (((43392181396484375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_2380e645e405d46b
  have hInt47 : (((43392181396484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt48 : (((43392181396484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt49 : (5511598908890564377553270615253008475822978282300887702732102879870527399545247020189970714605634780104480403782014671689193449141785726821311366426688289 : Int) * ((43392181396484375 * 2 ^ 455 : Nat) : Int) = (5511598908890564377553270615253008475822978282300887702732102879870527399545247020189970714605634780104480403782014671689193449141785726821311366426688289 : Int) * ((43392181396484375 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G002082F00AtanShifted.hi) = q11EdgeS004G002082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((43392181396484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt52 : (((43392181396484375 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt53 : (5511598908894236014477539565608766207857771380477009394071296481898452046512463340364396553027253336586886197709401230942063016173501107887628293992449247 : Int) * ((43392181396484375 * 2 ^ 455 : Nat) : Int) = (5511598908894236014477539565608766207857771380477009394071296481898452046512463340364396553027253336586886197709401230942063016173501107887628293992449247 : Int) * ((43392181396484375 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G002082F00AtanShifted.lo) = q11EdgeS004G002082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G002082F00AtanValue_exact : atanI q11EdgeS004G002082F00AtanArgument = q11EdgeS004G002082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G002082F00AtanArgument q11EdgeS004G002082F00AtanMagnitude q11EdgeS004G002082F00AtanPositive q11EdgeS004G002082F00AtanValue
    q11EdgeS004G002082F00AtanMagnitude_exact q11EdgeS004G002082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082F00AtanArgument = N3.frac (586261903726997469261) (122218864070000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt7 : (0 : Int) * 122218864070000000000 ≤ (586261903726997469261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 586261903726997469261 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G002082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G002082F00AtanPositive.lo = N3.frac (5511598908890564377553270615253008475822978282300887702732102879870527399545247020189970714605634780104480403782014671689193449141785726821311366426688289) (((43392181396484375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_fbe02193e5675873
  have hBridge10 : q11EdgeS004G002082F00AtanPositive.hi = N3.frac (5511598908894236014477539565608766207857771380477009394071296481898452046512463340364396553027253336586886197709401230942063016173501107887628293992449247) (((43392181396484375 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_2380e645e405d46b
  have hInt11 : 0 < ((43392181396484375 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt12 : (1501128676744 : Int) * ((43392181396484375 * 2 ^ 455 : Nat) : Int) ≤ (5511598908890564377553270615253008475822978282300887702732102879870527399545247020189970714605634780104480403782014671689193449141785726821311366426688289 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2320769123523333956204356225656491036372626231871068146728664746431330957916751799142263409134771411010910227634270564657062164701786786738837207346315264 rfl
  have hInt13 : (5511598908890564377553270615253008475822978282300887702732102879870527399545247020189970714605634780104480403782014671689193449141785726821311366426688289 : Int) * 1099511627776 < ((1501128676744 : Int)+1) * ((43392181396484375 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1716237951116572479341814826455838835830826149876120786719553522943557666248239108003939326152855814698891375525533035925924209089957213261162792653684735 rfl
  have hBridge14 : (rdn q11EdgeS004G002082F00AtanPositive.lo) = N3.frac (1501128676744) 1099511627776 := root129_rdn_cert (1501128676744 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((43392181396484375 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt16 : ((1501128676746 : Int)-1) * ((43392181396484375 * 2 ^ 455 : Nat) : Int) < (5511598908894236014477539565608766207857771380477009394071296481898452046512463340364396553027253336586886197709401230942063016173501107887628293992449247 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2320769540088847165132303417017541207166911429142877926208609671050600236247502741143442300384535370975520334180959010127799044672298419671753422035484671 rfl
  have hInt17 : (5511598908894236014477539565608766207857771380477009394071296481898452046512463340364396553027253336586886197709401230942063016173501107887628293992449247 : Int) * 1099511627776 ≤ (1501128676746 : Int) * ((43392181396484375 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1716237534551059270413867635094788665036540952604311007239608598324288387917488166002760434903091854734281268978844590455187329119445580328246577964515328 rfl
  have hBridge18 : (rup q11EdgeS004G002082F00AtanPositive.hi) = N3.frac (1501128676746) 1099511627776 := root129_rup_cert (1501128676746 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G002082F00AtanValue.lo = N3.frac (187641084593) (137438953472) := rfl
  have hBridge20 : q11EdgeS004G002082F00AtanValue.hi = N3.frac (750564338373) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1501128676744 : Int) * 137438953472 = (187641084593 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G002082F00AtanPositive.lo) = q11EdgeS004G002082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1501128676746 : Int) * 549755813888 = (750564338373 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G002082F00AtanPositive.hi) = q11EdgeS004G002082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G002082F00 : EV := ⟨⟨((117548397613 : Rat) / 137438953472), ((940387180909 : Rat) / 1099511627776)⟩, ⟨((565111006455 : Rat) / 549755813888), ((1130222012911 : Rat) / 1099511627776)⟩, ⟨((187641084593 : Rat) / 137438953472), ((750564338373 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G002082F00AtU_exact : edge q11EdgeS004G002082F00U q11EdgeS004G002082Y = q11EdgeS004G002082F00 := by
  refine q11Edge082_exact q11EdgeS004G002082F00U q11EdgeS004G002082Y q11EdgeS004G002082F00LogArgument q11EdgeS004G002082F00AtanArgument q11EdgeS004G002082F00LogValue q11EdgeS004G002082F00AtanValue q11EdgeS004G002082F00
    q11EdgeS004G002082F00LogArgument_exact q11EdgeS004G002082F00AtanArgument_exact q11EdgeS004G002082F00LogValue_exact q11EdgeS004G002082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082F00U = N3.frac (586261903726997469261) (214242149019432445000) := rfl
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
  have hInt18 : (0 : Int) * 214242149019432445000 ≤ (586261903726997469261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 586261903726997469261 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G002082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42848429803886489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42848429803886488 rfl
  have hInt22 : (0 : Int) * 42848429803886489 ≤ (24443772814000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24443772814000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G002082F00LogValue.lo = N3.frac (565111006455) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G002082F00LogValue.hi = N3.frac (1130222012911) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (565111006455 : Int) * (549755813888 : Int) = (565111006455 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F00LogValue.lo) = N3.frac (565111006455) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1130222012911 : Int) * (1099511627776 : Int) = (1130222012911 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F00LogValue.hi) = N3.frac (1130222012911) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G002082F00AtanValue.lo = N3.frac (187641084593) (137438953472) := rfl
  have hBridge37 : q11EdgeS004G002082F00AtanValue.hi = N3.frac (750564338373) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((565111006455 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (15355192567 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F00LogValue.lo) - (1 : Rat)) = N3.frac (15355192567) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (117780867003292264928808796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (586261903726997469261 : Int) * (15355192567 : Int) * (117780867003292264928808796160000 : Int) = (9002164426424061137224318182987 : Int) * 214242149019432445000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F00LogValue.lo) - (1 : Rat))) = N3.frac (9002164426424061137224318182987) (117780867003292264928808796160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (46008151173161040987815936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (24443772814000000 : Int) * (187641084593 : Int) * (46008151173161040987815936 : Int) = (35833250330967559802359375 : Int) * 42848429803886489 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS004G002082Y * q11EdgeS004G002082F00AtanValue.lo) = N3.frac (35833250330967559802359375) (46008151173161040987815936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (117780867003292264928808796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (46008151173161040987815936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (117780867003292264928808796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((9002164426424061137224318182987 : Int) * 46008151173161040987815936 + (35833250330967559802359375 : Int) * 117780867003292264928808796160000) * (117780867003292264928808796160000 : Int) = (100735285273701014231264318182987 : Int) * 117780867003292264928808796160000 * 46008151173161040987815936 := rfl
  have hBridge57 : ((q11EdgeS004G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082F00AtanValue.lo)) = N3.frac (100735285273701014231264318182987) (117780867003292264928808796160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1130222012911 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (30710385135 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F00LogValue.hi) - (1 : Rat)) = N3.frac (30710385135) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (47112346801316905971523518464000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (586261903726997469261 : Int) * (30710385135 : Int) * (47112346801316905971523518464000 : Int) = (3600865770686876835635126767047 : Int) * 214242149019432445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F00LogValue.hi) - (1 : Rat))) = N3.frac (3600865770686876835635126767047) (47112346801316905971523518464000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (184032604692644163951263744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (24443772814000000 : Int) * (750564338373 : Int) * (184032604692644163951263744 : Int) = (143333001324061206184546875 : Int) * 42848429803886489 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G002082Y * q11EdgeS004G002082F00AtanValue.hi) = N3.frac (143333001324061206184546875) (184032604692644163951263744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (47112346801316905971523518464000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (184032604692644163951263744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (47112346801316905971523518464000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3600865770686876835635126767047 : Int) * 184032604692644163951263744 + (143333001324061206184546875 : Int) * 47112346801316905971523518464000) * (47112346801316905971523518464000 : Int) = (40294114109646545618879126767047 : Int) * 47112346801316905971523518464000 * 184032604692644163951263744 := rfl
  have hBridge77 : ((q11EdgeS004G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082F00AtanValue.hi)) = N3.frac (40294114109646545618879126767047) (47112346801316905971523518464000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (117780867003292264928808796160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (940387180904 : Int) * 117780867003292264928808796160000 ≤ (100735285273701014231264318182987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111756338167959720142450471206912 rfl
  have hInt80 : (100735285273701014231264318182987 : Int) * 1099511627776 < ((940387180904 : Int)+1) * 117780867003292264928808796160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6024528835332544786358324953087 rfl
  have hBridge81 : (rdn ((q11EdgeS004G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082F00AtanValue.lo))) = N3.frac (940387180904) 1099511627776 := root129_rdn_cert (940387180904 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (47112346801316905971523518464000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((940387180909 : Int)-1) * 47112346801316905971523518464000 < (40294114109646545618879126767047 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38925928947317534043053041385471 rfl
  have hInt84 : (40294114109646545618879126767047 : Int) * 1099511627776 ≤ (940387180909 : Int) * 47112346801316905971523518464000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8186417853999371928470477078528 rfl
  have hBridge85 : (rup ((q11EdgeS004G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082F00AtanValue.hi))) = N3.frac (940387180909) 1099511627776 := root129_rup_cert (940387180909 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G002082F00.g.lo = N3.frac (117548397613) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (940387180904 : Int) * 137438953472 = (117548397613 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082F00AtanValue.lo))) = q11EdgeS004G002082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G002082F00.g.hi = N3.frac (940387180909) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (940387180909 : Int) * 1099511627776 = (940387180909 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G002082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082F00AtanValue.hi))) = q11EdgeS004G002082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G002082F00.l.lo = N3.frac (565111006455) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (565111006455 : Int) * 549755813888 = (565111006455 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F00LogValue.lo) = q11EdgeS004G002082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G002082F00.l.hi = N3.frac (1130222012911) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1130222012911 : Int) * 1099511627776 = (1130222012911 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F00LogValue.hi) = q11EdgeS004G002082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G002082F00.a.lo = N3.frac (187641084593) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (187641084593 : Int) * 137438953472 = (187641084593 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS004G002082F00AtanValue.lo = q11EdgeS004G002082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G002082F00.a.hi = N3.frac (750564338373) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (750564338373 : Int) * 549755813888 = (750564338373 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G002082F00AtanValue.hi = q11EdgeS004G002082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G002082F00_exact : edge (q11EdgeS004G002082X + frequencyEdge 0) q11EdgeS004G002082Y = q11EdgeS004G002082F00 := by
  rw [q11EdgeS004G002082F00U_exact]
  exact q11EdgeS004G002082F00AtU_exact

end Li2Lean.P0.Q11Data
end
