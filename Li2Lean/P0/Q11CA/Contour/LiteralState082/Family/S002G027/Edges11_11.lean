/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G027.Coordinates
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
def q11EdgeS002G027082F02U : Rat := ((24612235970092742726989 : Rat) / 5034145872028573805000)
def q11EdgeS002G027082F02LogArgument : Rat := ((606657481285052272116320212402069356189006121 : Rat) / 25342624660862329788976982382332178025000000)
def q11EdgeS002G027082F02AtanArgument : Rat := ((24612235970092742726989 : Rat) / 946214477550000000000)
theorem q11EdgeS002G027082F02U_exact : q11EdgeS002G027082X + frequencyEdge 2 = q11EdgeS002G027082F02U := by
  have hBridge1 : q11EdgeS002G027082X = N3.frac (12026871290021308214489) (5034145872028573805000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026871290021308214489 : Int) * 2 + (5 : Int) * 5034145872028573805000) * (5034145872028573805000 : Int) = (24612235970092742726989 : Int) * 5034145872028573805000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G027082X + frequencyEdge 2) = N3.frac (24612235970092742726989) (5034145872028573805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G027082F02U = N3.frac (24612235970092742726989) (5034145872028573805000) := rfl
  have hInt9 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24612235970092742726989 : Int) * 5034145872028573805000 = (24612235970092742726989 : Int) * 5034145872028573805000 := rfl
  have hBridge12 : (q11EdgeS002G027082X + frequencyEdge 2) = q11EdgeS002G027082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G027082F02LogArgument_exact : q11EdgeS002G027082F02U ^ 2 + q11EdgeS002G027082Y ^ 2 = q11EdgeS002G027082F02LogArgument := by
  have hBridge1 : q11EdgeS002G027082F02U = N3.frac (24612235970092742726989) (5034145872028573805000) := rfl
  have hInt2 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24612235970092742726989 : Int) * (24612235970092742726989 : Int) * (25342624660862329788976982382332178025000000 : Int) = (605762159447527052662317712402069356189006121 : Int) * 5034145872028573805000 * 5034145872028573805000 := rfl
  have hBridge6 : (q11EdgeS002G027082F02U * q11EdgeS002G027082F02U) = N3.frac (605762159447527052662317712402069356189006121) (25342624660862329788976982382332178025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F02U ^ 2) = (q11EdgeS002G027082F02U * q11EdgeS002G027082F02U) := pow_two q11EdgeS002G027082F02U
  have hBridge8 : (q11EdgeS002G027082F02U ^ 2) = N3.frac (605762159447527052662317712402069356189006121) (25342624660862329788976982382332178025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082Y = N3.frac (189242895510000000) (1006829174405714761) := rfl
  have hInt10 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1013704986434493191559079295293287121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (189242895510000000 : Int) * (189242895510000000 : Int) * (1013704986434493191559079295293287121 : Int) = (35812873501008778160100000000000000 : Int) * 1006829174405714761 * 1006829174405714761 := rfl
  have hBridge14 : (q11EdgeS002G027082Y * q11EdgeS002G027082Y) = N3.frac (35812873501008778160100000000000000) (1013704986434493191559079295293287121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G027082Y ^ 2) = (q11EdgeS002G027082Y * q11EdgeS002G027082Y) := pow_two q11EdgeS002G027082Y
  have hBridge16 : (q11EdgeS002G027082Y ^ 2) = N3.frac (35812873501008778160100000000000000) (1013704986434493191559079295293287121) := hBridge15.trans hBridge14
  have hInt17 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1013704986434493191559079295293287121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((605762159447527052662317712402069356189006121 : Int) * 1013704986434493191559079295293287121 + (35812873501008778160100000000000000 : Int) * 25342624660862329788976982382332178025000000) * (25342624660862329788976982382332178025000000 : Int) = (606657481285052272116320212402069356189006121 : Int) * 25342624660862329788976982382332178025000000 * 1013704986434493191559079295293287121 := rfl
  have hBridge21 : ((q11EdgeS002G027082F02U ^ 2) + (q11EdgeS002G027082Y ^ 2)) = N3.frac (606657481285052272116320212402069356189006121) (25342624660862329788976982382332178025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G027082F02LogArgument = N3.frac (606657481285052272116320212402069356189006121) (25342624660862329788976982382332178025000000) := rfl
  have hInt23 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (606657481285052272116320212402069356189006121 : Int) * 25342624660862329788976982382332178025000000 = (606657481285052272116320212402069356189006121 : Int) * 25342624660862329788976982382332178025000000 := rfl
  have hBridge26 : ((q11EdgeS002G027082F02U ^ 2) + (q11EdgeS002G027082Y ^ 2)) = q11EdgeS002G027082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G027082F02AtanArgument_exact : q11EdgeS002G027082F02U / q11EdgeS002G027082Y = q11EdgeS002G027082F02AtanArgument := by
  have hBridge1 : q11EdgeS002G027082F02U = N3.frac (24612235970092742726989) (5034145872028573805000) := rfl
  have hBridge2 : q11EdgeS002G027082Y = N3.frac (189242895510000000) (1006829174405714761) := rfl
  have hInt3 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (189242895510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24612235970092742726989 : Int) * 1006829174405714761 * (946214477550000000000 : Int) = (24612235970092742726989 : Int) * 5034145872028573805000 * (189242895510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G027082F02U / q11EdgeS002G027082Y) = N3.frac (24612235970092742726989) (946214477550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G027082F02AtanArgument = N3.frac (24612235970092742726989) (946214477550000000000) := rfl
  have hInt10 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24612235970092742726989 : Int) * 946214477550000000000 = (24612235970092742726989 : Int) * 946214477550000000000 := rfl
  have hBridge13 : (q11EdgeS002G027082F02U / q11EdgeS002G027082Y) = q11EdgeS002G027082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G027082F02LogK : Int := 5
def q11EdgeS002G027082F02LogDown : Rat := ((822511188753 : Rat) / 1099511627776)
def q11EdgeS002G027082F02LogUp : Rat := ((411255594377 : Rat) / 549755813888)
def q11EdgeS002G027082F02LogY : Rat := ((-277000439023 : Rat) / 1922022816529)
theorem q11EdgeS002G027082F02LogK_exact : logRed q11EdgeS002G027082F02LogArgument = q11EdgeS002G027082F02LogK := by
  have hBridge1 : q11EdgeS002G027082F02LogArgument = N3.frac (606657481285052272116320212402069356189006121) (25342624660862329788976982382332178025000000) := rfl
  have hInt2 : (25342624660862329788976982382332178025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9558753373296889397674515515957774787319719 : Int) * 606657481285052272116320212402069356189006121 + (228819600308596055146670764281485767251989203 : Int) * 25342624660862329788976982382332178025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G027082F02LogArgument.num = (606657481285052272116320212402069356189006121 : Int) ∧ q11EdgeS002G027082F02LogArgument.den = (25342624660862329788976982382332178025000000 : Nat) := N3.canonical hInt2 (-9558753373296889397674515515957774787319719) (228819600308596055146670764281485767251989203) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 606657481285052272116320212402069356189006121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (606657481285052272116320212402069356189006121 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 606657481285052272116320212402069356189006121 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25342624660862329788976982382332178025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25342624660862329788976982382332178025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25342624660862329788976982382332178025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (405481994573797276623631718117314848400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (606657481285052272116320212402069356189006121 : Int) * 1 * (405481994573797276623631718117314848400000000 : Int) = (606657481285052272116320212402069356189006121 : Int) * 25342624660862329788976982382332178025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G027082F02LogArgument / pow2z (4 : Int)) = N3.frac (606657481285052272116320212402069356189006121) (405481994573797276623631718117314848400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (405481994573797276623631718117314848400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 405481994573797276623631718117314848399999999 rfl
  have hInt41 : (4 : Int) * 405481994573797276623631718117314848400000000 < (606657481285052272116320212402069356189006121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198044465559967709854433764736948674967018362 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G027082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G027082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G027082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 606657481285052272116320212402069356189006121 : Int) - (Nat.log2 25342624660862329788976982382332178025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G027082F02LogArgument (4) he hBridge42
theorem q11EdgeS002G027082F02LogDown_exact : rdn (q11EdgeS002G027082F02LogArgument / pow2z q11EdgeS002G027082F02LogK) = q11EdgeS002G027082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G027082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G027082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G027082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082F02LogArgument = N3.frac (606657481285052272116320212402069356189006121) (25342624660862329788976982382332178025000000) := rfl
  have hInt10 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (810963989147594553247263436234629696800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (606657481285052272116320212402069356189006121 : Int) * 1 * (810963989147594553247263436234629696800000000 : Int) = (606657481285052272116320212402069356189006121 : Int) * 25342624660862329788976982382332178025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082F02LogArgument / pow2z q11EdgeS002G027082F02LogK) = N3.frac (606657481285052272116320212402069356189006121) (810963989147594553247263436234629696800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (810963989147594553247263436234629696800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (822511188753 : Int) * 810963989147594553247263436234629696800000000 ≤ (606657481285052272116320212402069356189006121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 553092809987927871952454674498499925937616896 rfl
  have hInt18 : (606657481285052272116320212402069356189006121 : Int) * 1099511627776 < ((822511188753 : Int)+1) * 810963989147594553247263436234629696800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 257871179159666681294808761736129770862383103 rfl
  have hBridge19 : (rdn (q11EdgeS002G027082F02LogArgument / pow2z q11EdgeS002G027082F02LogK)) = N3.frac (822511188753) 1099511627776 := root129_rdn_cert (822511188753 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G027082F02LogDown = N3.frac (822511188753) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (822511188753 : Int) * 1099511627776 = (822511188753 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G027082F02LogArgument / pow2z q11EdgeS002G027082F02LogK)) = q11EdgeS002G027082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G027082F02LogUp_exact : rup (q11EdgeS002G027082F02LogArgument / pow2z q11EdgeS002G027082F02LogK) = q11EdgeS002G027082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G027082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G027082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G027082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082F02LogArgument = N3.frac (606657481285052272116320212402069356189006121) (25342624660862329788976982382332178025000000) := rfl
  have hInt10 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (810963989147594553247263436234629696800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (606657481285052272116320212402069356189006121 : Int) * 1 * (810963989147594553247263436234629696800000000 : Int) = (606657481285052272116320212402069356189006121 : Int) * 25342624660862329788976982382332178025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082F02LogArgument / pow2z q11EdgeS002G027082F02LogK) = N3.frac (606657481285052272116320212402069356189006121) (810963989147594553247263436234629696800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (810963989147594553247263436234629696800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((822511188754 : Int)-1) * 810963989147594553247263436234629696800000000 < (606657481285052272116320212402069356189006121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 553092809987927871952454674498499925937616895 rfl
  have hInt18 : (606657481285052272116320212402069356189006121 : Int) * 1099511627776 ≤ (822511188754 : Int) * 810963989147594553247263436234629696800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 257871179159666681294808761736129770862383104 rfl
  have hBridge19 : (rup (q11EdgeS002G027082F02LogArgument / pow2z q11EdgeS002G027082F02LogK)) = N3.frac (822511188754) 1099511627776 := root129_rup_cert (822511188754 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G027082F02LogUp = N3.frac (411255594377) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (822511188754 : Int) * 549755813888 = (411255594377 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G027082F02LogArgument / pow2z q11EdgeS002G027082F02LogK)) = q11EdgeS002G027082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G027082F02LogY_exact : logCoordinate q11EdgeS002G027082F02LogDown = q11EdgeS002G027082F02LogY := by
  have hBridge1 : q11EdgeS002G027082F02LogDown = N3.frac (822511188753) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((822511188753 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-277000439023 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G027082F02LogDown - (1 : Rat)) = N3.frac (-277000439023) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((822511188753 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1922022816529 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G027082F02LogDown + (1 : Rat)) = N3.frac (1922022816529) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1922022816529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1922022816529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-277000439023 : Int) * 1099511627776 * (1922022816529 : Int) = (-277000439023 : Int) * 1099511627776 * (1922022816529 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G027082F02LogDown - (1 : Rat)) / (q11EdgeS002G027082F02LogDown + (1 : Rat))) = N3.frac (-277000439023) (1922022816529) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G027082F02LogDown = ((q11EdgeS002G027082F02LogDown - (1 : Rat)) / (q11EdgeS002G027082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G027082F02LogDown = N3.frac (-277000439023) (1922022816529) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G027082F02LogY = N3.frac (-277000439023) (1922022816529) := rfl
  have hInt23 : (1922022816529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1922022816529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-277000439023 : Int) * 1922022816529 = (-277000439023 : Int) * 1922022816529 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G027082F02LogDown = q11EdgeS002G027082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G027082F02LogH0 : Rat := ((31176842695202220761235853523147467541673725877602879584845560611296139649607756859944028743012354119619200533310181760629404 : Rat) / 30959782639048843705203676411934891357270944734474468390030340861388902534561768887628522564257446381884713512192302572084045)
def q11EdgeS002G027082F02LogH1 : Rat := ((2828909123136149919992331449527428137511415913501399969338341031791824731615740249234411221143132271 : Rat) / 8380710235591123770012157420340377393934853950086427930432701621018557175508916904932643793871043245)
def q11EdgeS002G027082F02LogH2 : Rat := ((460568137039237622911868440313743672837725132085763739016729061747357092064 : Rat) / 2268630399373490283950687571286488975451275013678136948489677074862448594445)
def q11EdgeS002G027082F02LogH3 : Rat := ((124840017032666095124331576295491792791984781636205 : Rat) / 859754989970478226892408469409758919600956822920703)
def q11EdgeS002G027082F02LogH4 : Rat := ((3756950178982652965676092 : Rat) / 33247545365322629960470569)
def q11EdgeS002G027082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G027082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G027082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G027082F02LogP1 : Rat := ((76729243218934741194529 : Rat) / 3694171707258069995607841)
def q11EdgeS002G027082F02LogP2 : Rat := ((5887376764950442964446672725009393501819531841 : Rat) / 13646904602706003601466801101742205073031060681281)
def q11EdgeS002G027082F02LogP3 : Rat := ((451733963719387729525777735024167152076274388185620903866039890497889 : Rat) / 50414008874966450754459723806366421676695000303958598855326157219165524321)
def q11EdgeS002G027082F02LogP4 : Rat := ((34661205172478343345684580065331909162281093262813792787214967177163906998007563120412849281 : Rat) / 186238005235358306000270164896452830976330087779698398454060036022634603900198153442947639863800961)
def q11EdgeS002G027082F02LogP5 : Rat := ((2659528041940489702735481154679374590756472726276591450642225956192114718239544269667386785028376499658562378783649 : Rat) / 687995169756640971226748364709664252383798771877210408667340908030864500768039308613967168094609919597438078048717834935201)
def q11EdgeS002G027082F02LogP6 : Rat := ((204063573977629109502022079191515399555719177245222480794245188032601206584058079588724934465514851498928620300367643481129569832313456321 : Rat) / 2541572290845196061700167049160287449563855911067990685757376817446652798301556410182833006947176809565963136511288228396784292775455844898842511041)
theorem q11EdgeS002G027082F02LogH6_exact : hsum (q11EdgeS002G027082F02LogY ^ 2) 6 0 = q11EdgeS002G027082F02LogH6 := by
  have hBridge1 : q11EdgeS002G027082F02LogY = N3.frac (-277000439023) (1922022816529) := rfl
  have hInt2 : (1922022816529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922022816529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3694171707258069995607841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277000439023 : Int) * (-277000439023 : Int) * (3694171707258069995607841 : Int) = (76729243218934741194529 : Int) * 1922022816529 * 1922022816529 := rfl
  have hBridge6 : (q11EdgeS002G027082F02LogY * q11EdgeS002G027082F02LogY) = N3.frac (76729243218934741194529) (3694171707258069995607841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F02LogY ^ 2) = (q11EdgeS002G027082F02LogY * q11EdgeS002G027082F02LogY) := pow_two q11EdgeS002G027082F02LogY
  have hBridge8 : (q11EdgeS002G027082F02LogY ^ 2) = N3.frac (76729243218934741194529) (3694171707258069995607841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G027082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G027082F02LogH5_exact : hsum (q11EdgeS002G027082F02LogY ^ 2) 5 1 = q11EdgeS002G027082F02LogH5 := by
  have hBridge1 : q11EdgeS002G027082F02LogY = N3.frac (-277000439023) (1922022816529) := rfl
  have hInt2 : (1922022816529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922022816529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3694171707258069995607841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277000439023 : Int) * (-277000439023 : Int) * (3694171707258069995607841 : Int) = (76729243218934741194529 : Int) * 1922022816529 * 1922022816529 := rfl
  have hBridge6 : (q11EdgeS002G027082F02LogY * q11EdgeS002G027082F02LogY) = N3.frac (76729243218934741194529) (3694171707258069995607841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F02LogY ^ 2) = (q11EdgeS002G027082F02LogY * q11EdgeS002G027082F02LogY) := pow_two q11EdgeS002G027082F02LogY
  have hBridge8 : (q11EdgeS002G027082F02LogY ^ 2) = N3.frac (76729243218934741194529) (3694171707258069995607841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3694171707258069995607841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76729243218934741194529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3694171707258069995607841 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G027082F02LogY ^ 2) * q11EdgeS002G027082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G027082F02LogY ^ 2) * q11EdgeS002G027082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G027082F02LogY ^ 2) * q11EdgeS002G027082F02LogH6)) = q11EdgeS002G027082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082F02LogY ^ 2) 5 0 q11EdgeS002G027082F02LogH6 q11EdgeS002G027082F02LogH5 q11EdgeS002G027082F02LogH6_exact hBridge32
theorem q11EdgeS002G027082F02LogH4_exact : hsum (q11EdgeS002G027082F02LogY ^ 2) 4 2 = q11EdgeS002G027082F02LogH4 := by
  have hBridge1 : q11EdgeS002G027082F02LogY = N3.frac (-277000439023) (1922022816529) := rfl
  have hInt2 : (1922022816529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922022816529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3694171707258069995607841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277000439023 : Int) * (-277000439023 : Int) * (3694171707258069995607841 : Int) = (76729243218934741194529 : Int) * 1922022816529 * 1922022816529 := rfl
  have hBridge6 : (q11EdgeS002G027082F02LogY * q11EdgeS002G027082F02LogY) = N3.frac (76729243218934741194529) (3694171707258069995607841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F02LogY ^ 2) = (q11EdgeS002G027082F02LogY * q11EdgeS002G027082F02LogY) := pow_two q11EdgeS002G027082F02LogY
  have hBridge8 : (q11EdgeS002G027082F02LogY ^ 2) = N3.frac (76729243218934741194529) (3694171707258069995607841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082F02LogH4 = N3.frac (3756950178982652965676092) (33247545365322629960470569) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3694171707258069995607841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3694171707258069995607841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76729243218934741194529 : Int) * (1 : Int) * (3694171707258069995607841 : Int) = (6975385747175885563139 : Int) * 3694171707258069995607841 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G027082F02LogY ^ 2) * q11EdgeS002G027082F02LogH5) = N3.frac (6975385747175885563139) (3694171707258069995607841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3694171707258069995607841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33247545365322629960470569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3694171707258069995607841 + (6975385747175885563139 : Int) * 9) * (33247545365322629960470569 : Int) = (3756950178982652965676092 : Int) * 9 * 3694171707258069995607841 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G027082F02LogY ^ 2) * q11EdgeS002G027082F02LogH5)) = N3.frac (3756950178982652965676092) (33247545365322629960470569) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33247545365322629960470569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33247545365322629960470569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3756950178982652965676092 : Int) * 33247545365322629960470569 = (3756950178982652965676092 : Int) * 33247545365322629960470569 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G027082F02LogY ^ 2) * q11EdgeS002G027082F02LogH5)) = q11EdgeS002G027082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082F02LogY ^ 2) 4 1 q11EdgeS002G027082F02LogH5 q11EdgeS002G027082F02LogH4 q11EdgeS002G027082F02LogH5_exact hBridge32
theorem q11EdgeS002G027082F02LogH3_exact : hsum (q11EdgeS002G027082F02LogY ^ 2) 3 3 = q11EdgeS002G027082F02LogH3 := by
  have hBridge1 : q11EdgeS002G027082F02LogY = N3.frac (-277000439023) (1922022816529) := rfl
  have hInt2 : (1922022816529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922022816529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3694171707258069995607841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277000439023 : Int) * (-277000439023 : Int) * (3694171707258069995607841 : Int) = (76729243218934741194529 : Int) * 1922022816529 * 1922022816529 := rfl
  have hBridge6 : (q11EdgeS002G027082F02LogY * q11EdgeS002G027082F02LogY) = N3.frac (76729243218934741194529) (3694171707258069995607841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F02LogY ^ 2) = (q11EdgeS002G027082F02LogY * q11EdgeS002G027082F02LogY) := pow_two q11EdgeS002G027082F02LogY
  have hBridge8 : (q11EdgeS002G027082F02LogY ^ 2) = N3.frac (76729243218934741194529) (3694171707258069995607841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082F02LogH3 = N3.frac (124840017032666095124331576295491792791984781636205) (859754989970478226892408469409758919600956822920703) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082F02LogH4 = N3.frac (3756950178982652965676092) (33247545365322629960470569) := rfl
  have hInt19 : (3694171707258069995607841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33247545365322629960470569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (122822141424354032413201209915679845657279546131529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76729243218934741194529 : Int) * (3756950178982652965676092 : Int) * (122822141424354032413201209915679845657279546131529 : Int) = (288267944044580387304338054258849590672176500668 : Int) * 3694171707258069995607841 * 33247545365322629960470569 := rfl
  have hBridge23 : ((q11EdgeS002G027082F02LogY ^ 2) * q11EdgeS002G027082F02LogH4) = N3.frac (288267944044580387304338054258849590672176500668) (122822141424354032413201209915679845657279546131529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (122822141424354032413201209915679845657279546131529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (859754989970478226892408469409758919600956822920703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 122822141424354032413201209915679845657279546131529 + (288267944044580387304338054258849590672176500668 : Int) * 7) * (859754989970478226892408469409758919600956822920703 : Int) = (124840017032666095124331576295491792791984781636205 : Int) * 7 * 122822141424354032413201209915679845657279546131529 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G027082F02LogY ^ 2) * q11EdgeS002G027082F02LogH4)) = N3.frac (124840017032666095124331576295491792791984781636205) (859754989970478226892408469409758919600956822920703) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (859754989970478226892408469409758919600956822920703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (859754989970478226892408469409758919600956822920703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (124840017032666095124331576295491792791984781636205 : Int) * 859754989970478226892408469409758919600956822920703 = (124840017032666095124331576295491792791984781636205 : Int) * 859754989970478226892408469409758919600956822920703 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G027082F02LogY ^ 2) * q11EdgeS002G027082F02LogH4)) = q11EdgeS002G027082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082F02LogY ^ 2) 3 2 q11EdgeS002G027082F02LogH4 q11EdgeS002G027082F02LogH3 q11EdgeS002G027082F02LogH4_exact hBridge32
theorem q11EdgeS002G027082F02LogH2_exact : hsum (q11EdgeS002G027082F02LogY ^ 2) 2 4 = q11EdgeS002G027082F02LogH2 := by
  have hBridge1 : q11EdgeS002G027082F02LogY = N3.frac (-277000439023) (1922022816529) := rfl
  have hInt2 : (1922022816529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922022816529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3694171707258069995607841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277000439023 : Int) * (-277000439023 : Int) * (3694171707258069995607841 : Int) = (76729243218934741194529 : Int) * 1922022816529 * 1922022816529 := rfl
  have hBridge6 : (q11EdgeS002G027082F02LogY * q11EdgeS002G027082F02LogY) = N3.frac (76729243218934741194529) (3694171707258069995607841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F02LogY ^ 2) = (q11EdgeS002G027082F02LogY * q11EdgeS002G027082F02LogY) := pow_two q11EdgeS002G027082F02LogY
  have hBridge8 : (q11EdgeS002G027082F02LogY ^ 2) = N3.frac (76729243218934741194529) (3694171707258069995607841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082F02LogH2 = N3.frac (460568137039237622911868440313743672837725132085763739016729061747357092064) (2268630399373490283950687571286488975451275013678136948489677074862448594445) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082F02LogH3 = N3.frac (124840017032666095124331576295491792791984781636205) (859754989970478226892408469409758919600956822920703) := rfl
  have hInt19 : (3694171707258069995607841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (859754989970478226892408469409758919600956822920703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (453726079874698056790137514257297795090255002735627389697935414972489718889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76729243218934741194529 : Int) * (124840017032666095124331576295491792791984781636205 : Int) * (453726079874698056790137514257297795090255002735627389697935414972489718889 : Int) = (1368411432907913224346185211289175549494025870027269863758729354973474635 : Int) * 3694171707258069995607841 * 859754989970478226892408469409758919600956822920703 := rfl
  have hBridge23 : ((q11EdgeS002G027082F02LogY ^ 2) * q11EdgeS002G027082F02LogH3) = N3.frac (1368411432907913224346185211289175549494025870027269863758729354973474635) (453726079874698056790137514257297795090255002735627389697935414972489718889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (453726079874698056790137514257297795090255002735627389697935414972489718889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2268630399373490283950687571286488975451275013678136948489677074862448594445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 453726079874698056790137514257297795090255002735627389697935414972489718889 + (1368411432907913224346185211289175549494025870027269863758729354973474635 : Int) * 5) * (2268630399373490283950687571286488975451275013678136948489677074862448594445 : Int) = (460568137039237622911868440313743672837725132085763739016729061747357092064 : Int) * 5 * 453726079874698056790137514257297795090255002735627389697935414972489718889 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G027082F02LogY ^ 2) * q11EdgeS002G027082F02LogH3)) = N3.frac (460568137039237622911868440313743672837725132085763739016729061747357092064) (2268630399373490283950687571286488975451275013678136948489677074862448594445) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2268630399373490283950687571286488975451275013678136948489677074862448594445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2268630399373490283950687571286488975451275013678136948489677074862448594445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (460568137039237622911868440313743672837725132085763739016729061747357092064 : Int) * 2268630399373490283950687571286488975451275013678136948489677074862448594445 = (460568137039237622911868440313743672837725132085763739016729061747357092064 : Int) * 2268630399373490283950687571286488975451275013678136948489677074862448594445 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G027082F02LogY ^ 2) * q11EdgeS002G027082F02LogH3)) = q11EdgeS002G027082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082F02LogY ^ 2) 2 3 q11EdgeS002G027082F02LogH3 q11EdgeS002G027082F02LogH2 q11EdgeS002G027082F02LogH3_exact hBridge32
theorem q11EdgeS002G027082F02LogH1_exact : hsum (q11EdgeS002G027082F02LogY ^ 2) 1 5 = q11EdgeS002G027082F02LogH1 := by
  have hBridge1 : q11EdgeS002G027082F02LogY = N3.frac (-277000439023) (1922022816529) := rfl
  have hInt2 : (1922022816529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922022816529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3694171707258069995607841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277000439023 : Int) * (-277000439023 : Int) * (3694171707258069995607841 : Int) = (76729243218934741194529 : Int) * 1922022816529 * 1922022816529 := rfl
  have hBridge6 : (q11EdgeS002G027082F02LogY * q11EdgeS002G027082F02LogY) = N3.frac (76729243218934741194529) (3694171707258069995607841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F02LogY ^ 2) = (q11EdgeS002G027082F02LogY * q11EdgeS002G027082F02LogY) := pow_two q11EdgeS002G027082F02LogY
  have hBridge8 : (q11EdgeS002G027082F02LogY ^ 2) = N3.frac (76729243218934741194529) (3694171707258069995607841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082F02LogH1 = N3.frac (2828909123136149919992331449527428137511415913501399969338341031791824731615740249234411221143132271) (8380710235591123770012157420340377393934853950086427930432701621018557175508916904932643793871043245) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082F02LogH2 = N3.frac (460568137039237622911868440313743672837725132085763739016729061747357092064) (2268630399373490283950687571286488975451275013678136948489677074862448594445) := rfl
  have hInt19 : (3694171707258069995607841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2268630399373490283950687571286488975451275013678136948489677074862448594445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8380710235591123770012157420340377393934853950086427930432701621018557175508916904932643793871043245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76729243218934741194529 : Int) * (460568137039237622911868440313743672837725132085763739016729061747357092064 : Int) * (8380710235591123770012157420340377393934853950086427930432701621018557175508916904932643793871043245 : Int) = (35339044605775329988278976080635672866464596805923992527440491452305673112767947590196623186117856 : Int) * 3694171707258069995607841 * 2268630399373490283950687571286488975451275013678136948489677074862448594445 := rfl
  have hBridge23 : ((q11EdgeS002G027082F02LogY ^ 2) * q11EdgeS002G027082F02LogH2) = N3.frac (35339044605775329988278976080635672866464596805923992527440491452305673112767947590196623186117856) (8380710235591123770012157420340377393934853950086427930432701621018557175508916904932643793871043245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8380710235591123770012157420340377393934853950086427930432701621018557175508916904932643793871043245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8380710235591123770012157420340377393934853950086427930432701621018557175508916904932643793871043245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8380710235591123770012157420340377393934853950086427930432701621018557175508916904932643793871043245 + (35339044605775329988278976080635672866464596805923992527440491452305673112767947590196623186117856 : Int) * 3) * (8380710235591123770012157420340377393934853950086427930432701621018557175508916904932643793871043245 : Int) = (2828909123136149919992331449527428137511415913501399969338341031791824731615740249234411221143132271 : Int) * 3 * 8380710235591123770012157420340377393934853950086427930432701621018557175508916904932643793871043245 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G027082F02LogY ^ 2) * q11EdgeS002G027082F02LogH2)) = N3.frac (2828909123136149919992331449527428137511415913501399969338341031791824731615740249234411221143132271) (8380710235591123770012157420340377393934853950086427930432701621018557175508916904932643793871043245) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8380710235591123770012157420340377393934853950086427930432701621018557175508916904932643793871043245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8380710235591123770012157420340377393934853950086427930432701621018557175508916904932643793871043245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2828909123136149919992331449527428137511415913501399969338341031791824731615740249234411221143132271 : Int) * 8380710235591123770012157420340377393934853950086427930432701621018557175508916904932643793871043245 = (2828909123136149919992331449527428137511415913501399969338341031791824731615740249234411221143132271 : Int) * 8380710235591123770012157420340377393934853950086427930432701621018557175508916904932643793871043245 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G027082F02LogY ^ 2) * q11EdgeS002G027082F02LogH2)) = q11EdgeS002G027082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082F02LogY ^ 2) 1 4 q11EdgeS002G027082F02LogH2 q11EdgeS002G027082F02LogH1 q11EdgeS002G027082F02LogH2_exact hBridge32
theorem q11EdgeS002G027082F02LogH0_exact : hsum (q11EdgeS002G027082F02LogY ^ 2) 0 6 = q11EdgeS002G027082F02LogH0 := by
  have hBridge1 : q11EdgeS002G027082F02LogY = N3.frac (-277000439023) (1922022816529) := rfl
  have hInt2 : (1922022816529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922022816529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3694171707258069995607841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277000439023 : Int) * (-277000439023 : Int) * (3694171707258069995607841 : Int) = (76729243218934741194529 : Int) * 1922022816529 * 1922022816529 := rfl
  have hBridge6 : (q11EdgeS002G027082F02LogY * q11EdgeS002G027082F02LogY) = N3.frac (76729243218934741194529) (3694171707258069995607841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F02LogY ^ 2) = (q11EdgeS002G027082F02LogY * q11EdgeS002G027082F02LogY) := pow_two q11EdgeS002G027082F02LogY
  have hBridge8 : (q11EdgeS002G027082F02LogY ^ 2) = N3.frac (76729243218934741194529) (3694171707258069995607841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082F02LogH0 = N3.frac (31176842695202220761235853523147467541673725877602879584845560611296139649607756859944028743012354119619200533310181760629404) (30959782639048843705203676411934891357270944734474468390030340861388902534561768887628522564257446381884713512192302572084045) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082F02LogH1 = N3.frac (2828909123136149919992331449527428137511415913501399969338341031791824731615740249234411221143132271) (8380710235591123770012157420340377393934853950086427930432701621018557175508916904932643793871043245) := rfl
  have hInt19 : (3694171707258069995607841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8380710235591123770012157420340377393934853950086427930432701621018557175508916904932643793871043245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30959782639048843705203676411934891357270944734474468390030340861388902534561768887628522564257446381884713512192302572084045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76729243218934741194529 : Int) * (2828909123136149919992331449527428137511415913501399969338341031791824731615740249234411221143132271 : Int) * (30959782639048843705203676411934891357270944734474468390030340861388902534561768887628522564257446381884713512192302572084045 : Int) = (217060056153377056032177111212576184402781143128411194815219749907237115045987972315506178754907737734487021117879188545359 : Int) * 3694171707258069995607841 * 8380710235591123770012157420340377393934853950086427930432701621018557175508916904932643793871043245 := rfl
  have hBridge23 : ((q11EdgeS002G027082F02LogY ^ 2) * q11EdgeS002G027082F02LogH1) = N3.frac (217060056153377056032177111212576184402781143128411194815219749907237115045987972315506178754907737734487021117879188545359) (30959782639048843705203676411934891357270944734474468390030340861388902534561768887628522564257446381884713512192302572084045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30959782639048843705203676411934891357270944734474468390030340861388902534561768887628522564257446381884713512192302572084045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30959782639048843705203676411934891357270944734474468390030340861388902534561768887628522564257446381884713512192302572084045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 30959782639048843705203676411934891357270944734474468390030340861388902534561768887628522564257446381884713512192302572084045 + (217060056153377056032177111212576184402781143128411194815219749907237115045987972315506178754907737734487021117879188545359 : Int) * 1) * (30959782639048843705203676411934891357270944734474468390030340861388902534561768887628522564257446381884713512192302572084045 : Int) = (31176842695202220761235853523147467541673725877602879584845560611296139649607756859944028743012354119619200533310181760629404 : Int) * 1 * 30959782639048843705203676411934891357270944734474468390030340861388902534561768887628522564257446381884713512192302572084045 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G027082F02LogY ^ 2) * q11EdgeS002G027082F02LogH1)) = N3.frac (31176842695202220761235853523147467541673725877602879584845560611296139649607756859944028743012354119619200533310181760629404) (30959782639048843705203676411934891357270944734474468390030340861388902534561768887628522564257446381884713512192302572084045) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30959782639048843705203676411934891357270944734474468390030340861388902534561768887628522564257446381884713512192302572084045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30959782639048843705203676411934891357270944734474468390030340861388902534561768887628522564257446381884713512192302572084045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31176842695202220761235853523147467541673725877602879584845560611296139649607756859944028743012354119619200533310181760629404 : Int) * 30959782639048843705203676411934891357270944734474468390030340861388902534561768887628522564257446381884713512192302572084045 = (31176842695202220761235853523147467541673725877602879584845560611296139649607756859944028743012354119619200533310181760629404 : Int) * 30959782639048843705203676411934891357270944734474468390030340861388902534561768887628522564257446381884713512192302572084045 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G027082F02LogY ^ 2) * q11EdgeS002G027082F02LogH1)) = q11EdgeS002G027082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082F02LogY ^ 2) 0 5 q11EdgeS002G027082F02LogH1 q11EdgeS002G027082F02LogH0 q11EdgeS002G027082F02LogH1_exact hBridge32
theorem q11EdgeS002G027082F02LogP0_exact : (q11EdgeS002G027082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G027082F02LogP0 := by
  have hBridge1 : q11EdgeS002G027082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G027082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G027082F02LogP1_exact : (q11EdgeS002G027082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G027082F02LogP1 := by
  have hBridge1 : q11EdgeS002G027082F02LogP1 = N3.frac (76729243218934741194529) (3694171707258069995607841) := rfl
  have hBridge2 : q11EdgeS002G027082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G027082F02LogY = N3.frac (-277000439023) (1922022816529) := rfl
  have hInt4 : (1922022816529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922022816529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3694171707258069995607841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277000439023 : Int) * (-277000439023 : Int) * (3694171707258069995607841 : Int) = (76729243218934741194529 : Int) * 1922022816529 * 1922022816529 := rfl
  have hBridge8 : (q11EdgeS002G027082F02LogY * q11EdgeS002G027082F02LogY) = N3.frac (76729243218934741194529) (3694171707258069995607841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F02LogY ^ 2) = (q11EdgeS002G027082F02LogY * q11EdgeS002G027082F02LogY) := pow_two q11EdgeS002G027082F02LogY
  have hBridge10 : (q11EdgeS002G027082F02LogY ^ 2) = N3.frac (76729243218934741194529) (3694171707258069995607841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3694171707258069995607841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3694171707258069995607841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (76729243218934741194529 : Int) * (3694171707258069995607841 : Int) = (76729243218934741194529 : Int) * 1 * 3694171707258069995607841 := rfl
  have hBridge15 : (q11EdgeS002G027082F02LogP0 * (q11EdgeS002G027082F02LogY ^ 2)) = N3.frac (76729243218934741194529) (3694171707258069995607841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3694171707258069995607841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3694171707258069995607841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76729243218934741194529 : Int) * 3694171707258069995607841 = (76729243218934741194529 : Int) * 3694171707258069995607841 := rfl
  have hBridge19 : (q11EdgeS002G027082F02LogP0 * (q11EdgeS002G027082F02LogY ^ 2)) = q11EdgeS002G027082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F02LogY ^ 2) 0 q11EdgeS002G027082F02LogP0 q11EdgeS002G027082F02LogP1 q11EdgeS002G027082F02LogP0_exact hBridge19
theorem q11EdgeS002G027082F02LogP2_exact : (q11EdgeS002G027082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G027082F02LogP2 := by
  have hBridge1 : q11EdgeS002G027082F02LogP2 = N3.frac (5887376764950442964446672725009393501819531841) (13646904602706003601466801101742205073031060681281) := rfl
  have hBridge2 : q11EdgeS002G027082F02LogP1 = N3.frac (76729243218934741194529) (3694171707258069995607841) := rfl
  have hBridge3 : q11EdgeS002G027082F02LogY = N3.frac (-277000439023) (1922022816529) := rfl
  have hInt4 : (1922022816529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922022816529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3694171707258069995607841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277000439023 : Int) * (-277000439023 : Int) * (3694171707258069995607841 : Int) = (76729243218934741194529 : Int) * 1922022816529 * 1922022816529 := rfl
  have hBridge8 : (q11EdgeS002G027082F02LogY * q11EdgeS002G027082F02LogY) = N3.frac (76729243218934741194529) (3694171707258069995607841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F02LogY ^ 2) = (q11EdgeS002G027082F02LogY * q11EdgeS002G027082F02LogY) := pow_two q11EdgeS002G027082F02LogY
  have hBridge10 : (q11EdgeS002G027082F02LogY ^ 2) = N3.frac (76729243218934741194529) (3694171707258069995607841) := hBridge9.trans hBridge8
  have hInt11 : (3694171707258069995607841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3694171707258069995607841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13646904602706003601466801101742205073031060681281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76729243218934741194529 : Int) * (76729243218934741194529 : Int) * (13646904602706003601466801101742205073031060681281 : Int) = (5887376764950442964446672725009393501819531841 : Int) * 3694171707258069995607841 * 3694171707258069995607841 := rfl
  have hBridge15 : (q11EdgeS002G027082F02LogP1 * (q11EdgeS002G027082F02LogY ^ 2)) = N3.frac (5887376764950442964446672725009393501819531841) (13646904602706003601466801101742205073031060681281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13646904602706003601466801101742205073031060681281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13646904602706003601466801101742205073031060681281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5887376764950442964446672725009393501819531841 : Int) * 13646904602706003601466801101742205073031060681281 = (5887376764950442964446672725009393501819531841 : Int) * 13646904602706003601466801101742205073031060681281 := rfl
  have hBridge19 : (q11EdgeS002G027082F02LogP1 * (q11EdgeS002G027082F02LogY ^ 2)) = q11EdgeS002G027082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F02LogY ^ 2) 1 q11EdgeS002G027082F02LogP1 q11EdgeS002G027082F02LogP2 q11EdgeS002G027082F02LogP1_exact hBridge19
theorem q11EdgeS002G027082F02LogP3_exact : (q11EdgeS002G027082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G027082F02LogP3 := by
  have hBridge1 : q11EdgeS002G027082F02LogP3 = N3.frac (451733963719387729525777735024167152076274388185620903866039890497889) (50414008874966450754459723806366421676695000303958598855326157219165524321) := rfl
  have hBridge2 : q11EdgeS002G027082F02LogP2 = N3.frac (5887376764950442964446672725009393501819531841) (13646904602706003601466801101742205073031060681281) := rfl
  have hBridge3 : q11EdgeS002G027082F02LogY = N3.frac (-277000439023) (1922022816529) := rfl
  have hInt4 : (1922022816529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922022816529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3694171707258069995607841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277000439023 : Int) * (-277000439023 : Int) * (3694171707258069995607841 : Int) = (76729243218934741194529 : Int) * 1922022816529 * 1922022816529 := rfl
  have hBridge8 : (q11EdgeS002G027082F02LogY * q11EdgeS002G027082F02LogY) = N3.frac (76729243218934741194529) (3694171707258069995607841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F02LogY ^ 2) = (q11EdgeS002G027082F02LogY * q11EdgeS002G027082F02LogY) := pow_two q11EdgeS002G027082F02LogY
  have hBridge10 : (q11EdgeS002G027082F02LogY ^ 2) = N3.frac (76729243218934741194529) (3694171707258069995607841) := hBridge9.trans hBridge8
  have hInt11 : (13646904602706003601466801101742205073031060681281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3694171707258069995607841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50414008874966450754459723806366421676695000303958598855326157219165524321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5887376764950442964446672725009393501819531841 : Int) * (76729243218934741194529 : Int) * (50414008874966450754459723806366421676695000303958598855326157219165524321 : Int) = (451733963719387729525777735024167152076274388185620903866039890497889 : Int) * 13646904602706003601466801101742205073031060681281 * 3694171707258069995607841 := rfl
  have hBridge15 : (q11EdgeS002G027082F02LogP2 * (q11EdgeS002G027082F02LogY ^ 2)) = N3.frac (451733963719387729525777735024167152076274388185620903866039890497889) (50414008874966450754459723806366421676695000303958598855326157219165524321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50414008874966450754459723806366421676695000303958598855326157219165524321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50414008874966450754459723806366421676695000303958598855326157219165524321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (451733963719387729525777735024167152076274388185620903866039890497889 : Int) * 50414008874966450754459723806366421676695000303958598855326157219165524321 = (451733963719387729525777735024167152076274388185620903866039890497889 : Int) * 50414008874966450754459723806366421676695000303958598855326157219165524321 := rfl
  have hBridge19 : (q11EdgeS002G027082F02LogP2 * (q11EdgeS002G027082F02LogY ^ 2)) = q11EdgeS002G027082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F02LogY ^ 2) 2 q11EdgeS002G027082F02LogP2 q11EdgeS002G027082F02LogP3 q11EdgeS002G027082F02LogP2_exact hBridge19
theorem q11EdgeS002G027082F02LogP4_exact : (q11EdgeS002G027082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G027082F02LogP4 := by
  have hBridge1 : q11EdgeS002G027082F02LogP4 = N3.frac (34661205172478343345684580065331909162281093262813792787214967177163906998007563120412849281) (186238005235358306000270164896452830976330087779698398454060036022634603900198153442947639863800961) := rfl
  have hBridge2 : q11EdgeS002G027082F02LogP3 = N3.frac (451733963719387729525777735024167152076274388185620903866039890497889) (50414008874966450754459723806366421676695000303958598855326157219165524321) := rfl
  have hBridge3 : q11EdgeS002G027082F02LogY = N3.frac (-277000439023) (1922022816529) := rfl
  have hInt4 : (1922022816529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922022816529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3694171707258069995607841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277000439023 : Int) * (-277000439023 : Int) * (3694171707258069995607841 : Int) = (76729243218934741194529 : Int) * 1922022816529 * 1922022816529 := rfl
  have hBridge8 : (q11EdgeS002G027082F02LogY * q11EdgeS002G027082F02LogY) = N3.frac (76729243218934741194529) (3694171707258069995607841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F02LogY ^ 2) = (q11EdgeS002G027082F02LogY * q11EdgeS002G027082F02LogY) := pow_two q11EdgeS002G027082F02LogY
  have hBridge10 : (q11EdgeS002G027082F02LogY ^ 2) = N3.frac (76729243218934741194529) (3694171707258069995607841) := hBridge9.trans hBridge8
  have hInt11 : (50414008874966450754459723806366421676695000303958598855326157219165524321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3694171707258069995607841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (186238005235358306000270164896452830976330087779698398454060036022634603900198153442947639863800961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (451733963719387729525777735024167152076274388185620903866039890497889 : Int) * (76729243218934741194529 : Int) * (186238005235358306000270164896452830976330087779698398454060036022634603900198153442947639863800961 : Int) = (34661205172478343345684580065331909162281093262813792787214967177163906998007563120412849281 : Int) * 50414008874966450754459723806366421676695000303958598855326157219165524321 * 3694171707258069995607841 := rfl
  have hBridge15 : (q11EdgeS002G027082F02LogP3 * (q11EdgeS002G027082F02LogY ^ 2)) = N3.frac (34661205172478343345684580065331909162281093262813792787214967177163906998007563120412849281) (186238005235358306000270164896452830976330087779698398454060036022634603900198153442947639863800961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (186238005235358306000270164896452830976330087779698398454060036022634603900198153442947639863800961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (186238005235358306000270164896452830976330087779698398454060036022634603900198153442947639863800961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34661205172478343345684580065331909162281093262813792787214967177163906998007563120412849281 : Int) * 186238005235358306000270164896452830976330087779698398454060036022634603900198153442947639863800961 = (34661205172478343345684580065331909162281093262813792787214967177163906998007563120412849281 : Int) * 186238005235358306000270164896452830976330087779698398454060036022634603900198153442947639863800961 := rfl
  have hBridge19 : (q11EdgeS002G027082F02LogP3 * (q11EdgeS002G027082F02LogY ^ 2)) = q11EdgeS002G027082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F02LogY ^ 2) 3 q11EdgeS002G027082F02LogP3 q11EdgeS002G027082F02LogP4 q11EdgeS002G027082F02LogP3_exact hBridge19
theorem q11EdgeS002G027082F02LogP5_exact : (q11EdgeS002G027082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G027082F02LogP5 := by
  have hBridge1 : q11EdgeS002G027082F02LogP5 = N3.frac (2659528041940489702735481154679374590756472726276591450642225956192114718239544269667386785028376499658562378783649) (687995169756640971226748364709664252383798771877210408667340908030864500768039308613967168094609919597438078048717834935201) := rfl
  have hBridge2 : q11EdgeS002G027082F02LogP4 = N3.frac (34661205172478343345684580065331909162281093262813792787214967177163906998007563120412849281) (186238005235358306000270164896452830976330087779698398454060036022634603900198153442947639863800961) := rfl
  have hBridge3 : q11EdgeS002G027082F02LogY = N3.frac (-277000439023) (1922022816529) := rfl
  have hInt4 : (1922022816529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922022816529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3694171707258069995607841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277000439023 : Int) * (-277000439023 : Int) * (3694171707258069995607841 : Int) = (76729243218934741194529 : Int) * 1922022816529 * 1922022816529 := rfl
  have hBridge8 : (q11EdgeS002G027082F02LogY * q11EdgeS002G027082F02LogY) = N3.frac (76729243218934741194529) (3694171707258069995607841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F02LogY ^ 2) = (q11EdgeS002G027082F02LogY * q11EdgeS002G027082F02LogY) := pow_two q11EdgeS002G027082F02LogY
  have hBridge10 : (q11EdgeS002G027082F02LogY ^ 2) = N3.frac (76729243218934741194529) (3694171707258069995607841) := hBridge9.trans hBridge8
  have hInt11 : (186238005235358306000270164896452830976330087779698398454060036022634603900198153442947639863800961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3694171707258069995607841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (687995169756640971226748364709664252383798771877210408667340908030864500768039308613967168094609919597438078048717834935201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34661205172478343345684580065331909162281093262813792787214967177163906998007563120412849281 : Int) * (76729243218934741194529 : Int) * (687995169756640971226748364709664252383798771877210408667340908030864500768039308613967168094609919597438078048717834935201 : Int) = (2659528041940489702735481154679374590756472726276591450642225956192114718239544269667386785028376499658562378783649 : Int) * 186238005235358306000270164896452830976330087779698398454060036022634603900198153442947639863800961 * 3694171707258069995607841 := rfl
  have hBridge15 : (q11EdgeS002G027082F02LogP4 * (q11EdgeS002G027082F02LogY ^ 2)) = N3.frac (2659528041940489702735481154679374590756472726276591450642225956192114718239544269667386785028376499658562378783649) (687995169756640971226748364709664252383798771877210408667340908030864500768039308613967168094609919597438078048717834935201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (687995169756640971226748364709664252383798771877210408667340908030864500768039308613967168094609919597438078048717834935201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (687995169756640971226748364709664252383798771877210408667340908030864500768039308613967168094609919597438078048717834935201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2659528041940489702735481154679374590756472726276591450642225956192114718239544269667386785028376499658562378783649 : Int) * 687995169756640971226748364709664252383798771877210408667340908030864500768039308613967168094609919597438078048717834935201 = (2659528041940489702735481154679374590756472726276591450642225956192114718239544269667386785028376499658562378783649 : Int) * 687995169756640971226748364709664252383798771877210408667340908030864500768039308613967168094609919597438078048717834935201 := rfl
  have hBridge19 : (q11EdgeS002G027082F02LogP4 * (q11EdgeS002G027082F02LogY ^ 2)) = q11EdgeS002G027082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F02LogY ^ 2) 4 q11EdgeS002G027082F02LogP4 q11EdgeS002G027082F02LogP5 q11EdgeS002G027082F02LogP4_exact hBridge19
theorem q11EdgeS002G027082F02LogP6_exact : (q11EdgeS002G027082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G027082F02LogP6 := by
  have hBridge1 : q11EdgeS002G027082F02LogP6 = N3.frac (204063573977629109502022079191515399555719177245222480794245188032601206584058079588724934465514851498928620300367643481129569832313456321) (2541572290845196061700167049160287449563855911067990685757376817446652798301556410182833006947176809565963136511288228396784292775455844898842511041) := rfl
  have hBridge2 : q11EdgeS002G027082F02LogP5 = N3.frac (2659528041940489702735481154679374590756472726276591450642225956192114718239544269667386785028376499658562378783649) (687995169756640971226748364709664252383798771877210408667340908030864500768039308613967168094609919597438078048717834935201) := rfl
  have hBridge3 : q11EdgeS002G027082F02LogY = N3.frac (-277000439023) (1922022816529) := rfl
  have hInt4 : (1922022816529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922022816529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3694171707258069995607841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277000439023 : Int) * (-277000439023 : Int) * (3694171707258069995607841 : Int) = (76729243218934741194529 : Int) * 1922022816529 * 1922022816529 := rfl
  have hBridge8 : (q11EdgeS002G027082F02LogY * q11EdgeS002G027082F02LogY) = N3.frac (76729243218934741194529) (3694171707258069995607841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F02LogY ^ 2) = (q11EdgeS002G027082F02LogY * q11EdgeS002G027082F02LogY) := pow_two q11EdgeS002G027082F02LogY
  have hBridge10 : (q11EdgeS002G027082F02LogY ^ 2) = N3.frac (76729243218934741194529) (3694171707258069995607841) := hBridge9.trans hBridge8
  have hInt11 : (687995169756640971226748364709664252383798771877210408667340908030864500768039308613967168094609919597438078048717834935201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3694171707258069995607841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2541572290845196061700167049160287449563855911067990685757376817446652798301556410182833006947176809565963136511288228396784292775455844898842511041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2659528041940489702735481154679374590756472726276591450642225956192114718239544269667386785028376499658562378783649 : Int) * (76729243218934741194529 : Int) * (2541572290845196061700167049160287449563855911067990685757376817446652798301556410182833006947176809565963136511288228396784292775455844898842511041 : Int) = (204063573977629109502022079191515399555719177245222480794245188032601206584058079588724934465514851498928620300367643481129569832313456321 : Int) * 687995169756640971226748364709664252383798771877210408667340908030864500768039308613967168094609919597438078048717834935201 * 3694171707258069995607841 := rfl
  have hBridge15 : (q11EdgeS002G027082F02LogP5 * (q11EdgeS002G027082F02LogY ^ 2)) = N3.frac (204063573977629109502022079191515399555719177245222480794245188032601206584058079588724934465514851498928620300367643481129569832313456321) (2541572290845196061700167049160287449563855911067990685757376817446652798301556410182833006947176809565963136511288228396784292775455844898842511041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2541572290845196061700167049160287449563855911067990685757376817446652798301556410182833006947176809565963136511288228396784292775455844898842511041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2541572290845196061700167049160287449563855911067990685757376817446652798301556410182833006947176809565963136511288228396784292775455844898842511041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (204063573977629109502022079191515399555719177245222480794245188032601206584058079588724934465514851498928620300367643481129569832313456321 : Int) * 2541572290845196061700167049160287449563855911067990685757376817446652798301556410182833006947176809565963136511288228396784292775455844898842511041 = (204063573977629109502022079191515399555719177245222480794245188032601206584058079588724934465514851498928620300367643481129569832313456321 : Int) * 2541572290845196061700167049160287449563855911067990685757376817446652798301556410182833006947176809565963136511288228396784292775455844898842511041 := rfl
  have hBridge19 : (q11EdgeS002G027082F02LogP5 * (q11EdgeS002G027082F02LogY ^ 2)) = q11EdgeS002G027082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F02LogY ^ 2) 5 q11EdgeS002G027082F02LogP5 q11EdgeS002G027082F02LogP6 q11EdgeS002G027082F02LogP5_exact hBridge19
def q11EdgeS002G027082F02LogPositive : QI := ⟨((3491473448971 : Rat) / 1099511627776), ((1745736724513 : Rat) / 549755813888)⟩
theorem q11EdgeS002G027082F02LogPositive_exact : logPos q11EdgeS002G027082F02LogArgument q11EdgeS002G027082F02LogK = q11EdgeS002G027082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G027082F02LogArgument q11EdgeS002G027082F02LogK q11EdgeS002G027082F02LogDown q11EdgeS002G027082F02LogUp q11EdgeS002G027082F02LogY q11EdgeS002G027082F02LogH0 q11EdgeS002G027082F02LogP6 q11EdgeS002G027082F02LogPositive
    q11EdgeS002G027082F02LogDown_exact q11EdgeS002G027082F02LogUp_exact q11EdgeS002G027082F02LogY_exact q11EdgeS002G027082F02LogH0_exact q11EdgeS002G027082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082F02LogDown = N3.frac (822511188753) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G027082F02LogUp = N3.frac (411255594377) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G027082F02LogY = N3.frac (-277000439023) (1922022816529) := rfl
  have hBridge7 : q11EdgeS002G027082F02LogH0 = N3.frac (31176842695202220761235853523147467541673725877602879584845560611296139649607756859944028743012354119619200533310181760629404) (30959782639048843705203676411934891357270944734474468390030340861388902534561768887628522564257446381884713512192302572084045) := rfl
  have hBridge8 : q11EdgeS002G027082F02LogP6 = N3.frac (204063573977629109502022079191515399555719177245222480794245188032601206584058079588724934465514851498928620300367643481129569832313456321) (2541572290845196061700167049160287449563855911067990685757376817446652798301556410182833006947176809565963136511288228396784292775455844898842511041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (822511188753 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 822511188752 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G027082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1922022816529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1922022816528 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-277000439023 : Int) * 1 < (0 : Int) * 1922022816529 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 277000439022 rfl
  have hBridge16 : q11EdgeS002G027082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G027082F02LogY) = N3.frac (277000439023) (1922022816529) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-277000439023) (1922022816529))
  have hInt18 : (1922022816529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (30959782639048843705203676411934891357270944734474468390030340861388902534561768887628522564257446381884713512192302572084045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59505408627030295155876282310872620717069520801531319779646095846172614436302677804124136242429126480371257588074113171070747220203179805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-277000439023 : Int) * (31176842695202220761235853523147467541673725877602879584845560611296139649607756859944028743012354119619200533310181760629404 : Int) * (59505408627030295155876282310872620717069520801531319779646095846172614436302677804124136242429126480371257588074113171070747220203179805 : Int) = (-8635999113922025726626896685959969801814264616320153607851224266981586936006466039950735885021752934647261205307196083130272004802832292 : Int) * 1922022816529 * 30959782639048843705203676411934891357270944734474468390030340861388902534561768887628522564257446381884713512192302572084045 := rfl
  have hBridge22 : (q11EdgeS002G027082F02LogY * q11EdgeS002G027082F02LogH0) = N3.frac (-8635999113922025726626896685959969801814264616320153607851224266981586936006466039950735885021752934647261205307196083130272004802832292) (59505408627030295155876282310872620717069520801531319779646095846172614436302677804124136242429126480371257588074113171070747220203179805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (59505408627030295155876282310872620717069520801531319779646095846172614436302677804124136242429126480371257588074113171070747220203179805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59505408627030295155876282310872620717069520801531319779646095846172614436302677804124136242429126480371257588074113171070747220203179805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-8635999113922025726626896685959969801814264616320153607851224266981586936006466039950735885021752934647261205307196083130272004802832292 : Int) * (59505408627030295155876282310872620717069520801531319779646095846172614436302677804124136242429126480371257588074113171070747220203179805 : Int) = (-17271998227844051453253793371919939603628529232640307215702448533963173872012932079901471770043505869294522410614392166260544009605664584 : Int) * 1 * 59505408627030295155876282310872620717069520801531319779646095846172614436302677804124136242429126480371257588074113171070747220203179805 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G027082F02LogY * q11EdgeS002G027082F02LogH0)) = N3.frac (-17271998227844051453253793371919939603628529232640307215702448533963173872012932079901471770043505869294522410614392166260544009605664584) (59505408627030295155876282310872620717069520801531319779646095846172614436302677804124136242429126480371257588074113171070747220203179805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1922022816529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2541572290845196061700167049160287449563855911067990685757376817446652798301556410182833006947176809565963136511288228396784292775455844898842511041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4884959932862346496438173536136854488185972370828424802256131556207585877595116798983983111857078995446924737650013115745309984566748989574348660163021599796689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (277000439023 : Int) * (204063573977629109502022079191515399555719177245222480794245188032601206584058079588724934465514851498928620300367643481129569832313456321 : Int) * (4884959932862346496438173536136854488185972370828424802256131556207585877595116798983983111857078995446924737650013115745309984566748989574348660163021599796689 : Int) = (56525699580405701712724656842289038573599471247426978909315102816935719860463606199007082127734517718929877437341507372576834859497963892667534414383 : Int) * 1922022816529 * 2541572290845196061700167049160287449563855911067990685757376817446652798301556410182833006947176809565963136511288228396784292775455844898842511041 := rfl
  have hBridge32 : ((-q11EdgeS002G027082F02LogY) * q11EdgeS002G027082F02LogP6) = N3.frac (56525699580405701712724656842289038573599471247426978909315102816935719860463606199007082127734517718929877437341507372576834859497963892667534414383) (4884959932862346496438173536136854488185972370828424802256131556207585877595116798983983111857078995446924737650013115745309984566748989574348660163021599796689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1922022816529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1922022816529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3694171707258069995607841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-277000439023 : Int) * (-277000439023 : Int) * (3694171707258069995607841 : Int) = (76729243218934741194529 : Int) * 1922022816529 * 1922022816529 := rfl
  have hBridge37 : (q11EdgeS002G027082F02LogY * q11EdgeS002G027082F02LogY) = N3.frac (76729243218934741194529) (3694171707258069995607841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G027082F02LogY ^ 2) = (q11EdgeS002G027082F02LogY * q11EdgeS002G027082F02LogY) := pow_two q11EdgeS002G027082F02LogY
  have hBridge39 : (q11EdgeS002G027082F02LogY ^ 2) = N3.frac (76729243218934741194529) (3694171707258069995607841) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3694171707258069995607841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3694171707258069995607841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3694171707258069995607841 - (76729243218934741194529 : Int) * 1) * (3694171707258069995607841 : Int) = (3617442464039135254413312 : Int) * 1 * 3694171707258069995607841 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G027082F02LogY ^ 2)) = N3.frac (3617442464039135254413312) (3694171707258069995607841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4884959932862346496438173536136854488185972370828424802256131556207585877595116798983983111857078995446924737650013115745309984566748989574348660163021599796689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3694171707258069995607841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4783497600164890827042384090641733340648236870121561663175434657240289203724313937905133166785026962855068313880440872623042896635325074262850612630065824923648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3617442464039135254413312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (56525699580405701712724656842289038573599471247426978909315102816935719860463606199007082127734517718929877437341507372576834859497963892667534414383 : Int) * 3694171707258069995607841 * (4783497600164890827042384090641733340648236870121561663175434657240289203724313937905133166785026962855068313880440872623042896635325074262850612630065824923648 : Int) = (56525699580405701712724656842289038573599471247426978909315102816935719860463606199007082127734517718929877437341507372576834859497963892667534414383 : Int) * 4884959932862346496438173536136854488185972370828424802256131556207585877595116798983983111857078995446924737650013115745309984566748989574348660163021599796689 * (3617442464039135254413312 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G027082F02LogY) * q11EdgeS002G027082F02LogP6) / ((1 : Rat) - (q11EdgeS002G027082F02LogY ^ 2))) = N3.frac (56525699580405701712724656842289038573599471247426978909315102816935719860463606199007082127734517718929877437341507372576834859497963892667534414383) (4783497600164890827042384090641733340648236870121561663175434657240289203724313937905133166785026962855068313880440872623042896635325074262850612630065824923648) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4783497600164890827042384090641733340648236870121561663175434657240289203724313937905133166785026962855068313880440872623042896635325074262850612630065824923648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2391748800082445413521192045320866670324118435060780831587717328620144601862156968952566583392513481427534156940220436311521448317662537131425306315032912461824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (56525699580405701712724656842289038573599471247426978909315102816935719860463606199007082127734517718929877437341507372576834859497963892667534414383 : Int) * (2391748800082445413521192045320866670324118435060780831587717328620144601862156968952566583392513481427534156940220436311521448317662537131425306315032912461824 : Int) = (56525699580405701712724656842289038573599471247426978909315102816935719860463606199007082127734517718929877437341507372576834859497963892667534414383 : Int) * 1 * 4783497600164890827042384090641733340648236870121561663175434657240289203724313937905133166785026962855068313880440872623042896635325074262850612630065824923648 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G027082F02LogY) * q11EdgeS002G027082F02LogP6) / ((1 : Rat) - (q11EdgeS002G027082F02LogY ^ 2)))) = N3.frac (56525699580405701712724656842289038573599471247426978909315102816935719860463606199007082127734517718929877437341507372576834859497963892667534414383) (2391748800082445413521192045320866670324118435060780831587717328620144601862156968952566583392513481427534156940220436311521448317662537131425306315032912461824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS002G027082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G027082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G027082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G027082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((411255594377 : Int) * 1099511627776 - (822511188753 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G027082F02LogUp - q11EdgeS002G027082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (822511188753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (822511188753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (822511188753 : Int) = (1 : Int) * 1099511627776 * (822511188753 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G027082F02LogUp - q11EdgeS002G027082F02LogDown) / q11EdgeS002G027082F02LogDown) = N3.frac (1) (822511188753) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (59505408627030295155876282310872620717069520801531319779646095846172614436302677804124136242429126480371257588074113171070747220203179805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2391748800082445413521192045320866670324118435060780831587717328620144601862156968952566583392513481427534156940220436311521448317662537131425306315032912461824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (35876232001236681202817880679813000054861776525911712473815759929302169027932354534288498750887702221413012354103306544672821724764938056971379594725493686927360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-17271998227844051453253793371919939603628529232640307215702448533963173872012932079901471770043505869294522410614392166260544009605664584 : Int) * 2391748800082445413521192045320866670324118435060780831587717328620144601862156968952566583392513481427534156940220436311521448317662537131425306315032912461824 - (56525699580405701712724656842289038573599471247426978909315102816935719860463606199007082127734517718929877437341507372576834859497963892667534414383 : Int) * 59505408627030295155876282310872620717069520801531319779646095846172614436302677804124136242429126480371257588074113171070747220203179805) * (35876232001236681202817880679813000054861776525911712473815759929302169027932354534288498750887702221413012354103306544672821724764938056971379594725493686927360 : Int) = (-10413409972216512650651774537394831795101336458304995077162798534182811566349013882503654397097393337836344163154231492389753305279723728912147635895309812306113 : Int) * 59505408627030295155876282310872620717069520801531319779646095846172614436302677804124136242429126480371257588074113171070747220203179805 * 2391748800082445413521192045320866670324118435060780831587717328620144601862156968952566583392513481427534156940220436311521448317662537131425306315032912461824 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G027082F02LogY * q11EdgeS002G027082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G027082F02LogY) * q11EdgeS002G027082F02LogP6) / ((1 : Rat) - (q11EdgeS002G027082F02LogY ^ 2))))) = N3.frac (-10413409972216512650651774537394831795101336458304995077162798534182811566349013882503654397097393337836344163154231492389753305279723728912147635895309812306113) (35876232001236681202817880679813000054861776525911712473815759929302169027932354534288498750887702221413012354103306544672821724764938056971379594725493686927360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G027082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (35876232001236681202817880679813000054861776525911712473815759929302169027932354534288498750887702221413012354103306544672821724764938056971379594725493686927360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (684284820580228447014196027370700837228045969503626107670130919061702137526175585447092032449487728527317282754961138623672899718569527759006111044416307200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-10413409972216512650651774537394831795101336458304995077162798534182811566349013882503654397097393337836344163154231492389753305279723728912147635895309812306113 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 35876232001236681202817880679813000054861776525911712473815759929302169027932354534288498750887702221413012354103306544672821724764938056971379594725493686927360) * (684284820580228447014196027370700837228045969503626107670130919061702137526175585447092032449487728527317282754961138623672899718569527759006111044416307200000000000000000000 : Int) = (2172930437691534746819535991866297100630292417381622013734016350449689838465589817136418505824982737817299720736531210632894448551867725847811167861760595495434424643461296387 : Int) * 35876232001236681202817880679813000054861776525911712473815759929302169027932354534288498750887702221413012354103306544672821724764938056971379594725493686927360 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G027082F02LogY * q11EdgeS002G027082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G027082F02LogY) * q11EdgeS002G027082F02LogP6) / ((1 : Rat) - (q11EdgeS002G027082F02LogY ^ 2))))) + ((q11EdgeS002G027082F02LogK : Rat) * L2.lo)) = N3.frac (2172930437691534746819535991866297100630292417381622013734016350449689838465589817136418505824982737817299720736531210632894448551867725847811167861760595495434424643461296387) (684284820580228447014196027370700837228045969503626107670130919061702137526175585447092032449487728527317282754961138623672899718569527759006111044416307200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (59505408627030295155876282310872620717069520801531319779646095846172614436302677804124136242429126480371257588074113171070747220203179805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2391748800082445413521192045320866670324118435060780831587717328620144601862156968952566583392513481427534156940220436311521448317662537131425306315032912461824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (35876232001236681202817880679813000054861776525911712473815759929302169027932354534288498750887702221413012354103306544672821724764938056971379594725493686927360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-17271998227844051453253793371919939603628529232640307215702448533963173872012932079901471770043505869294522410614392166260544009605664584 : Int) * 2391748800082445413521192045320866670324118435060780831587717328620144601862156968952566583392513481427534156940220436311521448317662537131425306315032912461824 + (56525699580405701712724656842289038573599471247426978909315102816935719860463606199007082127734517718929877437341507372576834859497963892667534414383 : Int) * 59505408627030295155876282310872620717069520801531319779646095846172614436302677804124136242429126480371257588074113171070747220203179805) * (35876232001236681202817880679813000054861776525911712473815759929302169027932354534288498750887702221413012354103306544672821724764938056971379594725493686927360 : Int) = (-10413409970520741663239603486013092089832665301097010939739989166903358481840942286689746211127180874004308631586335169269508084102418683127208719115283779874623 : Int) * 59505408627030295155876282310872620717069520801531319779646095846172614436302677804124136242429126480371257588074113171070747220203179805 * 2391748800082445413521192045320866670324118435060780831587717328620144601862156968952566583392513481427534156940220436311521448317662537131425306315032912461824 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G027082F02LogY * q11EdgeS002G027082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082F02LogY) * q11EdgeS002G027082F02LogP6) / ((1 : Rat) - (q11EdgeS002G027082F02LogY ^ 2))))) = N3.frac (-10413409970520741663239603486013092089832665301097010939739989166903358481840942286689746211127180874004308631586335169269508084102418683127208719115283779874623) (35876232001236681202817880679813000054861776525911712473815759929302169027932354534288498750887702221413012354103306544672821724764938056971379594725493686927360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (35876232001236681202817880679813000054861776525911712473815759929302169027932354534288498750887702221413012354103306544672821724764938056971379594725493686927360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (822511188753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (35876232001236681202817880679813000054861776525911712473815759929302169027932354534288498750887702221413012354103306544672821724764938056971379594725493686927360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-10413409970520741663239603486013092089832665301097010939739989166903358481840942286689746211127180874004308631586335169269508084102418683127208719115283779874623 : Int) * 822511188753 + (1 : Int) * 35876232001236681202817880679813000054861776525911712473815759929302169027932354534288498750887702221413012354103306544672821724764938056971379594725493686927360) * (35876232001236681202817880679813000054861776525911712473815759929302169027932354534288498750887702221413012354103306544672821724764938056971379594725493686927360 : Int) = (-10413409970477123737438948743946623250622466054385266826963290504473782305522923244424191015167554077787053134911170644507196377530650924174580568888052606365503 : Int) * 35876232001236681202817880679813000054861776525911712473815759929302169027932354534288498750887702221413012354103306544672821724764938056971379594725493686927360 * 822511188753 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G027082F02LogY * q11EdgeS002G027082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082F02LogY) * q11EdgeS002G027082F02LogP6) / ((1 : Rat) - (q11EdgeS002G027082F02LogY ^ 2))))) + ((q11EdgeS002G027082F02LogUp - q11EdgeS002G027082F02LogDown) / q11EdgeS002G027082F02LogDown)) = N3.frac (-10413409970477123737438948743946623250622466054385266826963290504473782305522923244424191015167554077787053134911170644507196377530650924174580568888052606365503) (35876232001236681202817880679813000054861776525911712473815759929302169027932354534288498750887702221413012354103306544672821724764938056971379594725493686927360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G027082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (35876232001236681202817880679813000054861776525911712473815759929302169027932354534288498750887702221413012354103306544672821724764938056971379594725493686927360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (684284820580228447014196027370700837228045969503626107670130919061702137526175585447092032449487728527317282754961138623672899718569527759006111044416307200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-10413409970477123737438948743946623250622466054385266826963290504473782305522923244424191015167554077787053134911170644507196377530650924174580568888052606365503 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 35876232001236681202817880679813000054861776525911712473815759929302169027932354534288498750887702221413012354103306544672821724764938056971379594725493686927360) * (684284820580228447014196027370700837228045969503626107670130919061702137526175585447092032449487728527317282754961138623672899718569527759006111044416307200000000000000000000 : Int) = (2172930437724710957478414450908930003738754938120582151110302226005464294932172486160427718835188980049064199839571893597021454882731475112736765541491619211893067564406034173 : Int) * 35876232001236681202817880679813000054861776525911712473815759929302169027932354534288498750887702221413012354103306544672821724764938056971379594725493686927360 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G027082F02LogY * q11EdgeS002G027082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082F02LogY) * q11EdgeS002G027082F02LogP6) / ((1 : Rat) - (q11EdgeS002G027082F02LogY ^ 2))))) + ((q11EdgeS002G027082F02LogUp - q11EdgeS002G027082F02LogDown) / q11EdgeS002G027082F02LogDown)) + ((q11EdgeS002G027082F02LogK : Rat) * L2.hi)) = N3.frac (2172930437724710957478414450908930003738754938120582151110302226005464294932172486160427718835188980049064199839571893597021454882731475112736765541491619211893067564406034173) (684284820580228447014196027370700837228045969503626107670130919061702137526175585447092032449487728527317282754961138623672899718569527759006111044416307200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (684284820580228447014196027370700837228045969503626107670130919061702137526175585447092032449487728527317282754961138623672899718569527759006111044416307200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3491473448971 : Int) * 684284820580228447014196027370700837228045969503626107670130919061702137526175585447092032449487728527317282754961138623672899718569527759006111044416307200000000000000000000 ≤ (2172930437691534746819535991866297100630292417381622013734016350449689838465589817136418505824982737817299720736531210632894448551867725847811167861760595495434424643461296387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 483375943469926651263452357599155016376285069971148249670134619227920891300156811529338961187229429413465699333235089519404872766375787041950627260737524798138425325557645312 rfl
  have hInt115 : (2172930437691534746819535991866297100630292417381622013734016350449689838465589817136418505824982737817299720736531210632894448551867725847811167861760595495434424643461296387 : Int) * 1099511627776 < ((3491473448971 : Int)+1) * 684284820580228447014196027370700837228045969503626107670130919061702137526175585447092032449487728527317282754961138623672899718569527759006111044416307200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200908877110301795750743669771545820851760899532477857999996299833781246226018773917753071262258299113851583421726049104268026952193740717055483783678782401861574674442354687 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G027082F02LogY * q11EdgeS002G027082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G027082F02LogY) * q11EdgeS002G027082F02LogP6) / ((1 : Rat) - (q11EdgeS002G027082F02LogY ^ 2))))) + ((q11EdgeS002G027082F02LogK : Rat) * L2.lo))) = N3.frac (3491473448971) 1099511627776 := root129_rdn_cert (3491473448971 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (684284820580228447014196027370700837228045969503626107670130919061702137526175585447092032449487728527317282754961138623672899718569527759006111044416307200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3491473449026 : Int)-1) * 684284820580228447014196027370700837228045969503626107670130919061702137526175585447092032449487728527317282754961138623672899718569527759006111044416307200000000000000000000 < (2172930437724710957478414450908930003738754938120582151110302226005464294932172486160427718835188980049064199839571893597021454882731475112736765541491619211893067564406034173 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9625017120526481004716757183426264444021744951999288930006295789965231545698219858951506638409560179330187603370949490926470312288656426367239192560496190026352151911989247 rfl
  have hInt119 : (2172930437724710957478414450908930003738754938120582151110302226005464294932172486160427718835188980049064199839571893597021454882731475112736765541491619211893067564406034173 : Int) * 1099511627776 ≤ (3491473449026 : Int) * 684284820580228447014196027370700837228045969503626107670130919061702137526175585447092032449487728527317282754961138623672899718569527759006111044416307200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 674659803459701966009479270187274572784024224551626818740124623271736905980477365588140525811078168347987095151590189132746429406280871332638871851855811009973647848088010752 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G027082F02LogY * q11EdgeS002G027082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082F02LogY) * q11EdgeS002G027082F02LogP6) / ((1 : Rat) - (q11EdgeS002G027082F02LogY ^ 2))))) + ((q11EdgeS002G027082F02LogUp - q11EdgeS002G027082F02LogDown) / q11EdgeS002G027082F02LogDown)) + ((q11EdgeS002G027082F02LogK : Rat) * L2.hi))) = N3.frac (3491473449026) 1099511627776 := root129_rup_cert (3491473449026 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G027082F02LogPositive.lo = N3.frac (3491473448971) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G027082F02LogPositive.hi = N3.frac (1745736724513) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3491473448971 : Int) * 1099511627776 = (3491473448971 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G027082F02LogY * q11EdgeS002G027082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G027082F02LogY) * q11EdgeS002G027082F02LogP6) / ((1 : Rat) - (q11EdgeS002G027082F02LogY ^ 2))))) + ((q11EdgeS002G027082F02LogK : Rat) * L2.lo))) = q11EdgeS002G027082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3491473449026 : Int) * 549755813888 = (1745736724513 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G027082F02LogY * q11EdgeS002G027082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082F02LogY) * q11EdgeS002G027082F02LogP6) / ((1 : Rat) - (q11EdgeS002G027082F02LogY ^ 2))))) + ((q11EdgeS002G027082F02LogUp - q11EdgeS002G027082F02LogDown) / q11EdgeS002G027082F02LogDown)) + ((q11EdgeS002G027082F02LogK : Rat) * L2.hi))) = q11EdgeS002G027082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G027082F02LogValue : QI := ⟨((3491473448971 : Rat) / 1099511627776), ((1745736724513 : Rat) / 549755813888)⟩
theorem q11EdgeS002G027082F02LogValue_exact : logI q11EdgeS002G027082F02LogArgument = q11EdgeS002G027082F02LogValue := by
  refine q11LogI082_exact q11EdgeS002G027082F02LogArgument q11EdgeS002G027082F02LogK q11EdgeS002G027082F02LogPositive q11EdgeS002G027082F02LogValue q11EdgeS002G027082F02LogK_exact q11EdgeS002G027082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082F02LogArgument = N3.frac (606657481285052272116320212402069356189006121) (25342624660862329788976982382332178025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25342624660862329788976982382332178025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25342624660862329788976982382332178024999999 rfl
  have hInt7 : (0 : Int) * 25342624660862329788976982382332178025000000 < (606657481285052272116320212402069356189006121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 606657481285052272116320212402069356189006120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G027082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G027082F02LogPositive.lo = N3.frac (3491473448971) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G027082F02LogPositive.hi = N3.frac (1745736724513) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G027082F02LogValue.lo = N3.frac (3491473448971) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G027082F02LogValue.hi = N3.frac (1745736724513) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3491473448971 : Int) * 1099511627776 = (3491473448971 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G027082F02LogPositive.lo = q11EdgeS002G027082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1745736724513 : Int) * 549755813888 = (1745736724513 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G027082F02LogPositive.hi = q11EdgeS002G027082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G027082F02AtanMagnitude : Rat := ((24612235970092742726989 : Rat) / 946214477550000000000)
def q11EdgeS002G027082F02AtanReduced : Rat := ((946214477550000000000 : Rat) / 24612235970092742726989)
def q11EdgeS002G027082F02AtanRatio : Rat := ((946214477550000000000 : Rat) / 24612235970092742726989)
def q11EdgeS002G027082F02AtanDown : Rat := ((42270593443 : Rat) / 1099511627776)
def q11EdgeS002G027082F02AtanUp : Rat := ((10567648361 : Rat) / 274877906944)
def q11EdgeS002G027082F02AtanIndex : Nat := 0
theorem q11EdgeS002G027082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G027082F02AtanArgument = q11EdgeS002G027082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G027082F02AtanArgument = N3.frac (24612235970092742726989) (946214477550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (946214477550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946214477549999999999 rfl
  have hInt5 : (0 : Int) * 946214477550000000000 ≤ (24612235970092742726989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24612235970092742726989 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G027082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G027082F02AtanMagnitude = N3.frac (24612235970092742726989) (946214477550000000000) := rfl
  have hInt8 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24612235970092742726989 : Int) * 946214477550000000000 = (24612235970092742726989 : Int) * 946214477550000000000 := rfl
  have hBridge11 : q11EdgeS002G027082F02AtanArgument = q11EdgeS002G027082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G027082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G027082F02AtanMagnitude = q11EdgeS002G027082F02AtanReduced := by
  have hBridge1 : q11EdgeS002G027082F02AtanMagnitude = N3.frac (24612235970092742726989) (946214477550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (946214477550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946214477549999999999 rfl
  have hInt5 : (1 : Int) * 946214477550000000000 < (24612235970092742726989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23666021492542742726988 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G027082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24612235970092742726989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24612235970092742726989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 946214477550000000000 * (24612235970092742726989 : Int) = (946214477550000000000 : Int) * 1 * (24612235970092742726989 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G027082F02AtanMagnitude) = N3.frac (946214477550000000000) (24612235970092742726989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G027082F02AtanReduced = N3.frac (946214477550000000000) (24612235970092742726989) := rfl
  have hInt14 : (24612235970092742726989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24612235970092742726989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (946214477550000000000 : Int) * 24612235970092742726989 = (946214477550000000000 : Int) * 24612235970092742726989 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G027082F02AtanMagnitude) = q11EdgeS002G027082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G027082F02AtanIndex_exact : atIdx q11EdgeS002G027082F02AtanReduced = q11EdgeS002G027082F02AtanIndex := by
  have hBridge1 : q11EdgeS002G027082F02AtanReduced = N3.frac (946214477550000000000) (24612235970092742726989) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24612235970092742726989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24612235970092742726988 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (946214477550000000000 : Int) * 8 < (1 : Int) * 24612235970092742726989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17042520149692742726988 rfl
  have hBridge13 : q11EdgeS002G027082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G027082F02AtanIndex]
theorem q11EdgeS002G027082F02AtanRatio_exact : (q11EdgeS002G027082F02AtanReduced - (q11EdgeS002G027082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G027082F02AtanReduced * ((q11EdgeS002G027082F02AtanIndex : Rat) / 4)) = q11EdgeS002G027082F02AtanRatio := by
  have hBridge1 : q11EdgeS002G027082F02AtanReduced = N3.frac (946214477550000000000) (24612235970092742726989) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G027082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G027082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G027082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G027082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24612235970092742726989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24612235970092742726989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((946214477550000000000 : Int) * 1 - (0 : Int) * 24612235970092742726989) * (24612235970092742726989 : Int) = (946214477550000000000 : Int) * 24612235970092742726989 * 1 := rfl
  have hBridge16 : (q11EdgeS002G027082F02AtanReduced - ((q11EdgeS002G027082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (946214477550000000000) (24612235970092742726989) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24612235970092742726989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (946214477550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24612235970092742726989 * 1 := rfl
  have hBridge22 : (q11EdgeS002G027082F02AtanReduced * ((q11EdgeS002G027082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G027082F02AtanReduced * ((q11EdgeS002G027082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24612235970092742726989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24612235970092742726989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (946214477550000000000 : Int) * 1 * (24612235970092742726989 : Int) = (946214477550000000000 : Int) * 24612235970092742726989 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G027082F02AtanReduced - ((q11EdgeS002G027082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G027082F02AtanReduced * ((q11EdgeS002G027082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (946214477550000000000) (24612235970092742726989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G027082F02AtanRatio = N3.frac (946214477550000000000) (24612235970092742726989) := rfl
  have hInt35 : (24612235970092742726989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24612235970092742726989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (946214477550000000000 : Int) * 24612235970092742726989 = (946214477550000000000 : Int) * 24612235970092742726989 := rfl
  have hBridge38 : ((q11EdgeS002G027082F02AtanReduced - ((q11EdgeS002G027082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G027082F02AtanReduced * ((q11EdgeS002G027082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G027082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G027082F02AtanDown_exact : rdn q11EdgeS002G027082F02AtanRatio = q11EdgeS002G027082F02AtanDown := by
  have hBridge1 : q11EdgeS002G027082F02AtanRatio = N3.frac (946214477550000000000) (24612235970092742726989) := rfl
  have hInt2 : 0 < (24612235970092742726989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (42270593443 : Int) * 24612235970092742726989 ≤ (946214477550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21246873611452837466873 rfl
  have hInt4 : (946214477550000000000 : Int) * 1099511627776 < ((42270593443 : Int)+1) * 24612235970092742726989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3365362358639905260115 rfl
  have hBridge5 : (rdn q11EdgeS002G027082F02AtanRatio) = N3.frac (42270593443) 1099511627776 := root129_rdn_cert (42270593443 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G027082F02AtanDown = N3.frac (42270593443) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42270593443 : Int) * 1099511627776 = (42270593443 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G027082F02AtanRatio) = q11EdgeS002G027082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G027082F02AtanUp_exact : rup q11EdgeS002G027082F02AtanRatio = q11EdgeS002G027082F02AtanUp := by
  have hBridge1 : q11EdgeS002G027082F02AtanRatio = N3.frac (946214477550000000000) (24612235970092742726989) := rfl
  have hInt2 : 0 < (24612235970092742726989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((42270593444 : Int)-1) * 24612235970092742726989 < (946214477550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21246873611452837466872 rfl
  have hInt4 : (946214477550000000000 : Int) * 1099511627776 ≤ (42270593444 : Int) * 24612235970092742726989 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3365362358639905260116 rfl
  have hBridge5 : (rup q11EdgeS002G027082F02AtanRatio) = N3.frac (42270593444) 1099511627776 := root129_rup_cert (42270593444 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G027082F02AtanUp = N3.frac (10567648361) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42270593444 : Int) * 274877906944 = (10567648361 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G027082F02AtanRatio) = q11EdgeS002G027082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G027082F02AtanH0 : Rat := ((8943091573264750262229168336355233422891150782434160049214491605338422565592244109292781490479192749615712556142861784272333 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G027082F02AtanH1 : Rat := ((2464879527171584763496487858093063776358492265837799427117832920041366588559805567887700495138377243 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G027082F02AtanH2 : Rat := ((1223133849349031479806263400094628468629967432788505259277378415364597457213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G027082F02AtanH3 : Rat := ((144522534581492001206368258394334728659142778416239 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G027082F02AtanH4 : Rat := ((13282102788130710370419695 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G027082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G027082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G027082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G027082F02AtanP1 : Rat := ((1786803070023394594249 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G027082F02AtanP2 : Rat := ((3192665211045027965651582395900075343874001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G027082F02AtanP3 : Rat := ((5704664000652144984447398357877486716722244223801531401175220249 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G027082F02AtanP4 : Rat := ((10193111149817192959917847642671119249389739010967947485169805924274691149478563748001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G027082F02AtanP5 : Rat := ((18213082295583054019048528195538436241119373264686458623125790388958093223654609423180735569877764079846249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G027082F02AtanP6 : Rat := ((32543191360336536031540559692425527212806614233762631322329653442859570147609351217822383477489673626255654918359779833659622001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G027082F02AtanH6_exact : hsum (-q11EdgeS002G027082F02AtanDown ^ 2) 6 0 = q11EdgeS002G027082F02AtanH6 := by
  have hBridge1 : q11EdgeS002G027082F02AtanDown = N3.frac (42270593443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42270593443 : Int) * (42270593443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1786803070023394594249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082F02AtanDown * q11EdgeS002G027082F02AtanDown) = N3.frac (1786803070023394594249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F02AtanDown ^ 2) = (q11EdgeS002G027082F02AtanDown * q11EdgeS002G027082F02AtanDown) := pow_two q11EdgeS002G027082F02AtanDown
  have hBridge8 : (q11EdgeS002G027082F02AtanDown ^ 2) = N3.frac (1786803070023394594249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082F02AtanDown ^ 2)) = N3.frac (-1786803070023394594249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1786803070023394594249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G027082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G027082F02AtanH5_exact : hsum (-q11EdgeS002G027082F02AtanDown ^ 2) 5 1 = q11EdgeS002G027082F02AtanH5 := by
  have hBridge1 : q11EdgeS002G027082F02AtanDown = N3.frac (42270593443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42270593443 : Int) * (42270593443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1786803070023394594249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082F02AtanDown * q11EdgeS002G027082F02AtanDown) = N3.frac (1786803070023394594249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F02AtanDown ^ 2) = (q11EdgeS002G027082F02AtanDown * q11EdgeS002G027082F02AtanDown) := pow_two q11EdgeS002G027082F02AtanDown
  have hBridge8 : (q11EdgeS002G027082F02AtanDown ^ 2) = N3.frac (1786803070023394594249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082F02AtanDown ^ 2)) = N3.frac (-1786803070023394594249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1786803070023394594249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1786803070023394594249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G027082F02AtanDown ^ 2)) * q11EdgeS002G027082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G027082F02AtanDown ^ 2)) * q11EdgeS002G027082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G027082F02AtanDown ^ 2)) * q11EdgeS002G027082F02AtanH6)) = q11EdgeS002G027082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082F02AtanDown ^ 2) 5 0 q11EdgeS002G027082F02AtanH6 q11EdgeS002G027082F02AtanH5 q11EdgeS002G027082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7e907dd9641fbbe4 : q11EdgeS002G027082F02AtanH4 = N3.frac (13282102788130710370419695) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G027082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F02AtanH4_exact : hsum (-q11EdgeS002G027082F02AtanDown ^ 2) 4 2 = q11EdgeS002G027082F02AtanH4 := by
  have hBridge1 : q11EdgeS002G027082F02AtanDown = N3.frac (42270593443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42270593443 : Int) * (42270593443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1786803070023394594249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082F02AtanDown * q11EdgeS002G027082F02AtanDown) = N3.frac (1786803070023394594249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F02AtanDown ^ 2) = (q11EdgeS002G027082F02AtanDown * q11EdgeS002G027082F02AtanDown) := pow_two q11EdgeS002G027082F02AtanDown
  have hBridge8 : (q11EdgeS002G027082F02AtanDown ^ 2) = N3.frac (1786803070023394594249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082F02AtanDown ^ 2)) = N3.frac (-1786803070023394594249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1786803070023394594249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082F02AtanH4 = N3.frac (13282102788130710370419695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7e907dd9641fbbe4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1786803070023394594249 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1786803070023394594249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G027082F02AtanDown ^ 2)) * q11EdgeS002G027082F02AtanH5) = N3.frac (-1786803070023394594249) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1786803070023394594249 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13282102788130710370419695 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G027082F02AtanDown ^ 2)) * q11EdgeS002G027082F02AtanH5)) = N3.frac (13282102788130710370419695) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13282102788130710370419695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13282102788130710370419695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G027082F02AtanDown ^ 2)) * q11EdgeS002G027082F02AtanH5)) = q11EdgeS002G027082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082F02AtanDown ^ 2) 4 1 q11EdgeS002G027082F02AtanH5 q11EdgeS002G027082F02AtanH4 q11EdgeS002G027082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1c8d1b2b31644953 : q11EdgeS002G027082F02AtanH3 = N3.frac (144522534581492001206368258394334728659142778416239) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G027082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F02AtanH3_exact : hsum (-q11EdgeS002G027082F02AtanDown ^ 2) 3 3 = q11EdgeS002G027082F02AtanH3 := by
  have hBridge1 : q11EdgeS002G027082F02AtanDown = N3.frac (42270593443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42270593443 : Int) * (42270593443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1786803070023394594249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082F02AtanDown * q11EdgeS002G027082F02AtanDown) = N3.frac (1786803070023394594249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F02AtanDown ^ 2) = (q11EdgeS002G027082F02AtanDown * q11EdgeS002G027082F02AtanDown) := pow_two q11EdgeS002G027082F02AtanDown
  have hBridge8 : (q11EdgeS002G027082F02AtanDown ^ 2) = N3.frac (1786803070023394594249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082F02AtanDown ^ 2)) = N3.frac (-1786803070023394594249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1786803070023394594249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082F02AtanH3 = N3.frac (144522534581492001206368258394334728659142778416239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1c8d1b2b31644953
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082F02AtanH4 = N3.frac (13282102788130710370419695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7e907dd9641fbbe4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1786803070023394594249 : Int) * (13282102788130710370419695 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-23732502038198242256648577796755755256363334055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082F02AtanDown ^ 2)) * q11EdgeS002G027082F02AtanH4) = N3.frac (-23732502038198242256648577796755755256363334055) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-23732502038198242256648577796755755256363334055 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144522534581492001206368258394334728659142778416239 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G027082F02AtanDown ^ 2)) * q11EdgeS002G027082F02AtanH4)) = N3.frac (144522534581492001206368258394334728659142778416239) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144522534581492001206368258394334728659142778416239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144522534581492001206368258394334728659142778416239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G027082F02AtanDown ^ 2)) * q11EdgeS002G027082F02AtanH4)) = q11EdgeS002G027082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082F02AtanDown ^ 2) 3 2 q11EdgeS002G027082F02AtanH4 q11EdgeS002G027082F02AtanH3 q11EdgeS002G027082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b1992af21588145c : q11EdgeS002G027082F02AtanH2 = N3.frac (1223133849349031479806263400094628468629967432788505259277378415364597457213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G027082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F02AtanH2_exact : hsum (-q11EdgeS002G027082F02AtanDown ^ 2) 2 4 = q11EdgeS002G027082F02AtanH2 := by
  have hBridge1 : q11EdgeS002G027082F02AtanDown = N3.frac (42270593443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42270593443 : Int) * (42270593443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1786803070023394594249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082F02AtanDown * q11EdgeS002G027082F02AtanDown) = N3.frac (1786803070023394594249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F02AtanDown ^ 2) = (q11EdgeS002G027082F02AtanDown * q11EdgeS002G027082F02AtanDown) := pow_two q11EdgeS002G027082F02AtanDown
  have hBridge8 : (q11EdgeS002G027082F02AtanDown ^ 2) = N3.frac (1786803070023394594249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082F02AtanDown ^ 2)) = N3.frac (-1786803070023394594249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1786803070023394594249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082F02AtanH2 = N3.frac (1223133849349031479806263400094628468629967432788505259277378415364597457213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b1992af21588145c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082F02AtanH3 = N3.frac (144522534581492001206368258394334728659142778416239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1c8d1b2b31644953
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1786803070023394594249 : Int) * (144522534581492001206368258394334728659142778416239 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-258233308477772118992353584042812567695781549259735740178936426237609511 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082F02AtanDown ^ 2)) * q11EdgeS002G027082F02AtanH3) = N3.frac (-258233308477772118992353584042812567695781549259735740178936426237609511) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-258233308477772118992353584042812567695781549259735740178936426237609511 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223133849349031479806263400094628468629967432788505259277378415364597457213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G027082F02AtanDown ^ 2)) * q11EdgeS002G027082F02AtanH3)) = N3.frac (1223133849349031479806263400094628468629967432788505259277378415364597457213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223133849349031479806263400094628468629967432788505259277378415364597457213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223133849349031479806263400094628468629967432788505259277378415364597457213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G027082F02AtanDown ^ 2)) * q11EdgeS002G027082F02AtanH3)) = q11EdgeS002G027082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082F02AtanDown ^ 2) 2 3 q11EdgeS002G027082F02AtanH3 q11EdgeS002G027082F02AtanH2 q11EdgeS002G027082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7c5a472515042521 : q11EdgeS002G027082F02AtanH1 = N3.frac (2464879527171584763496487858093063776358492265837799427117832920041366588559805567887700495138377243) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G027082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F02AtanH1_exact : hsum (-q11EdgeS002G027082F02AtanDown ^ 2) 1 5 = q11EdgeS002G027082F02AtanH1 := by
  have hBridge1 : q11EdgeS002G027082F02AtanDown = N3.frac (42270593443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42270593443 : Int) * (42270593443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1786803070023394594249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082F02AtanDown * q11EdgeS002G027082F02AtanDown) = N3.frac (1786803070023394594249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F02AtanDown ^ 2) = (q11EdgeS002G027082F02AtanDown * q11EdgeS002G027082F02AtanDown) := pow_two q11EdgeS002G027082F02AtanDown
  have hBridge8 : (q11EdgeS002G027082F02AtanDown ^ 2) = N3.frac (1786803070023394594249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082F02AtanDown ^ 2)) = N3.frac (-1786803070023394594249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1786803070023394594249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082F02AtanH1 = N3.frac (2464879527171584763496487858093063776358492265837799427117832920041366588559805567887700495138377243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7c5a472515042521
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082F02AtanH2 = N3.frac (1223133849349031479806263400094628468629967432788505259277378415364597457213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b1992af21588145c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1786803070023394594249 : Int) * (1223133849349031479806263400094628468629967432788505259277378415364597457213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2185499317066381669762212532768916007631457484134522171000136993297194716834267388820715273368037 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082F02AtanDown ^ 2)) * q11EdgeS002G027082F02AtanH2) = N3.frac (-2185499317066381669762212532768916007631457484134522171000136993297194716834267388820715273368037) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2185499317066381669762212532768916007631457484134522171000136993297194716834267388820715273368037 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464879527171584763496487858093063776358492265837799427117832920041366588559805567887700495138377243 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G027082F02AtanDown ^ 2)) * q11EdgeS002G027082F02AtanH2)) = N3.frac (2464879527171584763496487858093063776358492265837799427117832920041366588559805567887700495138377243) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464879527171584763496487858093063776358492265837799427117832920041366588559805567887700495138377243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464879527171584763496487858093063776358492265837799427117832920041366588559805567887700495138377243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G027082F02AtanDown ^ 2)) * q11EdgeS002G027082F02AtanH2)) = q11EdgeS002G027082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082F02AtanDown ^ 2) 1 4 q11EdgeS002G027082F02AtanH2 q11EdgeS002G027082F02AtanH1 q11EdgeS002G027082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8c5c4ac96dfc6b91 : q11EdgeS002G027082F02AtanH0 = N3.frac (8943091573264750262229168336355233422891150782434160049214491605338422565592244109292781490479192749615712556142861784272333) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G027082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F02AtanH0_exact : hsum (-q11EdgeS002G027082F02AtanDown ^ 2) 0 6 = q11EdgeS002G027082F02AtanH0 := by
  have hBridge1 : q11EdgeS002G027082F02AtanDown = N3.frac (42270593443) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42270593443 : Int) * (42270593443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1786803070023394594249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082F02AtanDown * q11EdgeS002G027082F02AtanDown) = N3.frac (1786803070023394594249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F02AtanDown ^ 2) = (q11EdgeS002G027082F02AtanDown * q11EdgeS002G027082F02AtanDown) := pow_two q11EdgeS002G027082F02AtanDown
  have hBridge8 : (q11EdgeS002G027082F02AtanDown ^ 2) = N3.frac (1786803070023394594249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082F02AtanDown ^ 2)) = N3.frac (-1786803070023394594249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1786803070023394594249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082F02AtanH0 = N3.frac (8943091573264750262229168336355233422891150782434160049214491605338422565592244109292781490479192749615712556142861784272333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8c5c4ac96dfc6b91
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082F02AtanH1 = N3.frac (2464879527171584763496487858093063776358492265837799427117832920041366588559805567887700495138377243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7c5a472515042521
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1786803070023394594249 : Int) * (2464879527171584763496487858093063776358492265837799427117832920041366588559805567887700495138377243 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-4404254306388000928591594635202721661279789719099422743743065074921444696110630098939658636484836309691934742708280275507 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082F02AtanDown ^ 2)) * q11EdgeS002G027082F02AtanH1) = N3.frac (-4404254306388000928591594635202721661279789719099422743743065074921444696110630098939658636484836309691934742708280275507) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-4404254306388000928591594635202721661279789719099422743743065074921444696110630098939658636484836309691934742708280275507 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8943091573264750262229168336355233422891150782434160049214491605338422565592244109292781490479192749615712556142861784272333 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G027082F02AtanDown ^ 2)) * q11EdgeS002G027082F02AtanH1)) = N3.frac (8943091573264750262229168336355233422891150782434160049214491605338422565592244109292781490479192749615712556142861784272333) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8943091573264750262229168336355233422891150782434160049214491605338422565592244109292781490479192749615712556142861784272333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8943091573264750262229168336355233422891150782434160049214491605338422565592244109292781490479192749615712556142861784272333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G027082F02AtanDown ^ 2)) * q11EdgeS002G027082F02AtanH1)) = q11EdgeS002G027082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082F02AtanDown ^ 2) 0 5 q11EdgeS002G027082F02AtanH1 q11EdgeS002G027082F02AtanH0 q11EdgeS002G027082F02AtanH1_exact hBridge33
theorem q11EdgeS002G027082F02AtanP0_exact : (q11EdgeS002G027082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G027082F02AtanP0 := by
  have hBridge1 : q11EdgeS002G027082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G027082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_af5688ace85180fd : q11EdgeS002G027082F02AtanP1 = N3.frac (1786803070023394594249) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G027082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F02AtanP1_exact : (q11EdgeS002G027082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G027082F02AtanP1 := by
  have hBridge1 : q11EdgeS002G027082F02AtanP1 = N3.frac (1786803070023394594249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_af5688ace85180fd
  have hBridge2 : q11EdgeS002G027082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G027082F02AtanDown = N3.frac (42270593443) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42270593443 : Int) * (42270593443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1786803070023394594249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082F02AtanDown * q11EdgeS002G027082F02AtanDown) = N3.frac (1786803070023394594249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F02AtanDown ^ 2) = (q11EdgeS002G027082F02AtanDown * q11EdgeS002G027082F02AtanDown) := pow_two q11EdgeS002G027082F02AtanDown
  have hBridge10 : (q11EdgeS002G027082F02AtanDown ^ 2) = N3.frac (1786803070023394594249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1786803070023394594249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1786803070023394594249 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082F02AtanP0 * (q11EdgeS002G027082F02AtanDown ^ 2)) = N3.frac (1786803070023394594249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1786803070023394594249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1786803070023394594249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082F02AtanP0 * (q11EdgeS002G027082F02AtanDown ^ 2)) = q11EdgeS002G027082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F02AtanDown ^ 2) 0 q11EdgeS002G027082F02AtanP0 q11EdgeS002G027082F02AtanP1 q11EdgeS002G027082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1db779b2c8c23c9c : q11EdgeS002G027082F02AtanP2 = N3.frac (3192665211045027965651582395900075343874001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G027082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F02AtanP2_exact : (q11EdgeS002G027082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G027082F02AtanP2 := by
  have hBridge1 : q11EdgeS002G027082F02AtanP2 = N3.frac (3192665211045027965651582395900075343874001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1db779b2c8c23c9c
  have hBridge2 : q11EdgeS002G027082F02AtanP1 = N3.frac (1786803070023394594249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_af5688ace85180fd
  have hBridge3 : q11EdgeS002G027082F02AtanDown = N3.frac (42270593443) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42270593443 : Int) * (42270593443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1786803070023394594249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082F02AtanDown * q11EdgeS002G027082F02AtanDown) = N3.frac (1786803070023394594249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F02AtanDown ^ 2) = (q11EdgeS002G027082F02AtanDown * q11EdgeS002G027082F02AtanDown) := pow_two q11EdgeS002G027082F02AtanDown
  have hBridge10 : (q11EdgeS002G027082F02AtanDown ^ 2) = N3.frac (1786803070023394594249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1786803070023394594249 : Int) * (1786803070023394594249 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3192665211045027965651582395900075343874001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082F02AtanP1 * (q11EdgeS002G027082F02AtanDown ^ 2)) = N3.frac (3192665211045027965651582395900075343874001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3192665211045027965651582395900075343874001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3192665211045027965651582395900075343874001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082F02AtanP1 * (q11EdgeS002G027082F02AtanDown ^ 2)) = q11EdgeS002G027082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F02AtanDown ^ 2) 1 q11EdgeS002G027082F02AtanP1 q11EdgeS002G027082F02AtanP2 q11EdgeS002G027082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bfb01179496849f2 : q11EdgeS002G027082F02AtanP3 = N3.frac (5704664000652144984447398357877486716722244223801531401175220249) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G027082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F02AtanP3_exact : (q11EdgeS002G027082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G027082F02AtanP3 := by
  have hBridge1 : q11EdgeS002G027082F02AtanP3 = N3.frac (5704664000652144984447398357877486716722244223801531401175220249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bfb01179496849f2
  have hBridge2 : q11EdgeS002G027082F02AtanP2 = N3.frac (3192665211045027965651582395900075343874001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1db779b2c8c23c9c
  have hBridge3 : q11EdgeS002G027082F02AtanDown = N3.frac (42270593443) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42270593443 : Int) * (42270593443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1786803070023394594249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082F02AtanDown * q11EdgeS002G027082F02AtanDown) = N3.frac (1786803070023394594249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F02AtanDown ^ 2) = (q11EdgeS002G027082F02AtanDown * q11EdgeS002G027082F02AtanDown) := pow_two q11EdgeS002G027082F02AtanDown
  have hBridge10 : (q11EdgeS002G027082F02AtanDown ^ 2) = N3.frac (1786803070023394594249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3192665211045027965651582395900075343874001 : Int) * (1786803070023394594249 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5704664000652144984447398357877486716722244223801531401175220249 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082F02AtanP2 * (q11EdgeS002G027082F02AtanDown ^ 2)) = N3.frac (5704664000652144984447398357877486716722244223801531401175220249) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5704664000652144984447398357877486716722244223801531401175220249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5704664000652144984447398357877486716722244223801531401175220249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082F02AtanP2 * (q11EdgeS002G027082F02AtanDown ^ 2)) = q11EdgeS002G027082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F02AtanDown ^ 2) 2 q11EdgeS002G027082F02AtanP2 q11EdgeS002G027082F02AtanP3 q11EdgeS002G027082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fd34497cc565a18a : q11EdgeS002G027082F02AtanP4 = N3.frac (10193111149817192959917847642671119249389739010967947485169805924274691149478563748001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G027082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F02AtanP4_exact : (q11EdgeS002G027082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G027082F02AtanP4 := by
  have hBridge1 : q11EdgeS002G027082F02AtanP4 = N3.frac (10193111149817192959917847642671119249389739010967947485169805924274691149478563748001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fd34497cc565a18a
  have hBridge2 : q11EdgeS002G027082F02AtanP3 = N3.frac (5704664000652144984447398357877486716722244223801531401175220249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bfb01179496849f2
  have hBridge3 : q11EdgeS002G027082F02AtanDown = N3.frac (42270593443) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42270593443 : Int) * (42270593443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1786803070023394594249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082F02AtanDown * q11EdgeS002G027082F02AtanDown) = N3.frac (1786803070023394594249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F02AtanDown ^ 2) = (q11EdgeS002G027082F02AtanDown * q11EdgeS002G027082F02AtanDown) := pow_two q11EdgeS002G027082F02AtanDown
  have hBridge10 : (q11EdgeS002G027082F02AtanDown ^ 2) = N3.frac (1786803070023394594249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5704664000652144984447398357877486716722244223801531401175220249 : Int) * (1786803070023394594249 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (10193111149817192959917847642671119249389739010967947485169805924274691149478563748001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082F02AtanP3 * (q11EdgeS002G027082F02AtanDown ^ 2)) = N3.frac (10193111149817192959917847642671119249389739010967947485169805924274691149478563748001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10193111149817192959917847642671119249389739010967947485169805924274691149478563748001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (10193111149817192959917847642671119249389739010967947485169805924274691149478563748001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082F02AtanP3 * (q11EdgeS002G027082F02AtanDown ^ 2)) = q11EdgeS002G027082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F02AtanDown ^ 2) 3 q11EdgeS002G027082F02AtanP3 q11EdgeS002G027082F02AtanP4 q11EdgeS002G027082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_68343ee5656326fd : q11EdgeS002G027082F02AtanP5 = N3.frac (18213082295583054019048528195538436241119373264686458623125790388958093223654609423180735569877764079846249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G027082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F02AtanP5_exact : (q11EdgeS002G027082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G027082F02AtanP5 := by
  have hBridge1 : q11EdgeS002G027082F02AtanP5 = N3.frac (18213082295583054019048528195538436241119373264686458623125790388958093223654609423180735569877764079846249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_68343ee5656326fd
  have hBridge2 : q11EdgeS002G027082F02AtanP4 = N3.frac (10193111149817192959917847642671119249389739010967947485169805924274691149478563748001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fd34497cc565a18a
  have hBridge3 : q11EdgeS002G027082F02AtanDown = N3.frac (42270593443) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42270593443 : Int) * (42270593443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1786803070023394594249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082F02AtanDown * q11EdgeS002G027082F02AtanDown) = N3.frac (1786803070023394594249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F02AtanDown ^ 2) = (q11EdgeS002G027082F02AtanDown * q11EdgeS002G027082F02AtanDown) := pow_two q11EdgeS002G027082F02AtanDown
  have hBridge10 : (q11EdgeS002G027082F02AtanDown ^ 2) = N3.frac (1786803070023394594249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10193111149817192959917847642671119249389739010967947485169805924274691149478563748001 : Int) * (1786803070023394594249 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (18213082295583054019048528195538436241119373264686458623125790388958093223654609423180735569877764079846249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082F02AtanP4 * (q11EdgeS002G027082F02AtanDown ^ 2)) = N3.frac (18213082295583054019048528195538436241119373264686458623125790388958093223654609423180735569877764079846249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18213082295583054019048528195538436241119373264686458623125790388958093223654609423180735569877764079846249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (18213082295583054019048528195538436241119373264686458623125790388958093223654609423180735569877764079846249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082F02AtanP4 * (q11EdgeS002G027082F02AtanDown ^ 2)) = q11EdgeS002G027082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F02AtanDown ^ 2) 4 q11EdgeS002G027082F02AtanP4 q11EdgeS002G027082F02AtanP5 q11EdgeS002G027082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_557ca2427d38353e : q11EdgeS002G027082F02AtanP6 = N3.frac (32543191360336536031540559692425527212806614233762631322329653442859570147609351217822383477489673626255654918359779833659622001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G027082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F02AtanP6_exact : (q11EdgeS002G027082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G027082F02AtanP6 := by
  have hBridge1 : q11EdgeS002G027082F02AtanP6 = N3.frac (32543191360336536031540559692425527212806614233762631322329653442859570147609351217822383477489673626255654918359779833659622001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_557ca2427d38353e
  have hBridge2 : q11EdgeS002G027082F02AtanP5 = N3.frac (18213082295583054019048528195538436241119373264686458623125790388958093223654609423180735569877764079846249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_68343ee5656326fd
  have hBridge3 : q11EdgeS002G027082F02AtanDown = N3.frac (42270593443) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42270593443 : Int) * (42270593443 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1786803070023394594249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082F02AtanDown * q11EdgeS002G027082F02AtanDown) = N3.frac (1786803070023394594249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F02AtanDown ^ 2) = (q11EdgeS002G027082F02AtanDown * q11EdgeS002G027082F02AtanDown) := pow_two q11EdgeS002G027082F02AtanDown
  have hBridge10 : (q11EdgeS002G027082F02AtanDown ^ 2) = N3.frac (1786803070023394594249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18213082295583054019048528195538436241119373264686458623125790388958093223654609423180735569877764079846249 : Int) * (1786803070023394594249 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (32543191360336536031540559692425527212806614233762631322329653442859570147609351217822383477489673626255654918359779833659622001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082F02AtanP5 * (q11EdgeS002G027082F02AtanDown ^ 2)) = N3.frac (32543191360336536031540559692425527212806614233762631322329653442859570147609351217822383477489673626255654918359779833659622001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32543191360336536031540559692425527212806614233762631322329653442859570147609351217822383477489673626255654918359779833659622001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (32543191360336536031540559692425527212806614233762631322329653442859570147609351217822383477489673626255654918359779833659622001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082F02AtanP5 * (q11EdgeS002G027082F02AtanDown ^ 2)) = q11EdgeS002G027082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F02AtanDown ^ 2) 5 q11EdgeS002G027082F02AtanP5 q11EdgeS002G027082F02AtanP6 q11EdgeS002G027082F02AtanP5_exact hBridge19
def q11EdgeS002G027082F02AtanSeries : QI := ⟨((457009971317188397065249999728128220108103676722827207452893772812344731431781850017172970226895667448052778981304556798814572884779078905124835186969325742729 : Rat) / (3465 * 2 ^ 520)), ((457009971328005256525406195772989554787785409695455686975431408578460161746823246120028127245670011105553830260764995198031121731224805800753508768928770151799 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS002G027082F02AtanShifted : QI := ⟨((457009971317188397065249999728128220108103676722827207452893772812344731431781850017172970226895667448052778981304556798814572884779078905124835186969325742729 : Rat) / (3465 * 2 ^ 520)), ((457009971328005256525406195772989554787785409695455686975431408578460161746823246120028127245670011105553830260764995198031121731224805800753508768928770151799 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS002G027082F02AtanPositive : QI := ⟨((347612041613296907797010971911910154359511095335995475025113595959899139327937016122226495373006762945252545579155119566797990822121719861142373941959098558761305342352276389 : Rat) / (66089630126953125 * 2 ^ 520)), ((347612041613503223019171740530984837383645015026025974450374790552443824947747519811383026227135725256215465275327648567685048663305848237690668825744479682038901291908088923 : Rat) / (66089630126953125 * 2 ^ 520))⟩
def q11EdgeS002G027082F02AtanValue : QI := ⟨((1684859039723 : Rat) / 1099511627776), ((1684859039725 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ba3b6fcadc0877b2 : q11EdgeS002G027082F02AtanSeries.lo = N3.frac (457009971317188397065249999728128220108103676722827207452893772812344731431781850017172970226895667448052778981304556798814572884779078905124835186969325742729) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e865f47a8fe49f2b : q11EdgeS002G027082F02AtanSeries.hi = N3.frac (457009971328005256525406195772989554787785409695455686975431408578460161746823246120028127245670011105553830260764995198031121731224805800753508768928770151799) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F02AtanSeries_exact : atser q11EdgeS002G027082F02AtanRatio = q11EdgeS002G027082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G027082F02AtanRatio q11EdgeS002G027082F02AtanDown q11EdgeS002G027082F02AtanUp q11EdgeS002G027082F02AtanH0 q11EdgeS002G027082F02AtanP6 q11EdgeS002G027082F02AtanSeries
    q11EdgeS002G027082F02AtanDown_exact q11EdgeS002G027082F02AtanUp_exact q11EdgeS002G027082F02AtanH0_exact q11EdgeS002G027082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082F02AtanDown = N3.frac (42270593443) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G027082F02AtanUp = N3.frac (10567648361) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G027082F02AtanH0 = N3.frac (8943091573264750262229168336355233422891150782434160049214491605338422565592244109292781490479192749615712556142861784272333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8c5c4ac96dfc6b91
  have hBridge7 : q11EdgeS002G027082F02AtanP6 = N3.frac (32543191360336536031540559692425527212806614233762631322329653442859570147609351217822383477489673626255654918359779833659622001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_557ca2427d38353e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (42270593443 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42270593443 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G027082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (42270593443 : Int) * (8943091573264750262229168336355233422891150782434160049214491605338422565592244109292781490479192749615712556142861784272333 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (378029788016993506537616813642080748444397124366685725355538646153196868697086751257926824638681531969839079945465222709517359836112519 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G027082F02AtanDown * q11EdgeS002G027082F02AtanH0) = N3.frac (378029788016993506537616813642080748444397124366685725355538646153196868697086751257926824638681531969839079945465222709517359836112519) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (42270593443 : Int) * (32543191360336536031540559692425527212806614233762631322329653442859570147609351217822383477489673626255654918359779833659622001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1375620011330535830248171623723192587367481333256717152792094268306202121051334383713566907762206536086212319433689609751616048449329139443 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G027082F02AtanDown * q11EdgeS002G027082F02AtanP6) = N3.frac (1375620011330535830248171623723192587367481333256717152792094268306202121051334383713566907762206536086212319433689609751616048449329139443) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1375620011330535830248171623723192587367481333256717152792094268306202121051334383713566907762206536086212319433689609751616048449329139443 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (105816923948502756172936278747937891335960102558209011753238020638938624696256491054889762135554348929708639956437662288585849880717626111 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G027082F02AtanDown * q11EdgeS002G027082F02AtanP6) / (13 : Rat)) = N3.frac (105816923948502756172936278747937891335960102558209011753238020638938624696256491054889762135554348929708639956437662288585849880717626111) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((378029788016993506537616813642080748444397124366685725355538646153196868697086751257926824638681531969839079945465222709517359836112519 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (105816923948502756172936278747937891335960102558209011753238020638938624696256491054889762135554348929708639956437662288585849880717626111 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (457009971317188397065249999728128220108103676722827207452893772812344731431781850017172970226895667448052778981304556798814572884779078905124835186969325742729 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G027082F02AtanDown * q11EdgeS002G027082F02AtanH0) - ((q11EdgeS002G027082F02AtanDown * q11EdgeS002G027082F02AtanP6) / (13 : Rat))) = N3.frac (457009971317188397065249999728128220108103676722827207452893772812344731431781850017172970226895667448052778981304556798814572884779078905124835186969325742729) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((378029788016993506537616813642080748444397124366685725355538646153196868697086751257926824638681531969839079945465222709517359836112519 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (105816923948502756172936278747937891335960102558209011753238020638938624696256491054889762135554348929708639956437662288585849880717626111 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (457009971317188397798561282691252320386552088446036794411097283540733182881721333045017639371953150458438830580696194881695447782892078565024774860342474691959 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G027082F02AtanDown * q11EdgeS002G027082F02AtanH0) + ((q11EdgeS002G027082F02AtanDown * q11EdgeS002G027082F02AtanP6) / (13 : Rat))) = N3.frac (457009971317188397798561282691252320386552088446036794411097283540733182881721333045017639371953150458438830580696194881695447782892078565024774860342474691959) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10567648361 : Int) * 1099511627776 - (42270593443 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G027082F02AtanUp - q11EdgeS002G027082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((457009971317188397798561282691252320386552088446036794411097283540733182881721333045017639371953150458438830580696194881695447782892078565024774860342474691959 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (457009971328005256525406195772989554787785409695455686975431408578460161746823246120028127245670011105553830260764995198031121731224805800753508768928770151799 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G027082F02AtanDown * q11EdgeS002G027082F02AtanH0) + ((q11EdgeS002G027082F02AtanDown * q11EdgeS002G027082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G027082F02AtanUp - q11EdgeS002G027082F02AtanDown)) = N3.frac (457009971328005256525406195772989554787785409695455686975431408578460161746823246120028127245670011105553830260764995198031121731224805800753508768928770151799) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G027082F02AtanSeries.lo = N3.frac (457009971317188397065249999728128220108103676722827207452893772812344731431781850017172970226895667448052778981304556798814572884779078905124835186969325742729) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ba3b6fcadc0877b2
  have hBridge52 : q11EdgeS002G027082F02AtanSeries.hi = N3.frac (457009971328005256525406195772989554787785409695455686975431408578460161746823246120028127245670011105553830260764995198031121731224805800753508768928770151799) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e865f47a8fe49f2b
  have hInt53 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (457009971317188397065249999728128220108103676722827207452893772812344731431781850017172970226895667448052778981304556798814572884779078905124835186969325742729 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (457009971317188397065249999728128220108103676722827207452893772812344731431781850017172970226895667448052778981304556798814572884779078905124835186969325742729 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G027082F02AtanDown * q11EdgeS002G027082F02AtanH0) - ((q11EdgeS002G027082F02AtanDown * q11EdgeS002G027082F02AtanP6) / (13 : Rat))) = q11EdgeS002G027082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (457009971328005256525406195772989554787785409695455686975431408578460161746823246120028127245670011105553830260764995198031121731224805800753508768928770151799 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (457009971328005256525406195772989554787785409695455686975431408578460161746823246120028127245670011105553830260764995198031121731224805800753508768928770151799 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G027082F02AtanDown * q11EdgeS002G027082F02AtanH0) + ((q11EdgeS002G027082F02AtanDown * q11EdgeS002G027082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G027082F02AtanUp - q11EdgeS002G027082F02AtanDown)) = q11EdgeS002G027082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d71df3733449e4c0 : q11EdgeS002G027082F02AtanShifted.lo = N3.frac (457009971317188397065249999728128220108103676722827207452893772812344731431781850017172970226895667448052778981304556798814572884779078905124835186969325742729) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_32667e2d1448607d : q11EdgeS002G027082F02AtanShifted.hi = N3.frac (457009971328005256525406195772989554787785409695455686975431408578460161746823246120028127245670011105553830260764995198031121731224805800753508768928770151799) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F02AtanShifted_exact : atanS q11EdgeS002G027082F02AtanReduced = q11EdgeS002G027082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G027082F02AtanReduced q11EdgeS002G027082F02AtanRatio q11EdgeS002G027082F02AtanIndex q11EdgeS002G027082F02AtanSeries q11EdgeS002G027082F02AtanShifted
    q11EdgeS002G027082F02AtanIndex_exact q11EdgeS002G027082F02AtanRatio_exact q11EdgeS002G027082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082F02AtanSeries.lo = N3.frac (457009971317188397065249999728128220108103676722827207452893772812344731431781850017172970226895667448052778981304556798814572884779078905124835186969325742729) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ba3b6fcadc0877b2
  have hBridge5 : q11EdgeS002G027082F02AtanSeries.hi = N3.frac (457009971328005256525406195772989554787785409695455686975431408578460161746823246120028127245670011105553830260764995198031121731224805800753508768928770151799) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e865f47a8fe49f2b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (457009971317188397065249999728128220108103676722827207452893772812344731431781850017172970226895667448052778981304556798814572884779078905124835186969325742729 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (457009971317188397065249999728128220108103676722827207452893772812344731431781850017172970226895667448052778981304556798814572884779078905124835186969325742729 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G027082F02AtanSeries.lo) = N3.frac (457009971317188397065249999728128220108103676722827207452893772812344731431781850017172970226895667448052778981304556798814572884779078905124835186969325742729) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (457009971328005256525406195772989554787785409695455686975431408578460161746823246120028127245670011105553830260764995198031121731224805800753508768928770151799 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (457009971328005256525406195772989554787785409695455686975431408578460161746823246120028127245670011105553830260764995198031121731224805800753508768928770151799 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G027082F02AtanSeries.hi) = N3.frac (457009971328005256525406195772989554787785409695455686975431408578460161746823246120028127245670011105553830260764995198031121731224805800753508768928770151799) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G027082F02AtanShifted.lo = N3.frac (457009971317188397065249999728128220108103676722827207452893772812344731431781850017172970226895667448052778981304556798814572884779078905124835186969325742729) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d71df3733449e4c0
  have hBridge17 : q11EdgeS002G027082F02AtanShifted.hi = N3.frac (457009971328005256525406195772989554787785409695455686975431408578460161746823246120028127245670011105553830260764995198031121731224805800753508768928770151799) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32667e2d1448607d
  have hInt18 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (457009971317188397065249999728128220108103676722827207452893772812344731431781850017172970226895667448052778981304556798814572884779078905124835186969325742729 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (457009971317188397065249999728128220108103676722827207452893772812344731431781850017172970226895667448052778981304556798814572884779078905124835186969325742729 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G027082F02AtanSeries.lo) = q11EdgeS002G027082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (457009971328005256525406195772989554787785409695455686975431408578460161746823246120028127245670011105553830260764995198031121731224805800753508768928770151799 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (457009971328005256525406195772989554787785409695455686975431408578460161746823246120028127245670011105553830260764995198031121731224805800753508768928770151799 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G027082F02AtanSeries.hi) = q11EdgeS002G027082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G027082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1c043368c8bb1019 : q11EdgeS002G027082F02AtanPositive.lo = N3.frac (347612041613296907797010971911910154359511095335995475025113595959899139327937016122226495373006762945252545579155119566797990822121719861142373941959098558761305342352276389) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5bc39067c558e664 : q11EdgeS002G027082F02AtanPositive.hi = N3.frac (347612041613503223019171740530984837383645015026025974450374790552443824947747519811383026227135725256215465275327648567685048663305848237690668825744479682038901291908088923) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F02AtanPositive_exact : atanP q11EdgeS002G027082F02AtanMagnitude = q11EdgeS002G027082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G027082F02AtanMagnitude q11EdgeS002G027082F02AtanReduced q11EdgeS002G027082F02AtanShifted q11EdgeS002G027082F02AtanPositive
    q11EdgeS002G027082F02AtanReduced_exact q11EdgeS002G027082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082F02AtanMagnitude = N3.frac (24612235970092742726989) (946214477550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (946214477550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946214477549999999999 rfl
  have hInt7 : (1 : Int) * 946214477550000000000 < (24612235970092742726989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23666021492542742726988 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G027082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G027082F02AtanShifted.lo = N3.frac (457009971317188397065249999728128220108103676722827207452893772812344731431781850017172970226895667448052778981304556798814572884779078905124835186969325742729) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d71df3733449e4c0
  have hBridge24 : q11EdgeS002G027082F02AtanShifted.hi = N3.frac (457009971328005256525406195772989554787785409695455686975431408578460161746823246120028127245670011105553830260764995198031121731224805800753508768928770151799) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32667e2d1448607d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (457009971328005256525406195772989554787785409695455686975431408578460161746823246120028127245670011105553830260764995198031121731224805800753508768928770151799 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (347612041613296907797010971911910154359511095335995475025113595959899139327937016122226495373006762945252545579155119566797990822121719861142373941959098558761305342352276389 : Int) * 100000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G027082F02AtanShifted.hi) = N3.frac (347612041613296907797010971911910154359511095335995475025113595959899139327937016122226495373006762945252545579155119566797990822121719861142373941959098558761305342352276389) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (457009971317188397065249999728128220108103676722827207452893772812344731431781850017172970226895667448052778981304556798814572884779078905124835186969325742729 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (347612041613503223019171740530984837383645015026025974450374790552443824947747519811383026227135725256215465275327648567685048663305848237690668825744479682038901291908088923 : Int) * 200000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G027082F02AtanShifted.lo) = N3.frac (347612041613503223019171740530984837383645015026025974450374790552443824947747519811383026227135725256215465275327648567685048663305848237690668825744479682038901291908088923) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G027082F02AtanPositive.lo = N3.frac (347612041613296907797010971911910154359511095335995475025113595959899139327937016122226495373006762945252545579155119566797990822121719861142373941959098558761305342352276389) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c043368c8bb1019
  have hBridge46 : q11EdgeS002G027082F02AtanPositive.hi = N3.frac (347612041613503223019171740530984837383645015026025974450374790552443824947747519811383026227135725256215465275327648567685048663305848237690668825744479682038901291908088923) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5bc39067c558e664
  have hInt47 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (347612041613296907797010971911910154359511095335995475025113595959899139327937016122226495373006762945252545579155119566797990822121719861142373941959098558761305342352276389 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (347612041613296907797010971911910154359511095335995475025113595959899139327937016122226495373006762945252545579155119566797990822121719861142373941959098558761305342352276389 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G027082F02AtanShifted.hi) = q11EdgeS002G027082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (347612041613503223019171740530984837383645015026025974450374790552443824947747519811383026227135725256215465275327648567685048663305848237690668825744479682038901291908088923 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (347612041613503223019171740530984837383645015026025974450374790552443824947747519811383026227135725256215465275327648567685048663305848237690668825744479682038901291908088923 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G027082F02AtanShifted.lo) = q11EdgeS002G027082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G027082F02AtanValue_exact : atanI q11EdgeS002G027082F02AtanArgument = q11EdgeS002G027082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G027082F02AtanArgument q11EdgeS002G027082F02AtanMagnitude q11EdgeS002G027082F02AtanPositive q11EdgeS002G027082F02AtanValue
    q11EdgeS002G027082F02AtanMagnitude_exact q11EdgeS002G027082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082F02AtanArgument = N3.frac (24612235970092742726989) (946214477550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (946214477550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946214477549999999999 rfl
  have hInt7 : (0 : Int) * 946214477550000000000 ≤ (24612235970092742726989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24612235970092742726989 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G027082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G027082F02AtanPositive.lo = N3.frac (347612041613296907797010971911910154359511095335995475025113595959899139327937016122226495373006762945252545579155119566797990822121719861142373941959098558761305342352276389) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c043368c8bb1019
  have hBridge10 : q11EdgeS002G027082F02AtanPositive.hi = N3.frac (347612041613503223019171740530984837383645015026025974450374790552443824947747519811383026227135725256215465275327648567685048663305848237690668825744479682038901291908088923) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5bc39067c558e664
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1684859039723 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) ≤ (347612041613296907797010971911910154359511095335995475025113595959899139327937016122226495373006762945252545579155119566797990822121719861142373941959098558761305342352276389 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 82801916688077575671944550139547718700040737523487317569503250961516489440756968611596033985306440110088001218554603634737428122924471743059335174207056812316365288441380864 rfl
  have hInt13 : (347612041613296907797010971911910154359511095335995475025113595959899139327937016122226495373006762945252545579155119566797990822121719861142373941959098558761305342352276389 : Int) * 1099511627776 < ((1684859039723 : Int)+1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 144044052439125055919969495850604902548572556267297072341688840847545582650086978041814583412878717980468445991485309286201327755705385995536331787736699987683634711558619135 rfl
  have hBridge14 : (rdn q11EdgeS002G027082F02AtanPositive.lo) = N3.frac (1684859039723) 1099511627776 := root129_rdn_cert (1684859039723 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1684859039725 : Int)-1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) < (347612041613503223019171740530984837383645015026025974450374790552443824947747519811383026227135725256215465275327648567685048663305848237690668825744479682038901291908088923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 82801933313828716406134918926115428452119225887871448073407519008480801276863381842688377739715807135760272708410605605624154878662585952580815699756146820452188709084725247 rfl
  have hInt17 : (347612041613503223019171740530984837383645015026025974450374790552443824947747519811383026227135725256215465275327648567685048663305848237690668825744479682038901291908088923 : Int) * 1099511627776 ≤ (1684859039725 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 144044035813373915185779127064037192796494067902912941837784572800581270813980564810722239658469350954796174501629307315314600999967271786014851262187609979547811290915274752 rfl
  have hBridge18 : (rup q11EdgeS002G027082F02AtanPositive.hi) = N3.frac (1684859039725) 1099511627776 := root129_rup_cert (1684859039725 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G027082F02AtanValue.lo = N3.frac (1684859039723) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G027082F02AtanValue.hi = N3.frac (1684859039725) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1684859039723 : Int) * 1099511627776 = (1684859039723 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G027082F02AtanPositive.lo) = q11EdgeS002G027082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1684859039725 : Int) * 1099511627776 = (1684859039725 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G027082F02AtanPositive.hi) = q11EdgeS002G027082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G027082F02 : EV := ⟨⟨((6789292001 : Rat) / 2147483648), ((434514688081 : Rat) / 137438953472)⟩, ⟨((3491473448971 : Rat) / 2199023255552), ((1745736724513 : Rat) / 1099511627776)⟩, ⟨((1684859039723 : Rat) / 1099511627776), ((1684859039725 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G027082F02AtU_exact : edge q11EdgeS002G027082F02U q11EdgeS002G027082Y = q11EdgeS002G027082F02 := by
  refine q11Edge082_exact q11EdgeS002G027082F02U q11EdgeS002G027082Y q11EdgeS002G027082F02LogArgument q11EdgeS002G027082F02AtanArgument q11EdgeS002G027082F02LogValue q11EdgeS002G027082F02AtanValue q11EdgeS002G027082F02
    q11EdgeS002G027082F02LogArgument_exact q11EdgeS002G027082F02AtanArgument_exact q11EdgeS002G027082F02LogValue_exact q11EdgeS002G027082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082F02U = N3.frac (24612235970092742726989) (5034145872028573805000) := rfl
  have hBridge5 : q11EdgeS002G027082Y = N3.frac (189242895510000000) (1006829174405714761) := rfl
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
  have hInt17 : 0 < (5034145872028573805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5034145872028573804999 rfl
  have hInt18 : (0 : Int) * 5034145872028573805000 ≤ (24612235970092742726989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24612235970092742726989 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G027082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006829174405714761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006829174405714760 rfl
  have hInt22 : (0 : Int) * 1006829174405714761 ≤ (189242895510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189242895510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G027082F02LogValue.lo = N3.frac (3491473448971) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G027082F02LogValue.hi = N3.frac (1745736724513) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3491473448971 : Int) * (2199023255552 : Int) = (3491473448971 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F02LogValue.lo) = N3.frac (3491473448971) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1745736724513 : Int) * (1099511627776 : Int) = (1745736724513 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F02LogValue.hi) = N3.frac (1745736724513) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G027082F02AtanValue.lo = N3.frac (1684859039723) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G027082F02AtanValue.hi = N3.frac (1684859039725) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3491473448971 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1292450193419 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F02LogValue.lo) - (1 : Rat)) = N3.frac (1292450193419) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11070203844431936343038608015360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24612235970092742726989 : Int) * (1292450193419 : Int) * (11070203844431936343038608015360000 : Int) = (31810089140020434436865138561485391 : Int) * 5034145872028573805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F02LogValue.lo) - (1 : Rat))) = N3.frac (31810089140020434436865138561485391) (11070203844431936343038608015360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8648596753462450267998912512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (189242895510000000 : Int) * (1684859039723 : Int) * (8648596753462450267998912512 : Int) = (2490996900026395533935390625 : Int) * 1006829174405714761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G027082Y * q11EdgeS002G027082F02AtanValue.lo) = N3.frac (2490996900026395533935390625) (8648596753462450267998912512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11070203844431936343038608015360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8648596753462450267998912512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11070203844431936343038608015360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((31810089140020434436865138561485391 : Int) * 8648596753462450267998912512 + (2490996900026395533935390625 : Int) * 11070203844431936343038608015360000) * (11070203844431936343038608015360000 : Int) = (34998565172054220720302438561485391 : Int) * 11070203844431936343038608015360000 * 8648596753462450267998912512 := rfl
  have hBridge57 : ((q11EdgeS002G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082F02AtanValue.lo)) = N3.frac (34998565172054220720302438561485391) (11070203844431936343038608015360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1745736724513 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (646225096737 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F02LogValue.hi) - (1 : Rat)) = N3.frac (646225096737) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5535101922215968171519304007680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24612235970092742726989 : Int) * (646225096737 : Int) * (5535101922215968171519304007680000 : Int) = (15905044570687053707610119705734893 : Int) * 5034145872028573805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F02LogValue.hi) - (1 : Rat))) = N3.frac (15905044570687053707610119705734893) (5535101922215968171519304007680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8648596753462450267998912512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (189242895510000000 : Int) * (1684859039725 : Int) * (8648596753462450267998912512 : Int) = (2490996900029352454177734375 : Int) * 1006829174405714761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G027082Y * q11EdgeS002G027082F02AtanValue.hi) = N3.frac (2490996900029352454177734375) (8648596753462450267998912512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5535101922215968171519304007680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8648596753462450267998912512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5535101922215968171519304007680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((15905044570687053707610119705734893 : Int) * 8648596753462450267998912512 + (2490996900029352454177734375 : Int) * 5535101922215968171519304007680000) * (5535101922215968171519304007680000 : Int) = (17499282586705839278283869705734893 : Int) * 5535101922215968171519304007680000 * 8648596753462450267998912512 := rfl
  have hBridge77 : ((q11EdgeS002G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082F02AtanValue.hi)) = N3.frac (17499282586705839278283869705734893) (5535101922215968171519304007680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11070203844431936343038608015360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3476117504512 : Int) * 11070203844431936343038608015360000 ≤ (34998565172054220720302438561485391 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3866502911516156137669953549500416 rfl
  have hInt80 : (34998565172054220720302438561485391 : Int) * 1099511627776 < ((3476117504512 : Int)+1) * 11070203844431936343038608015360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7203700932915780205368654465859583 rfl
  have hBridge81 : (rdn ((q11EdgeS002G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082F02AtanValue.lo))) = N3.frac (3476117504512) 1099511627776 := root129_rdn_cert (3476117504512 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5535101922215968171519304007680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3476117504648 : Int)-1) * 5535101922215968171519304007680000 < (17499282586705839278283869705734893 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 964829551276285990078201062227967 rfl
  have hInt84 : (17499282586705839278283869705734893 : Int) * 1099511627776 ≤ (3476117504648 : Int) * 5535101922215968171519304007680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4570272370939682181441102945452032 rfl
  have hBridge85 : (rup ((q11EdgeS002G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082F02AtanValue.hi))) = N3.frac (3476117504648) 1099511627776 := root129_rup_cert (3476117504648 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G027082F02.g.lo = N3.frac (6789292001) (2147483648) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3476117504512 : Int) * 2147483648 = (6789292001 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082F02AtanValue.lo))) = q11EdgeS002G027082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G027082F02.g.hi = N3.frac (434514688081) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3476117504648 : Int) * 137438953472 = (434514688081 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082F02AtanValue.hi))) = q11EdgeS002G027082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G027082F02.l.lo = N3.frac (3491473448971) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3491473448971 : Int) * 2199023255552 = (3491473448971 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F02LogValue.lo) = q11EdgeS002G027082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G027082F02.l.hi = N3.frac (1745736724513) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1745736724513 : Int) * 1099511627776 = (1745736724513 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F02LogValue.hi) = q11EdgeS002G027082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G027082F02.a.lo = N3.frac (1684859039723) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1684859039723 : Int) * 1099511627776 = (1684859039723 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G027082F02AtanValue.lo = q11EdgeS002G027082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G027082F02.a.hi = N3.frac (1684859039725) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1684859039725 : Int) * 1099511627776 = (1684859039725 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G027082F02AtanValue.hi = q11EdgeS002G027082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G027082F02_exact : edge (q11EdgeS002G027082X + frequencyEdge 2) q11EdgeS002G027082Y = q11EdgeS002G027082F02 := by
  rw [q11EdgeS002G027082F02U_exact]
  exact q11EdgeS002G027082F02AtU_exact

end Li2Lean.P0.Q11Data
end
