/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G016.Coordinates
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
def q11EdgeS000G016082F04U : Rat := ((34535483640992351981461 : Rat) / 5000800873831521445000)
def q11EdgeS000G016082F04LogArgument : Rat := ((1192720629629549768891343160051189572887694521 : Rat) / 25008009379714108465839870883494888025000000)
def q11EdgeS000G016082F04AtanArgument : Rat := ((34535483640992351981461 : Rat) / 144911394650000000000)
theorem q11EdgeS000G016082F04U_exact : q11EdgeS000G016082X + frequencyEdge 4 = q11EdgeS000G016082F04U := by
  have hBridge1 : q11EdgeS000G016082X = N3.frac (12031879708750505478961) (5000800873831521445000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031879708750505478961 : Int) * 2 + (9 : Int) * 5000800873831521445000) * (5000800873831521445000 : Int) = (34535483640992351981461 : Int) * 5000800873831521445000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G016082X + frequencyEdge 4) = N3.frac (34535483640992351981461) (5000800873831521445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G016082F04U = N3.frac (34535483640992351981461) (5000800873831521445000) := rfl
  have hInt9 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34535483640992351981461 : Int) * 5000800873831521445000 = (34535483640992351981461 : Int) * 5000800873831521445000 := rfl
  have hBridge12 : (q11EdgeS000G016082X + frequencyEdge 4) = q11EdgeS000G016082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G016082F04LogArgument_exact : q11EdgeS000G016082F04U ^ 2 + q11EdgeS000G016082Y ^ 2 = q11EdgeS000G016082F04LogArgument := by
  have hBridge1 : q11EdgeS000G016082F04U = N3.frac (34535483640992351981461) (5000800873831521445000) := rfl
  have hInt2 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34535483640992351981461 : Int) * (34535483640992351981461 : Int) * (25008009379714108465839870883494888025000000 : Int) = (1192699630317250360842720660051189572887694521 : Int) * 5000800873831521445000 * 5000800873831521445000 := rfl
  have hBridge6 : (q11EdgeS000G016082F04U * q11EdgeS000G016082F04U) = N3.frac (1192699630317250360842720660051189572887694521) (25008009379714108465839870883494888025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F04U ^ 2) = (q11EdgeS000G016082F04U * q11EdgeS000G016082F04U) := pow_two q11EdgeS000G016082F04U
  have hBridge8 : (q11EdgeS000G016082F04U ^ 2) = N3.frac (1192699630317250360842720660051189572887694521) (25008009379714108465839870883494888025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082Y = N3.frac (28982278930000000) (1000160174766304289) := rfl
  have hInt10 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000320375188564338633594835339795521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28982278930000000 : Int) * (28982278930000000 : Int) * (1000320375188564338633594835339795521 : Int) = (839972491976321944900000000000000 : Int) * 1000160174766304289 * 1000160174766304289 := rfl
  have hBridge14 : (q11EdgeS000G016082Y * q11EdgeS000G016082Y) = N3.frac (839972491976321944900000000000000) (1000320375188564338633594835339795521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G016082Y ^ 2) = (q11EdgeS000G016082Y * q11EdgeS000G016082Y) := pow_two q11EdgeS000G016082Y
  have hBridge16 : (q11EdgeS000G016082Y ^ 2) = N3.frac (839972491976321944900000000000000) (1000320375188564338633594835339795521) := hBridge15.trans hBridge14
  have hInt17 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000320375188564338633594835339795521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1192699630317250360842720660051189572887694521 : Int) * 1000320375188564338633594835339795521 + (839972491976321944900000000000000 : Int) * 25008009379714108465839870883494888025000000) * (25008009379714108465839870883494888025000000 : Int) = (1192720629629549768891343160051189572887694521 : Int) * 25008009379714108465839870883494888025000000 * 1000320375188564338633594835339795521 := rfl
  have hBridge21 : ((q11EdgeS000G016082F04U ^ 2) + (q11EdgeS000G016082Y ^ 2)) = N3.frac (1192720629629549768891343160051189572887694521) (25008009379714108465839870883494888025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G016082F04LogArgument = N3.frac (1192720629629549768891343160051189572887694521) (25008009379714108465839870883494888025000000) := rfl
  have hInt23 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1192720629629549768891343160051189572887694521 : Int) * 25008009379714108465839870883494888025000000 = (1192720629629549768891343160051189572887694521 : Int) * 25008009379714108465839870883494888025000000 := rfl
  have hBridge26 : ((q11EdgeS000G016082F04U ^ 2) + (q11EdgeS000G016082Y ^ 2)) = q11EdgeS000G016082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G016082F04AtanArgument_exact : q11EdgeS000G016082F04U / q11EdgeS000G016082Y = q11EdgeS000G016082F04AtanArgument := by
  have hBridge1 : q11EdgeS000G016082F04U = N3.frac (34535483640992351981461) (5000800873831521445000) := rfl
  have hBridge2 : q11EdgeS000G016082Y = N3.frac (28982278930000000) (1000160174766304289) := rfl
  have hInt3 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28982278930000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34535483640992351981461 : Int) * 1000160174766304289 * (144911394650000000000 : Int) = (34535483640992351981461 : Int) * 5000800873831521445000 * (28982278930000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G016082F04U / q11EdgeS000G016082Y) = N3.frac (34535483640992351981461) (144911394650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G016082F04AtanArgument = N3.frac (34535483640992351981461) (144911394650000000000) := rfl
  have hInt10 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34535483640992351981461 : Int) * 144911394650000000000 = (34535483640992351981461 : Int) * 144911394650000000000 := rfl
  have hBridge13 : (q11EdgeS000G016082F04U / q11EdgeS000G016082Y) = q11EdgeS000G016082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G016082F04LogK : Int := 6
def q11EdgeS000G016082F04LogDown : Rat := ((819368870147 : Rat) / 1099511627776)
def q11EdgeS000G016082F04LogUp : Rat := ((204842217537 : Rat) / 274877906944)
def q11EdgeS000G016082F04LogY : Rat := ((-280142757629 : Rat) / 1918880497923)
theorem q11EdgeS000G016082F04LogK_exact : logRed q11EdgeS000G016082F04LogArgument = q11EdgeS000G016082F04LogK := by
  have hBridge1 : q11EdgeS000G016082F04LogArgument = N3.frac (1192720629629549768891343160051189572887694521) (25008009379714108465839870883494888025000000) := rfl
  have hInt2 : (25008009379714108465839870883494888025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10321641885752190997312952089909800843112119 : Int) * 1192720629629549768891343160051189572887694521 + (492275695432653588599810680735564901632542265 : Int) * 25008009379714108465839870883494888025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G016082F04LogArgument.num = (1192720629629549768891343160051189572887694521 : Int) ∧ q11EdgeS000G016082F04LogArgument.den = (25008009379714108465839870883494888025000000 : Nat) := N3.canonical hInt2 (-10321641885752190997312952089909800843112119) (492275695432653588599810680735564901632542265) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1192720629629549768891343160051189572887694521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1192720629629549768891343160051189572887694521 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1192720629629549768891343160051189572887694521 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25008009379714108465839870883494888025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25008009379714108465839870883494888025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25008009379714108465839870883494888025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (800256300150851470906875868271836416800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1192720629629549768891343160051189572887694521 : Int) * 1 * (800256300150851470906875868271836416800000000 : Int) = (1192720629629549768891343160051189572887694521 : Int) * 25008009379714108465839870883494888025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G016082F04LogArgument / pow2z (5 : Int)) = N3.frac (1192720629629549768891343160051189572887694521) (800256300150851470906875868271836416800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (800256300150851470906875868271836416800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800256300150851470906875868271836416799999999 rfl
  have hInt41 : (4 : Int) * 800256300150851470906875868271836416800000000 < (1192720629629549768891343160051189572887694521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 377136688285243423046526007066223051463083562 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G016082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G016082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G016082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1192720629629549768891343160051189572887694521 : Int) - (Nat.log2 25008009379714108465839870883494888025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G016082F04LogArgument (5) he hBridge42
theorem q11EdgeS000G016082F04LogDown_exact : rdn (q11EdgeS000G016082F04LogArgument / pow2z q11EdgeS000G016082F04LogK) = q11EdgeS000G016082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G016082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G016082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G016082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082F04LogArgument = N3.frac (1192720629629549768891343160051189572887694521) (25008009379714108465839870883494888025000000) := rfl
  have hInt10 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1600512600301702941813751736543672833600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1192720629629549768891343160051189572887694521 : Int) * 1 * (1600512600301702941813751736543672833600000000 : Int) = (1192720629629549768891343160051189572887694521 : Int) * 25008009379714108465839870883494888025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082F04LogArgument / pow2z q11EdgeS000G016082F04LogK) = N3.frac (1192720629629549768891343160051189572887694521) (1600512600301702941813751736543672833600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1600512600301702941813751736543672833600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (819368870147 : Int) * 1600512600301702941813751736543672833600000000 ≤ (1192720629629549768891343160051189572887694521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 758531509765481503938722182457261085346615296 rfl
  have hInt18 : (1192720629629549768891343160051189572887694521 : Int) * 1099511627776 < ((819368870147 : Int)+1) * 1600512600301702941813751736543672833600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 841981090536221437875029554086411748253384703 rfl
  have hBridge19 : (rdn (q11EdgeS000G016082F04LogArgument / pow2z q11EdgeS000G016082F04LogK)) = N3.frac (819368870147) 1099511627776 := root129_rdn_cert (819368870147 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G016082F04LogDown = N3.frac (819368870147) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819368870147 : Int) * 1099511627776 = (819368870147 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G016082F04LogArgument / pow2z q11EdgeS000G016082F04LogK)) = q11EdgeS000G016082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G016082F04LogUp_exact : rup (q11EdgeS000G016082F04LogArgument / pow2z q11EdgeS000G016082F04LogK) = q11EdgeS000G016082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G016082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G016082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G016082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082F04LogArgument = N3.frac (1192720629629549768891343160051189572887694521) (25008009379714108465839870883494888025000000) := rfl
  have hInt10 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1600512600301702941813751736543672833600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1192720629629549768891343160051189572887694521 : Int) * 1 * (1600512600301702941813751736543672833600000000 : Int) = (1192720629629549768891343160051189572887694521 : Int) * 25008009379714108465839870883494888025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082F04LogArgument / pow2z q11EdgeS000G016082F04LogK) = N3.frac (1192720629629549768891343160051189572887694521) (1600512600301702941813751736543672833600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1600512600301702941813751736543672833600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((819368870148 : Int)-1) * 1600512600301702941813751736543672833600000000 < (1192720629629549768891343160051189572887694521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 758531509765481503938722182457261085346615295 rfl
  have hInt18 : (1192720629629549768891343160051189572887694521 : Int) * 1099511627776 ≤ (819368870148 : Int) * 1600512600301702941813751736543672833600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 841981090536221437875029554086411748253384704 rfl
  have hBridge19 : (rup (q11EdgeS000G016082F04LogArgument / pow2z q11EdgeS000G016082F04LogK)) = N3.frac (819368870148) 1099511627776 := root129_rup_cert (819368870148 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G016082F04LogUp = N3.frac (204842217537) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819368870148 : Int) * 274877906944 = (204842217537 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G016082F04LogArgument / pow2z q11EdgeS000G016082F04LogK)) = q11EdgeS000G016082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G016082F04LogY_exact : logCoordinate q11EdgeS000G016082F04LogDown = q11EdgeS000G016082F04LogY := by
  have hBridge1 : q11EdgeS000G016082F04LogDown = N3.frac (819368870147) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((819368870147 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-280142757629 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G016082F04LogDown - (1 : Rat)) = N3.frac (-280142757629) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((819368870147 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1918880497923 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G016082F04LogDown + (1 : Rat)) = N3.frac (1918880497923) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1918880497923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1918880497923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-280142757629 : Int) * 1099511627776 * (1918880497923 : Int) = (-280142757629 : Int) * 1099511627776 * (1918880497923 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G016082F04LogDown - (1 : Rat)) / (q11EdgeS000G016082F04LogDown + (1 : Rat))) = N3.frac (-280142757629) (1918880497923) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G016082F04LogDown = ((q11EdgeS000G016082F04LogDown - (1 : Rat)) / (q11EdgeS000G016082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G016082F04LogDown = N3.frac (-280142757629) (1918880497923) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G016082F04LogY = N3.frac (-280142757629) (1918880497923) := rfl
  have hInt23 : (1918880497923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1918880497923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-280142757629 : Int) * 1918880497923 = (-280142757629 : Int) * 1918880497923 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G016082F04LogDown = q11EdgeS000G016082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G016082F04LogH0 : Rat := ((4165948044095525923216523342828337595426498465897875748538678987952472307550896864936271663700159721140698014671458024231956 : Rat) / 4136180381440688755960494343678498805592554760695908748876751684903627809402497822150872891238861810620914035557485505192855)
def q11EdgeS000G016082F04LogH1 : Rat := ((379302702120749566671400595128206397128169130767165673689766363188591598260243602874619806005679061 : Rat) / 1123320312984654132839506048179264889184423195280347145638126622847693133399610741089754169982862495)
def q11EdgeS000G016082F04LogH2 : Rat := ((61959734743698086068750561595953522386423011998447113993567427631428113056 : Rat) / 305075796796952566714513636105127079351262238399985955149481438646374391655)
def q11EdgeS000G016082F04LogH3 : Rat := ((16850231060816712705623680753705864888858704844015 : Rat) / 115995176978157020229578027151970476218394480123573)
def q11EdgeS000G016082F04LogH4 : Rat := ((508758588892212965676148 : Rat) / 4500347335377936053383691)
def q11EdgeS000G016082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G016082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G016082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G016082F04LogP1 : Rat := ((78479964651980637701641 : Rat) / 3682102365309220407313929)
def q11EdgeS000G016082F04LogP2 : Rat := ((6159104851776130376122408779686461742934092881 : Rat) / 13557877828615755611249379796983562155396757417041)
def q11EdgeS000G016082F04LogP3 : Rat := ((483366331055233156909665651947471008260119869695825113345565060117721 : Rat) / 49921494021319510916920413180838976621115639010906792660824235414861264089)
def q11EdgeS000G016082F04LogP4 : Rat := ((37934572575172268930770343330283665280285066211953765892935684610583717215434646914334880161 : Rat) / 183816051215670676282828262429334254593814704682238623831693447375077058192663575814687045997195681)
def q11EdgeS000G016082F04LogP5 : Rat := ((2977103914787513777985172755263705451026501850790350118323307826000497853378246911991229736812514898308282208044201 : Rat) / 676829516963021796429899074420117986369690779022966886179832093893320914265863279988324654929995569010695024000315809940649)
def q11EdgeS000G016082F04LogP6 : Rat := ((233643009997797257812995470859351878534334008412572585757066147233284991228575875141680216026267087765501885327043227029110128870378233841 : Rat) / 2492155565320639673098475355906236449483430141026048215416125107687450322999200839106406075244458492762843415120496886187565093602662271523000999921)
theorem q11EdgeS000G016082F04LogH6_exact : hsum (q11EdgeS000G016082F04LogY ^ 2) 6 0 = q11EdgeS000G016082F04LogH6 := by
  have hBridge1 : q11EdgeS000G016082F04LogY = N3.frac (-280142757629) (1918880497923) := rfl
  have hInt2 : (1918880497923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918880497923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682102365309220407313929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280142757629 : Int) * (-280142757629 : Int) * (3682102365309220407313929 : Int) = (78479964651980637701641 : Int) * 1918880497923 * 1918880497923 := rfl
  have hBridge6 : (q11EdgeS000G016082F04LogY * q11EdgeS000G016082F04LogY) = N3.frac (78479964651980637701641) (3682102365309220407313929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F04LogY ^ 2) = (q11EdgeS000G016082F04LogY * q11EdgeS000G016082F04LogY) := pow_two q11EdgeS000G016082F04LogY
  have hBridge8 : (q11EdgeS000G016082F04LogY ^ 2) = N3.frac (78479964651980637701641) (3682102365309220407313929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G016082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G016082F04LogH5_exact : hsum (q11EdgeS000G016082F04LogY ^ 2) 5 1 = q11EdgeS000G016082F04LogH5 := by
  have hBridge1 : q11EdgeS000G016082F04LogY = N3.frac (-280142757629) (1918880497923) := rfl
  have hInt2 : (1918880497923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918880497923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682102365309220407313929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280142757629 : Int) * (-280142757629 : Int) * (3682102365309220407313929 : Int) = (78479964651980637701641 : Int) * 1918880497923 * 1918880497923 := rfl
  have hBridge6 : (q11EdgeS000G016082F04LogY * q11EdgeS000G016082F04LogY) = N3.frac (78479964651980637701641) (3682102365309220407313929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F04LogY ^ 2) = (q11EdgeS000G016082F04LogY * q11EdgeS000G016082F04LogY) := pow_two q11EdgeS000G016082F04LogY
  have hBridge8 : (q11EdgeS000G016082F04LogY ^ 2) = N3.frac (78479964651980637701641) (3682102365309220407313929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3682102365309220407313929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78479964651980637701641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3682102365309220407313929 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G016082F04LogY ^ 2) * q11EdgeS000G016082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G016082F04LogY ^ 2) * q11EdgeS000G016082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G016082F04LogY ^ 2) * q11EdgeS000G016082F04LogH6)) = q11EdgeS000G016082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082F04LogY ^ 2) 5 0 q11EdgeS000G016082F04LogH6 q11EdgeS000G016082F04LogH5 q11EdgeS000G016082F04LogH6_exact hBridge32
theorem q11EdgeS000G016082F04LogH4_exact : hsum (q11EdgeS000G016082F04LogY ^ 2) 4 2 = q11EdgeS000G016082F04LogH4 := by
  have hBridge1 : q11EdgeS000G016082F04LogY = N3.frac (-280142757629) (1918880497923) := rfl
  have hInt2 : (1918880497923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918880497923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682102365309220407313929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280142757629 : Int) * (-280142757629 : Int) * (3682102365309220407313929 : Int) = (78479964651980637701641 : Int) * 1918880497923 * 1918880497923 := rfl
  have hBridge6 : (q11EdgeS000G016082F04LogY * q11EdgeS000G016082F04LogY) = N3.frac (78479964651980637701641) (3682102365309220407313929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F04LogY ^ 2) = (q11EdgeS000G016082F04LogY * q11EdgeS000G016082F04LogY) := pow_two q11EdgeS000G016082F04LogY
  have hBridge8 : (q11EdgeS000G016082F04LogY ^ 2) = N3.frac (78479964651980637701641) (3682102365309220407313929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082F04LogH4 = N3.frac (508758588892212965676148) (4500347335377936053383691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3682102365309220407313929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40503126018401424480453219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78479964651980637701641 : Int) * (1 : Int) * (40503126018401424480453219 : Int) = (78479964651980637701641 : Int) * 3682102365309220407313929 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G016082F04LogY ^ 2) * q11EdgeS000G016082F04LogH5) = N3.frac (78479964651980637701641) (40503126018401424480453219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40503126018401424480453219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4500347335377936053383691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40503126018401424480453219 + (78479964651980637701641 : Int) * 9) * (4500347335377936053383691 : Int) = (508758588892212965676148 : Int) * 9 * 40503126018401424480453219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G016082F04LogY ^ 2) * q11EdgeS000G016082F04LogH5)) = N3.frac (508758588892212965676148) (4500347335377936053383691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4500347335377936053383691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4500347335377936053383691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (508758588892212965676148 : Int) * 4500347335377936053383691 = (508758588892212965676148 : Int) * 4500347335377936053383691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G016082F04LogY ^ 2) * q11EdgeS000G016082F04LogH5)) = q11EdgeS000G016082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082F04LogY ^ 2) 4 1 q11EdgeS000G016082F04LogH5 q11EdgeS000G016082F04LogH4 q11EdgeS000G016082F04LogH5_exact hBridge32
theorem q11EdgeS000G016082F04LogH3_exact : hsum (q11EdgeS000G016082F04LogY ^ 2) 3 3 = q11EdgeS000G016082F04LogH3 := by
  have hBridge1 : q11EdgeS000G016082F04LogY = N3.frac (-280142757629) (1918880497923) := rfl
  have hInt2 : (1918880497923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918880497923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682102365309220407313929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280142757629 : Int) * (-280142757629 : Int) * (3682102365309220407313929 : Int) = (78479964651980637701641 : Int) * 1918880497923 * 1918880497923 := rfl
  have hBridge6 : (q11EdgeS000G016082F04LogY * q11EdgeS000G016082F04LogY) = N3.frac (78479964651980637701641) (3682102365309220407313929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F04LogY ^ 2) = (q11EdgeS000G016082F04LogY * q11EdgeS000G016082F04LogY) := pow_two q11EdgeS000G016082F04LogY
  have hBridge8 : (q11EdgeS000G016082F04LogY ^ 2) = N3.frac (78479964651980637701641) (3682102365309220407313929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082F04LogH3 = N3.frac (16850231060816712705623680753705864888858704844015) (115995176978157020229578027151970476218394480123573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082F04LogH4 = N3.frac (508758588892212965676148) (4500347335377936053383691) := rfl
  have hInt19 : (3682102365309220407313929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4500347335377936053383691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16570739568308145747082575307424353745484925731939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78479964651980637701641 : Int) * (508758588892212965676148 : Int) * (16570739568308145747082575307424353745484925731939 : Int) = (39927356072652422648729349468787306196254158868 : Int) * 3682102365309220407313929 * 4500347335377936053383691 := rfl
  have hBridge23 : ((q11EdgeS000G016082F04LogY ^ 2) * q11EdgeS000G016082F04LogH4) = N3.frac (39927356072652422648729349468787306196254158868) (16570739568308145747082575307424353745484925731939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16570739568308145747082575307424353745484925731939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (115995176978157020229578027151970476218394480123573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16570739568308145747082575307424353745484925731939 + (39927356072652422648729349468787306196254158868 : Int) * 7) * (115995176978157020229578027151970476218394480123573 : Int) = (16850231060816712705623680753705864888858704844015 : Int) * 7 * 16570739568308145747082575307424353745484925731939 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G016082F04LogY ^ 2) * q11EdgeS000G016082F04LogH4)) = N3.frac (16850231060816712705623680753705864888858704844015) (115995176978157020229578027151970476218394480123573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (115995176978157020229578027151970476218394480123573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (115995176978157020229578027151970476218394480123573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16850231060816712705623680753705864888858704844015 : Int) * 115995176978157020229578027151970476218394480123573 = (16850231060816712705623680753705864888858704844015 : Int) * 115995176978157020229578027151970476218394480123573 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G016082F04LogY ^ 2) * q11EdgeS000G016082F04LogH4)) = q11EdgeS000G016082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082F04LogY ^ 2) 3 2 q11EdgeS000G016082F04LogH4 q11EdgeS000G016082F04LogH3 q11EdgeS000G016082F04LogH4_exact hBridge32
theorem q11EdgeS000G016082F04LogH2_exact : hsum (q11EdgeS000G016082F04LogY ^ 2) 2 4 = q11EdgeS000G016082F04LogH2 := by
  have hBridge1 : q11EdgeS000G016082F04LogY = N3.frac (-280142757629) (1918880497923) := rfl
  have hInt2 : (1918880497923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918880497923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682102365309220407313929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280142757629 : Int) * (-280142757629 : Int) * (3682102365309220407313929 : Int) = (78479964651980637701641 : Int) * 1918880497923 * 1918880497923 := rfl
  have hBridge6 : (q11EdgeS000G016082F04LogY * q11EdgeS000G016082F04LogY) = N3.frac (78479964651980637701641) (3682102365309220407313929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F04LogY ^ 2) = (q11EdgeS000G016082F04LogY * q11EdgeS000G016082F04LogY) := pow_two q11EdgeS000G016082F04LogY
  have hBridge8 : (q11EdgeS000G016082F04LogY ^ 2) = N3.frac (78479964651980637701641) (3682102365309220407313929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082F04LogH2 = N3.frac (61959734743698086068750561595953522386423011998447113993567427631428113056) (305075796796952566714513636105127079351262238399985955149481438646374391655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082F04LogH3 = N3.frac (16850231060816712705623680753705864888858704844015) (115995176978157020229578027151970476218394480123573) := rfl
  have hInt19 : (3682102365309220407313929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (115995176978157020229578027151970476218394480123573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61015159359390513342902727221025415870252447679997191029896287729274878331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78479964651980637701641 : Int) * (16850231060816712705623680753705864888858704844015 : Int) * (61015159359390513342902727221025415870252447679997191029896287729274878331 : Int) = (188915076861514545169566874985621303234112863689984592734227980430646945 : Int) * 3682102365309220407313929 * 115995176978157020229578027151970476218394480123573 := rfl
  have hBridge23 : ((q11EdgeS000G016082F04LogY ^ 2) * q11EdgeS000G016082F04LogH3) = N3.frac (188915076861514545169566874985621303234112863689984592734227980430646945) (61015159359390513342902727221025415870252447679997191029896287729274878331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61015159359390513342902727221025415870252447679997191029896287729274878331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (305075796796952566714513636105127079351262238399985955149481438646374391655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61015159359390513342902727221025415870252447679997191029896287729274878331 + (188915076861514545169566874985621303234112863689984592734227980430646945 : Int) * 5) * (305075796796952566714513636105127079351262238399985955149481438646374391655 : Int) = (61959734743698086068750561595953522386423011998447113993567427631428113056 : Int) * 5 * 61015159359390513342902727221025415870252447679997191029896287729274878331 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G016082F04LogY ^ 2) * q11EdgeS000G016082F04LogH3)) = N3.frac (61959734743698086068750561595953522386423011998447113993567427631428113056) (305075796796952566714513636105127079351262238399985955149481438646374391655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (305075796796952566714513636105127079351262238399985955149481438646374391655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (305075796796952566714513636105127079351262238399985955149481438646374391655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61959734743698086068750561595953522386423011998447113993567427631428113056 : Int) * 305075796796952566714513636105127079351262238399985955149481438646374391655 = (61959734743698086068750561595953522386423011998447113993567427631428113056 : Int) * 305075796796952566714513636105127079351262238399985955149481438646374391655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G016082F04LogY ^ 2) * q11EdgeS000G016082F04LogH3)) = q11EdgeS000G016082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082F04LogY ^ 2) 2 3 q11EdgeS000G016082F04LogH3 q11EdgeS000G016082F04LogH2 q11EdgeS000G016082F04LogH3_exact hBridge32
theorem q11EdgeS000G016082F04LogH1_exact : hsum (q11EdgeS000G016082F04LogY ^ 2) 1 5 = q11EdgeS000G016082F04LogH1 := by
  have hBridge1 : q11EdgeS000G016082F04LogY = N3.frac (-280142757629) (1918880497923) := rfl
  have hInt2 : (1918880497923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918880497923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682102365309220407313929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280142757629 : Int) * (-280142757629 : Int) * (3682102365309220407313929 : Int) = (78479964651980637701641 : Int) * 1918880497923 * 1918880497923 := rfl
  have hBridge6 : (q11EdgeS000G016082F04LogY * q11EdgeS000G016082F04LogY) = N3.frac (78479964651980637701641) (3682102365309220407313929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F04LogY ^ 2) = (q11EdgeS000G016082F04LogY * q11EdgeS000G016082F04LogY) := pow_two q11EdgeS000G016082F04LogY
  have hBridge8 : (q11EdgeS000G016082F04LogY ^ 2) = N3.frac (78479964651980637701641) (3682102365309220407313929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082F04LogH1 = N3.frac (379302702120749566671400595128206397128169130767165673689766363188591598260243602874619806005679061) (1123320312984654132839506048179264889184423195280347145638126622847693133399610741089754169982862495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082F04LogH2 = N3.frac (61959734743698086068750561595953522386423011998447113993567427631428113056) (305075796796952566714513636105127079351262238399985955149481438646374391655) := rfl
  have hInt19 : (3682102365309220407313929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (305075796796952566714513636105127079351262238399985955149481438646374391655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1123320312984654132839506048179264889184423195280347145638126622847693133399610741089754169982862495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78479964651980637701641 : Int) * (61959734743698086068750561595953522386423011998447113993567427631428113056 : Int) * (1123320312984654132839506048179264889184423195280347145638126622847693133399610741089754169982862495 : Int) = (4862597792531522391565245735118100733361399007049958477057488906027220460373355844701749344724896 : Int) * 3682102365309220407313929 * 305075796796952566714513636105127079351262238399985955149481438646374391655 := rfl
  have hBridge23 : ((q11EdgeS000G016082F04LogY ^ 2) * q11EdgeS000G016082F04LogH2) = N3.frac (4862597792531522391565245735118100733361399007049958477057488906027220460373355844701749344724896) (1123320312984654132839506048179264889184423195280347145638126622847693133399610741089754169982862495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1123320312984654132839506048179264889184423195280347145638126622847693133399610741089754169982862495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1123320312984654132839506048179264889184423195280347145638126622847693133399610741089754169982862495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1123320312984654132839506048179264889184423195280347145638126622847693133399610741089754169982862495 + (4862597792531522391565245735118100733361399007049958477057488906027220460373355844701749344724896 : Int) * 3) * (1123320312984654132839506048179264889184423195280347145638126622847693133399610741089754169982862495 : Int) = (379302702120749566671400595128206397128169130767165673689766363188591598260243602874619806005679061 : Int) * 3 * 1123320312984654132839506048179264889184423195280347145638126622847693133399610741089754169982862495 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G016082F04LogY ^ 2) * q11EdgeS000G016082F04LogH2)) = N3.frac (379302702120749566671400595128206397128169130767165673689766363188591598260243602874619806005679061) (1123320312984654132839506048179264889184423195280347145638126622847693133399610741089754169982862495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1123320312984654132839506048179264889184423195280347145638126622847693133399610741089754169982862495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1123320312984654132839506048179264889184423195280347145638126622847693133399610741089754169982862495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (379302702120749566671400595128206397128169130767165673689766363188591598260243602874619806005679061 : Int) * 1123320312984654132839506048179264889184423195280347145638126622847693133399610741089754169982862495 = (379302702120749566671400595128206397128169130767165673689766363188591598260243602874619806005679061 : Int) * 1123320312984654132839506048179264889184423195280347145638126622847693133399610741089754169982862495 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G016082F04LogY ^ 2) * q11EdgeS000G016082F04LogH2)) = q11EdgeS000G016082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082F04LogY ^ 2) 1 4 q11EdgeS000G016082F04LogH2 q11EdgeS000G016082F04LogH1 q11EdgeS000G016082F04LogH2_exact hBridge32
theorem q11EdgeS000G016082F04LogH0_exact : hsum (q11EdgeS000G016082F04LogY ^ 2) 0 6 = q11EdgeS000G016082F04LogH0 := by
  have hBridge1 : q11EdgeS000G016082F04LogY = N3.frac (-280142757629) (1918880497923) := rfl
  have hInt2 : (1918880497923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918880497923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682102365309220407313929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280142757629 : Int) * (-280142757629 : Int) * (3682102365309220407313929 : Int) = (78479964651980637701641 : Int) * 1918880497923 * 1918880497923 := rfl
  have hBridge6 : (q11EdgeS000G016082F04LogY * q11EdgeS000G016082F04LogY) = N3.frac (78479964651980637701641) (3682102365309220407313929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F04LogY ^ 2) = (q11EdgeS000G016082F04LogY * q11EdgeS000G016082F04LogY) := pow_two q11EdgeS000G016082F04LogY
  have hBridge8 : (q11EdgeS000G016082F04LogY ^ 2) = N3.frac (78479964651980637701641) (3682102365309220407313929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082F04LogH0 = N3.frac (4165948044095525923216523342828337595426498465897875748538678987952472307550896864936271663700159721140698014671458024231956) (4136180381440688755960494343678498805592554760695908748876751684903627809402497822150872891238861810620914035557485505192855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082F04LogH1 = N3.frac (379302702120749566671400595128206397128169130767165673689766363188591598260243602874619806005679061) (1123320312984654132839506048179264889184423195280347145638126622847693133399610741089754169982862495) := rfl
  have hInt19 : (3682102365309220407313929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1123320312984654132839506048179264889184423195280347145638126622847693133399610741089754169982862495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4136180381440688755960494343678498805592554760695908748876751684903627809402497822150872891238861810620914035557485505192855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78479964651980637701641 : Int) * (379302702120749566671400595128206397128169130767165673689766363188591598260243602874619806005679061 : Int) * (4136180381440688755960494343678498805592554760695908748876751684903627809402497822150872891238861810620914035557485505192855 : Int) = (29767662654837167256028999149838789833943705201966999661927303048844498148399042785398772461297910519783979113972519039101 : Int) * 3682102365309220407313929 * 1123320312984654132839506048179264889184423195280347145638126622847693133399610741089754169982862495 := rfl
  have hBridge23 : ((q11EdgeS000G016082F04LogY ^ 2) * q11EdgeS000G016082F04LogH1) = N3.frac (29767662654837167256028999149838789833943705201966999661927303048844498148399042785398772461297910519783979113972519039101) (4136180381440688755960494343678498805592554760695908748876751684903627809402497822150872891238861810620914035557485505192855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4136180381440688755960494343678498805592554760695908748876751684903627809402497822150872891238861810620914035557485505192855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4136180381440688755960494343678498805592554760695908748876751684903627809402497822150872891238861810620914035557485505192855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4136180381440688755960494343678498805592554760695908748876751684903627809402497822150872891238861810620914035557485505192855 + (29767662654837167256028999149838789833943705201966999661927303048844498148399042785398772461297910519783979113972519039101 : Int) * 1) * (4136180381440688755960494343678498805592554760695908748876751684903627809402497822150872891238861810620914035557485505192855 : Int) = (4165948044095525923216523342828337595426498465897875748538678987952472307550896864936271663700159721140698014671458024231956 : Int) * 1 * 4136180381440688755960494343678498805592554760695908748876751684903627809402497822150872891238861810620914035557485505192855 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G016082F04LogY ^ 2) * q11EdgeS000G016082F04LogH1)) = N3.frac (4165948044095525923216523342828337595426498465897875748538678987952472307550896864936271663700159721140698014671458024231956) (4136180381440688755960494343678498805592554760695908748876751684903627809402497822150872891238861810620914035557485505192855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4136180381440688755960494343678498805592554760695908748876751684903627809402497822150872891238861810620914035557485505192855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4136180381440688755960494343678498805592554760695908748876751684903627809402497822150872891238861810620914035557485505192855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4165948044095525923216523342828337595426498465897875748538678987952472307550896864936271663700159721140698014671458024231956 : Int) * 4136180381440688755960494343678498805592554760695908748876751684903627809402497822150872891238861810620914035557485505192855 = (4165948044095525923216523342828337595426498465897875748538678987952472307550896864936271663700159721140698014671458024231956 : Int) * 4136180381440688755960494343678498805592554760695908748876751684903627809402497822150872891238861810620914035557485505192855 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G016082F04LogY ^ 2) * q11EdgeS000G016082F04LogH1)) = q11EdgeS000G016082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082F04LogY ^ 2) 0 5 q11EdgeS000G016082F04LogH1 q11EdgeS000G016082F04LogH0 q11EdgeS000G016082F04LogH1_exact hBridge32
theorem q11EdgeS000G016082F04LogP0_exact : (q11EdgeS000G016082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G016082F04LogP0 := by
  have hBridge1 : q11EdgeS000G016082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G016082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G016082F04LogP1_exact : (q11EdgeS000G016082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G016082F04LogP1 := by
  have hBridge1 : q11EdgeS000G016082F04LogP1 = N3.frac (78479964651980637701641) (3682102365309220407313929) := rfl
  have hBridge2 : q11EdgeS000G016082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G016082F04LogY = N3.frac (-280142757629) (1918880497923) := rfl
  have hInt4 : (1918880497923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918880497923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682102365309220407313929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280142757629 : Int) * (-280142757629 : Int) * (3682102365309220407313929 : Int) = (78479964651980637701641 : Int) * 1918880497923 * 1918880497923 := rfl
  have hBridge8 : (q11EdgeS000G016082F04LogY * q11EdgeS000G016082F04LogY) = N3.frac (78479964651980637701641) (3682102365309220407313929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F04LogY ^ 2) = (q11EdgeS000G016082F04LogY * q11EdgeS000G016082F04LogY) := pow_two q11EdgeS000G016082F04LogY
  have hBridge10 : (q11EdgeS000G016082F04LogY ^ 2) = N3.frac (78479964651980637701641) (3682102365309220407313929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682102365309220407313929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3682102365309220407313929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (78479964651980637701641 : Int) * (3682102365309220407313929 : Int) = (78479964651980637701641 : Int) * 1 * 3682102365309220407313929 := rfl
  have hBridge15 : (q11EdgeS000G016082F04LogP0 * (q11EdgeS000G016082F04LogY ^ 2)) = N3.frac (78479964651980637701641) (3682102365309220407313929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3682102365309220407313929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3682102365309220407313929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78479964651980637701641 : Int) * 3682102365309220407313929 = (78479964651980637701641 : Int) * 3682102365309220407313929 := rfl
  have hBridge19 : (q11EdgeS000G016082F04LogP0 * (q11EdgeS000G016082F04LogY ^ 2)) = q11EdgeS000G016082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F04LogY ^ 2) 0 q11EdgeS000G016082F04LogP0 q11EdgeS000G016082F04LogP1 q11EdgeS000G016082F04LogP0_exact hBridge19
theorem q11EdgeS000G016082F04LogP2_exact : (q11EdgeS000G016082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G016082F04LogP2 := by
  have hBridge1 : q11EdgeS000G016082F04LogP2 = N3.frac (6159104851776130376122408779686461742934092881) (13557877828615755611249379796983562155396757417041) := rfl
  have hBridge2 : q11EdgeS000G016082F04LogP1 = N3.frac (78479964651980637701641) (3682102365309220407313929) := rfl
  have hBridge3 : q11EdgeS000G016082F04LogY = N3.frac (-280142757629) (1918880497923) := rfl
  have hInt4 : (1918880497923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918880497923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682102365309220407313929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280142757629 : Int) * (-280142757629 : Int) * (3682102365309220407313929 : Int) = (78479964651980637701641 : Int) * 1918880497923 * 1918880497923 := rfl
  have hBridge8 : (q11EdgeS000G016082F04LogY * q11EdgeS000G016082F04LogY) = N3.frac (78479964651980637701641) (3682102365309220407313929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F04LogY ^ 2) = (q11EdgeS000G016082F04LogY * q11EdgeS000G016082F04LogY) := pow_two q11EdgeS000G016082F04LogY
  have hBridge10 : (q11EdgeS000G016082F04LogY ^ 2) = N3.frac (78479964651980637701641) (3682102365309220407313929) := hBridge9.trans hBridge8
  have hInt11 : (3682102365309220407313929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682102365309220407313929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13557877828615755611249379796983562155396757417041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78479964651980637701641 : Int) * (78479964651980637701641 : Int) * (13557877828615755611249379796983562155396757417041 : Int) = (6159104851776130376122408779686461742934092881 : Int) * 3682102365309220407313929 * 3682102365309220407313929 := rfl
  have hBridge15 : (q11EdgeS000G016082F04LogP1 * (q11EdgeS000G016082F04LogY ^ 2)) = N3.frac (6159104851776130376122408779686461742934092881) (13557877828615755611249379796983562155396757417041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13557877828615755611249379796983562155396757417041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13557877828615755611249379796983562155396757417041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6159104851776130376122408779686461742934092881 : Int) * 13557877828615755611249379796983562155396757417041 = (6159104851776130376122408779686461742934092881 : Int) * 13557877828615755611249379796983562155396757417041 := rfl
  have hBridge19 : (q11EdgeS000G016082F04LogP1 * (q11EdgeS000G016082F04LogY ^ 2)) = q11EdgeS000G016082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F04LogY ^ 2) 1 q11EdgeS000G016082F04LogP1 q11EdgeS000G016082F04LogP2 q11EdgeS000G016082F04LogP1_exact hBridge19
theorem q11EdgeS000G016082F04LogP3_exact : (q11EdgeS000G016082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G016082F04LogP3 := by
  have hBridge1 : q11EdgeS000G016082F04LogP3 = N3.frac (483366331055233156909665651947471008260119869695825113345565060117721) (49921494021319510916920413180838976621115639010906792660824235414861264089) := rfl
  have hBridge2 : q11EdgeS000G016082F04LogP2 = N3.frac (6159104851776130376122408779686461742934092881) (13557877828615755611249379796983562155396757417041) := rfl
  have hBridge3 : q11EdgeS000G016082F04LogY = N3.frac (-280142757629) (1918880497923) := rfl
  have hInt4 : (1918880497923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918880497923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682102365309220407313929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280142757629 : Int) * (-280142757629 : Int) * (3682102365309220407313929 : Int) = (78479964651980637701641 : Int) * 1918880497923 * 1918880497923 := rfl
  have hBridge8 : (q11EdgeS000G016082F04LogY * q11EdgeS000G016082F04LogY) = N3.frac (78479964651980637701641) (3682102365309220407313929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F04LogY ^ 2) = (q11EdgeS000G016082F04LogY * q11EdgeS000G016082F04LogY) := pow_two q11EdgeS000G016082F04LogY
  have hBridge10 : (q11EdgeS000G016082F04LogY ^ 2) = N3.frac (78479964651980637701641) (3682102365309220407313929) := hBridge9.trans hBridge8
  have hInt11 : (13557877828615755611249379796983562155396757417041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682102365309220407313929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49921494021319510916920413180838976621115639010906792660824235414861264089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6159104851776130376122408779686461742934092881 : Int) * (78479964651980637701641 : Int) * (49921494021319510916920413180838976621115639010906792660824235414861264089 : Int) = (483366331055233156909665651947471008260119869695825113345565060117721 : Int) * 13557877828615755611249379796983562155396757417041 * 3682102365309220407313929 := rfl
  have hBridge15 : (q11EdgeS000G016082F04LogP2 * (q11EdgeS000G016082F04LogY ^ 2)) = N3.frac (483366331055233156909665651947471008260119869695825113345565060117721) (49921494021319510916920413180838976621115639010906792660824235414861264089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49921494021319510916920413180838976621115639010906792660824235414861264089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49921494021319510916920413180838976621115639010906792660824235414861264089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (483366331055233156909665651947471008260119869695825113345565060117721 : Int) * 49921494021319510916920413180838976621115639010906792660824235414861264089 = (483366331055233156909665651947471008260119869695825113345565060117721 : Int) * 49921494021319510916920413180838976621115639010906792660824235414861264089 := rfl
  have hBridge19 : (q11EdgeS000G016082F04LogP2 * (q11EdgeS000G016082F04LogY ^ 2)) = q11EdgeS000G016082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F04LogY ^ 2) 2 q11EdgeS000G016082F04LogP2 q11EdgeS000G016082F04LogP3 q11EdgeS000G016082F04LogP2_exact hBridge19
theorem q11EdgeS000G016082F04LogP4_exact : (q11EdgeS000G016082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G016082F04LogP4 := by
  have hBridge1 : q11EdgeS000G016082F04LogP4 = N3.frac (37934572575172268930770343330283665280285066211953765892935684610583717215434646914334880161) (183816051215670676282828262429334254593814704682238623831693447375077058192663575814687045997195681) := rfl
  have hBridge2 : q11EdgeS000G016082F04LogP3 = N3.frac (483366331055233156909665651947471008260119869695825113345565060117721) (49921494021319510916920413180838976621115639010906792660824235414861264089) := rfl
  have hBridge3 : q11EdgeS000G016082F04LogY = N3.frac (-280142757629) (1918880497923) := rfl
  have hInt4 : (1918880497923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918880497923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682102365309220407313929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280142757629 : Int) * (-280142757629 : Int) * (3682102365309220407313929 : Int) = (78479964651980637701641 : Int) * 1918880497923 * 1918880497923 := rfl
  have hBridge8 : (q11EdgeS000G016082F04LogY * q11EdgeS000G016082F04LogY) = N3.frac (78479964651980637701641) (3682102365309220407313929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F04LogY ^ 2) = (q11EdgeS000G016082F04LogY * q11EdgeS000G016082F04LogY) := pow_two q11EdgeS000G016082F04LogY
  have hBridge10 : (q11EdgeS000G016082F04LogY ^ 2) = N3.frac (78479964651980637701641) (3682102365309220407313929) := hBridge9.trans hBridge8
  have hInt11 : (49921494021319510916920413180838976621115639010906792660824235414861264089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682102365309220407313929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (183816051215670676282828262429334254593814704682238623831693447375077058192663575814687045997195681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (483366331055233156909665651947471008260119869695825113345565060117721 : Int) * (78479964651980637701641 : Int) * (183816051215670676282828262429334254593814704682238623831693447375077058192663575814687045997195681 : Int) = (37934572575172268930770343330283665280285066211953765892935684610583717215434646914334880161 : Int) * 49921494021319510916920413180838976621115639010906792660824235414861264089 * 3682102365309220407313929 := rfl
  have hBridge15 : (q11EdgeS000G016082F04LogP3 * (q11EdgeS000G016082F04LogY ^ 2)) = N3.frac (37934572575172268930770343330283665280285066211953765892935684610583717215434646914334880161) (183816051215670676282828262429334254593814704682238623831693447375077058192663575814687045997195681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (183816051215670676282828262429334254593814704682238623831693447375077058192663575814687045997195681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (183816051215670676282828262429334254593814704682238623831693447375077058192663575814687045997195681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37934572575172268930770343330283665280285066211953765892935684610583717215434646914334880161 : Int) * 183816051215670676282828262429334254593814704682238623831693447375077058192663575814687045997195681 = (37934572575172268930770343330283665280285066211953765892935684610583717215434646914334880161 : Int) * 183816051215670676282828262429334254593814704682238623831693447375077058192663575814687045997195681 := rfl
  have hBridge19 : (q11EdgeS000G016082F04LogP3 * (q11EdgeS000G016082F04LogY ^ 2)) = q11EdgeS000G016082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F04LogY ^ 2) 3 q11EdgeS000G016082F04LogP3 q11EdgeS000G016082F04LogP4 q11EdgeS000G016082F04LogP3_exact hBridge19
theorem q11EdgeS000G016082F04LogP5_exact : (q11EdgeS000G016082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G016082F04LogP5 := by
  have hBridge1 : q11EdgeS000G016082F04LogP5 = N3.frac (2977103914787513777985172755263705451026501850790350118323307826000497853378246911991229736812514898308282208044201) (676829516963021796429899074420117986369690779022966886179832093893320914265863279988324654929995569010695024000315809940649) := rfl
  have hBridge2 : q11EdgeS000G016082F04LogP4 = N3.frac (37934572575172268930770343330283665280285066211953765892935684610583717215434646914334880161) (183816051215670676282828262429334254593814704682238623831693447375077058192663575814687045997195681) := rfl
  have hBridge3 : q11EdgeS000G016082F04LogY = N3.frac (-280142757629) (1918880497923) := rfl
  have hInt4 : (1918880497923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918880497923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682102365309220407313929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280142757629 : Int) * (-280142757629 : Int) * (3682102365309220407313929 : Int) = (78479964651980637701641 : Int) * 1918880497923 * 1918880497923 := rfl
  have hBridge8 : (q11EdgeS000G016082F04LogY * q11EdgeS000G016082F04LogY) = N3.frac (78479964651980637701641) (3682102365309220407313929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F04LogY ^ 2) = (q11EdgeS000G016082F04LogY * q11EdgeS000G016082F04LogY) := pow_two q11EdgeS000G016082F04LogY
  have hBridge10 : (q11EdgeS000G016082F04LogY ^ 2) = N3.frac (78479964651980637701641) (3682102365309220407313929) := hBridge9.trans hBridge8
  have hInt11 : (183816051215670676282828262429334254593814704682238623831693447375077058192663575814687045997195681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682102365309220407313929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (676829516963021796429899074420117986369690779022966886179832093893320914265863279988324654929995569010695024000315809940649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37934572575172268930770343330283665280285066211953765892935684610583717215434646914334880161 : Int) * (78479964651980637701641 : Int) * (676829516963021796429899074420117986369690779022966886179832093893320914265863279988324654929995569010695024000315809940649 : Int) = (2977103914787513777985172755263705451026501850790350118323307826000497853378246911991229736812514898308282208044201 : Int) * 183816051215670676282828262429334254593814704682238623831693447375077058192663575814687045997195681 * 3682102365309220407313929 := rfl
  have hBridge15 : (q11EdgeS000G016082F04LogP4 * (q11EdgeS000G016082F04LogY ^ 2)) = N3.frac (2977103914787513777985172755263705451026501850790350118323307826000497853378246911991229736812514898308282208044201) (676829516963021796429899074420117986369690779022966886179832093893320914265863279988324654929995569010695024000315809940649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (676829516963021796429899074420117986369690779022966886179832093893320914265863279988324654929995569010695024000315809940649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (676829516963021796429899074420117986369690779022966886179832093893320914265863279988324654929995569010695024000315809940649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2977103914787513777985172755263705451026501850790350118323307826000497853378246911991229736812514898308282208044201 : Int) * 676829516963021796429899074420117986369690779022966886179832093893320914265863279988324654929995569010695024000315809940649 = (2977103914787513777985172755263705451026501850790350118323307826000497853378246911991229736812514898308282208044201 : Int) * 676829516963021796429899074420117986369690779022966886179832093893320914265863279988324654929995569010695024000315809940649 := rfl
  have hBridge19 : (q11EdgeS000G016082F04LogP4 * (q11EdgeS000G016082F04LogY ^ 2)) = q11EdgeS000G016082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F04LogY ^ 2) 4 q11EdgeS000G016082F04LogP4 q11EdgeS000G016082F04LogP5 q11EdgeS000G016082F04LogP4_exact hBridge19
theorem q11EdgeS000G016082F04LogP6_exact : (q11EdgeS000G016082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G016082F04LogP6 := by
  have hBridge1 : q11EdgeS000G016082F04LogP6 = N3.frac (233643009997797257812995470859351878534334008412572585757066147233284991228575875141680216026267087765501885327043227029110128870378233841) (2492155565320639673098475355906236449483430141026048215416125107687450322999200839106406075244458492762843415120496886187565093602662271523000999921) := rfl
  have hBridge2 : q11EdgeS000G016082F04LogP5 = N3.frac (2977103914787513777985172755263705451026501850790350118323307826000497853378246911991229736812514898308282208044201) (676829516963021796429899074420117986369690779022966886179832093893320914265863279988324654929995569010695024000315809940649) := rfl
  have hBridge3 : q11EdgeS000G016082F04LogY = N3.frac (-280142757629) (1918880497923) := rfl
  have hInt4 : (1918880497923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918880497923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682102365309220407313929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280142757629 : Int) * (-280142757629 : Int) * (3682102365309220407313929 : Int) = (78479964651980637701641 : Int) * 1918880497923 * 1918880497923 := rfl
  have hBridge8 : (q11EdgeS000G016082F04LogY * q11EdgeS000G016082F04LogY) = N3.frac (78479964651980637701641) (3682102365309220407313929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F04LogY ^ 2) = (q11EdgeS000G016082F04LogY * q11EdgeS000G016082F04LogY) := pow_two q11EdgeS000G016082F04LogY
  have hBridge10 : (q11EdgeS000G016082F04LogY ^ 2) = N3.frac (78479964651980637701641) (3682102365309220407313929) := hBridge9.trans hBridge8
  have hInt11 : (676829516963021796429899074420117986369690779022966886179832093893320914265863279988324654929995569010695024000315809940649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682102365309220407313929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2492155565320639673098475355906236449483430141026048215416125107687450322999200839106406075244458492762843415120496886187565093602662271523000999921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2977103914787513777985172755263705451026501850790350118323307826000497853378246911991229736812514898308282208044201 : Int) * (78479964651980637701641 : Int) * (2492155565320639673098475355906236449483430141026048215416125107687450322999200839106406075244458492762843415120496886187565093602662271523000999921 : Int) = (233643009997797257812995470859351878534334008412572585757066147233284991228575875141680216026267087765501885327043227029110128870378233841 : Int) * 676829516963021796429899074420117986369690779022966886179832093893320914265863279988324654929995569010695024000315809940649 * 3682102365309220407313929 := rfl
  have hBridge15 : (q11EdgeS000G016082F04LogP5 * (q11EdgeS000G016082F04LogY ^ 2)) = N3.frac (233643009997797257812995470859351878534334008412572585757066147233284991228575875141680216026267087765501885327043227029110128870378233841) (2492155565320639673098475355906236449483430141026048215416125107687450322999200839106406075244458492762843415120496886187565093602662271523000999921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2492155565320639673098475355906236449483430141026048215416125107687450322999200839106406075244458492762843415120496886187565093602662271523000999921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2492155565320639673098475355906236449483430141026048215416125107687450322999200839106406075244458492762843415120496886187565093602662271523000999921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (233643009997797257812995470859351878534334008412572585757066147233284991228575875141680216026267087765501885327043227029110128870378233841 : Int) * 2492155565320639673098475355906236449483430141026048215416125107687450322999200839106406075244458492762843415120496886187565093602662271523000999921 = (233643009997797257812995470859351878534334008412572585757066147233284991228575875141680216026267087765501885327043227029110128870378233841 : Int) * 2492155565320639673098475355906236449483430141026048215416125107687450322999200839106406075244458492762843415120496886187565093602662271523000999921 := rfl
  have hBridge19 : (q11EdgeS000G016082F04LogP5 * (q11EdgeS000G016082F04LogY ^ 2)) = q11EdgeS000G016082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F04LogY ^ 2) 5 q11EdgeS000G016082F04LogP5 q11EdgeS000G016082F04LogP6 q11EdgeS000G016082F04LogP5_exact hBridge19
def q11EdgeS000G016082F04LogPositive : QI := ⟨((4249388219311 : Rat) / 1099511627776), ((4249388219375 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G016082F04LogPositive_exact : logPos q11EdgeS000G016082F04LogArgument q11EdgeS000G016082F04LogK = q11EdgeS000G016082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G016082F04LogArgument q11EdgeS000G016082F04LogK q11EdgeS000G016082F04LogDown q11EdgeS000G016082F04LogUp q11EdgeS000G016082F04LogY q11EdgeS000G016082F04LogH0 q11EdgeS000G016082F04LogP6 q11EdgeS000G016082F04LogPositive
    q11EdgeS000G016082F04LogDown_exact q11EdgeS000G016082F04LogUp_exact q11EdgeS000G016082F04LogY_exact q11EdgeS000G016082F04LogH0_exact q11EdgeS000G016082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082F04LogDown = N3.frac (819368870147) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G016082F04LogUp = N3.frac (204842217537) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G016082F04LogY = N3.frac (-280142757629) (1918880497923) := rfl
  have hBridge7 : q11EdgeS000G016082F04LogH0 = N3.frac (4165948044095525923216523342828337595426498465897875748538678987952472307550896864936271663700159721140698014671458024231956) (4136180381440688755960494343678498805592554760695908748876751684903627809402497822150872891238861810620914035557485505192855) := rfl
  have hBridge8 : q11EdgeS000G016082F04LogP6 = N3.frac (233643009997797257812995470859351878534334008412572585757066147233284991228575875141680216026267087765501885327043227029110128870378233841) (2492155565320639673098475355906236449483430141026048215416125107687450322999200839106406075244458492762843415120496886187565093602662271523000999921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (819368870147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 819368870146 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G016082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1918880497923 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1918880497922 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-280142757629 : Int) * 1 < (0 : Int) * 1918880497923 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280142757628 rfl
  have hBridge16 : q11EdgeS000G016082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G016082F04LogY) = N3.frac (280142757629) (1918880497923) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-280142757629) (1918880497923))
  have hInt18 : (1918880497923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4136180381440688755960494343678498805592554760695908748876751684903627809402497822150872891238861810620914035557485505192855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7936835869838252908129540820315022875504602256265809490033593240086702533175334762088790072369509775492048854347927113094320804541940165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-280142757629 : Int) * (4165948044095525923216523342828337595426498465897875748538678987952472307550896864936271663700159721140698014671458024231956 : Int) * (7936835869838252908129540820315022875504602256265809490033593240086702533175334762088790072369509775492048854347927113094320804541940165 : Int) = (-1167060173212059523230932962917979854348554218616168927688828098653804460625565247015417901214854442088106791331987751346460058584592324 : Int) * 1918880497923 * 4136180381440688755960494343678498805592554760695908748876751684903627809402497822150872891238861810620914035557485505192855 := rfl
  have hBridge22 : (q11EdgeS000G016082F04LogY * q11EdgeS000G016082F04LogH0) = N3.frac (-1167060173212059523230932962917979854348554218616168927688828098653804460625565247015417901214854442088106791331987751346460058584592324) (7936835869838252908129540820315022875504602256265809490033593240086702533175334762088790072369509775492048854347927113094320804541940165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7936835869838252908129540820315022875504602256265809490033593240086702533175334762088790072369509775492048854347927113094320804541940165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7936835869838252908129540820315022875504602256265809490033593240086702533175334762088790072369509775492048854347927113094320804541940165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1167060173212059523230932962917979854348554218616168927688828098653804460625565247015417901214854442088106791331987751346460058584592324 : Int) * (7936835869838252908129540820315022875504602256265809490033593240086702533175334762088790072369509775492048854347927113094320804541940165 : Int) = (-2334120346424119046461865925835959708697108437232337855377656197307608921251130494030835802429708884176213582663975502692920117169184648 : Int) * 1 * 7936835869838252908129540820315022875504602256265809490033593240086702533175334762088790072369509775492048854347927113094320804541940165 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G016082F04LogY * q11EdgeS000G016082F04LogH0)) = N3.frac (-2334120346424119046461865925835959708697108437232337855377656197307608921251130494030835802429708884176213582663975502692920117169184648) (7936835869838252908129540820315022875504602256265809490033593240086702533175334762088790072369509775492048854347927113094320804541940165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1918880497923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2492155565320639673098475355906236449483430141026048215416125107687450322999200839106406075244458492762843415120496886187565093602662271523000999921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4782148712084044607064070339153503637085736065150049509710699711282556670855033684875579900044118716539271064359700852010765967983250681498462382275635363664083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (280142757629 : Int) * (233643009997797257812995470859351878534334008412572585757066147233284991228575875141680216026267087765501885327043227029110128870378233841 : Int) * (4782148712084044607064070339153503637085736065150049509710699711282556670855033684875579900044118716539271064359700852010765967983250681498462382275635363664083 : Int) = (65453397121522941019386816799426145656269779873655368928111599158494986219230322328652286794070902265510665848716422148822020559683325120476348722989 : Int) * 1918880497923 * 2492155565320639673098475355906236449483430141026048215416125107687450322999200839106406075244458492762843415120496886187565093602662271523000999921 := rfl
  have hBridge32 : ((-q11EdgeS000G016082F04LogY) * q11EdgeS000G016082F04LogP6) = N3.frac (65453397121522941019386816799426145656269779873655368928111599158494986219230322328652286794070902265510665848716422148822020559683325120476348722989) (4782148712084044607064070339153503637085736065150049509710699711282556670855033684875579900044118716539271064359700852010765967983250681498462382275635363664083) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1918880497923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1918880497923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3682102365309220407313929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-280142757629 : Int) * (-280142757629 : Int) * (3682102365309220407313929 : Int) = (78479964651980637701641 : Int) * 1918880497923 * 1918880497923 := rfl
  have hBridge37 : (q11EdgeS000G016082F04LogY * q11EdgeS000G016082F04LogY) = N3.frac (78479964651980637701641) (3682102365309220407313929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G016082F04LogY ^ 2) = (q11EdgeS000G016082F04LogY * q11EdgeS000G016082F04LogY) := pow_two q11EdgeS000G016082F04LogY
  have hBridge39 : (q11EdgeS000G016082F04LogY ^ 2) = N3.frac (78479964651980637701641) (3682102365309220407313929) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3682102365309220407313929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3682102365309220407313929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3682102365309220407313929 - (78479964651980637701641 : Int) * 1) * (3682102365309220407313929 : Int) = (3603622400657239769612288 : Int) * 1 * 3682102365309220407313929 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G016082F04LogY ^ 2)) = N3.frac (3603622400657239769612288) (3682102365309220407313929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4782148712084044607064070339153503637085736065150049509710699711282556670855033684875579900044118716539271064359700852010765967983250681498462382275635363664083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3682102365309220407313929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4680222468690930011205347809894214179327668942352159097044300585730812217739645948025731295067043090454729514739460252925266303811447322828823156630003201867776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3603622400657239769612288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (65453397121522941019386816799426145656269779873655368928111599158494986219230322328652286794070902265510665848716422148822020559683325120476348722989 : Int) * 3682102365309220407313929 * (4680222468690930011205347809894214179327668942352159097044300585730812217739645948025731295067043090454729514739460252925266303811447322828823156630003201867776 : Int) = (65453397121522941019386816799426145656269779873655368928111599158494986219230322328652286794070902265510665848716422148822020559683325120476348722989 : Int) * 4782148712084044607064070339153503637085736065150049509710699711282556670855033684875579900044118716539271064359700852010765967983250681498462382275635363664083 * (3603622400657239769612288 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G016082F04LogY) * q11EdgeS000G016082F04LogP6) / ((1 : Rat) - (q11EdgeS000G016082F04LogY ^ 2))) = N3.frac (65453397121522941019386816799426145656269779873655368928111599158494986219230322328652286794070902265510665848716422148822020559683325120476348722989) (4680222468690930011205347809894214179327668942352159097044300585730812217739645948025731295067043090454729514739460252925266303811447322828823156630003201867776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4680222468690930011205347809894214179327668942352159097044300585730812217739645948025731295067043090454729514739460252925266303811447322828823156630003201867776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2340111234345465005602673904947107089663834471176079548522150292865406108869822974012865647533521545227364757369730126462633151905723661414411578315001600933888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (65453397121522941019386816799426145656269779873655368928111599158494986219230322328652286794070902265510665848716422148822020559683325120476348722989 : Int) * (2340111234345465005602673904947107089663834471176079548522150292865406108869822974012865647533521545227364757369730126462633151905723661414411578315001600933888 : Int) = (65453397121522941019386816799426145656269779873655368928111599158494986219230322328652286794070902265510665848716422148822020559683325120476348722989 : Int) * 1 * 4680222468690930011205347809894214179327668942352159097044300585730812217739645948025731295067043090454729514739460252925266303811447322828823156630003201867776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G016082F04LogY) * q11EdgeS000G016082F04LogP6) / ((1 : Rat) - (q11EdgeS000G016082F04LogY ^ 2)))) = N3.frac (65453397121522941019386816799426145656269779873655368928111599158494986219230322328652286794070902265510665848716422148822020559683325120476348722989) (2340111234345465005602673904947107089663834471176079548522150292865406108869822974012865647533521545227364757369730126462633151905723661414411578315001600933888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS000G016082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS000G016082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G016082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G016082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((204842217537 : Int) * 1099511627776 - (819368870147 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G016082F04LogUp - q11EdgeS000G016082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (819368870147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (819368870147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (819368870147 : Int) = (1 : Int) * 1099511627776 * (819368870147 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G016082F04LogUp - q11EdgeS000G016082F04LogDown) / q11EdgeS000G016082F04LogDown) = N3.frac (1) (819368870147) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (7936835869838252908129540820315022875504602256265809490033593240086702533175334762088790072369509775492048854347927113094320804541940165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2340111234345465005602673904947107089663834471176079548522150292865406108869822974012865647533521545227364757369730126462633151905723661414411578315001600933888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (128706117889000575308147064772090889931510895914684375168718266107597335987840263570707610614343684987505061655335156955444823354814801377792636807325088051363840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2334120346424119046461865925835959708697108437232337855377656197307608921251130494030835802429708884176213582663975502692920117169184648 : Int) * 2340111234345465005602673904947107089663834471176079548522150292865406108869822974012865647533521545227364757369730126462633151905723661414411578315001600933888 - (65453397121522941019386816799426145656269779873655368928111599158494986219230322328652286794070902265510665848716422148822020559683325120476348722989 : Int) * 7936835869838252908129540820315022875504602256265809490033593240086702533175334762088790072369509775492048854347927113094320804541940165) * (128706117889000575308147064772090889931510895914684375168718266107597335987840263570707610614343684987505061655335156955444823354814801377792636807325088051363840 : Int) = (-37850797651517000908408693694276615156945605666232741265761721165535633664019124175185616091958531549085166825198646533555491936083666551007268642646383367660203 : Int) * 7936835869838252908129540820315022875504602256265809490033593240086702533175334762088790072369509775492048854347927113094320804541940165 * 2340111234345465005602673904947107089663834471176079548522150292865406108869822974012865647533521545227364757369730126462633151905723661414411578315001600933888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G016082F04LogY * q11EdgeS000G016082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G016082F04LogY) * q11EdgeS000G016082F04LogP6) / ((1 : Rat) - (q11EdgeS000G016082F04LogY ^ 2))))) = N3.frac (-37850797651517000908408693694276615156945605666232741265761721165535633664019124175185616091958531549085166825198646533555491936083666551007268642646383367660203) (128706117889000575308147064772090889931510895914684375168718266107597335987840263570707610614343684987505061655335156955444823354814801377792636807325088051363840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G016082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (128706117889000575308147064772090889931510895914684375168718266107597335987840263570707610614343684987505061655335156955444823354814801377792636807325088051363840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (12274371899509484797301012494286622040892686454266011731025530443916066740783716542311440526422852038145548024686351485771639190179329049853576355679043584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-37850797651517000908408693694276615156945605666232741265761721165535633664019124175185616091958531549085166825198646533555491936083666551007268642646383367660203 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 128706117889000575308147064772090889931510895914684375168718266107597335987840263570707610614343684987505061655335156955444823354814801377792636807325088051363840) * (12274371899509484797301012494286622040892686454266011731025530443916066740783716542311440526422852038145548024686351485771639190179329049853576355679043584000000000000000000000 : Int) = (47437944294161141575070739378824687293038374126574495455867935482287211704101070481940021870354467673188420715311291372517598896920520325694208901332866760818361162757241236293 : Int) * 128706117889000575308147064772090889931510895914684375168718266107597335987840263570707610614343684987505061655335156955444823354814801377792636807325088051363840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G016082F04LogY * q11EdgeS000G016082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G016082F04LogY) * q11EdgeS000G016082F04LogP6) / ((1 : Rat) - (q11EdgeS000G016082F04LogY ^ 2))))) + ((q11EdgeS000G016082F04LogK : Rat) * L2.lo)) = N3.frac (47437944294161141575070739378824687293038374126574495455867935482287211704101070481940021870354467673188420715311291372517598896920520325694208901332866760818361162757241236293) (12274371899509484797301012494286622040892686454266011731025530443916066740783716542311440526422852038145548024686351485771639190179329049853576355679043584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (7936835869838252908129540820315022875504602256265809490033593240086702533175334762088790072369509775492048854347927113094320804541940165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2340111234345465005602673904947107089663834471176079548522150292865406108869822974012865647533521545227364757369730126462633151905723661414411578315001600933888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (128706117889000575308147064772090889931510895914684375168718266107597335987840263570707610614343684987505061655335156955444823354814801377792636807325088051363840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2334120346424119046461865925835959708697108437232337855377656197307608921251130494030835802429708884176213582663975502692920117169184648 : Int) * 2340111234345465005602673904947107089663834471176079548522150292865406108869822974012865647533521545227364757369730126462633151905723661414411578315001600933888 + (65453397121522941019386816799426145656269779873655368928111599158494986219230322328652286794070902265510665848716422148822020559683325120476348722989 : Int) * 7936835869838252908129540820315022875504602256265809490033593240086702533175334762088790072369509775492048854347927113094320804541940165) * (128706117889000575308147064772090889931510895914684375168718266107597335987840263570707610614343684987505061655335156955444823354814801377792636807325088051363840 : Int) = (-37850797644317127225041170182144065309008729644043065479659630583443357756584675691070280635806780001737367575992473290196685499713244289442102879393985008131413 : Int) * 7936835869838252908129540820315022875504602256265809490033593240086702533175334762088790072369509775492048854347927113094320804541940165 * 2340111234345465005602673904947107089663834471176079548522150292865406108869822974012865647533521545227364757369730126462633151905723661414411578315001600933888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G016082F04LogY * q11EdgeS000G016082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082F04LogY) * q11EdgeS000G016082F04LogP6) / ((1 : Rat) - (q11EdgeS000G016082F04LogY ^ 2))))) = N3.frac (-37850797644317127225041170182144065309008729644043065479659630583443357756584675691070280635806780001737367575992473290196685499713244289442102879393985008131413) (128706117889000575308147064772090889931510895914684375168718266107597335987840263570707610614343684987505061655335156955444823354814801377792636807325088051363840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (128706117889000575308147064772090889931510895914684375168718266107597335987840263570707610614343684987505061655335156955444823354814801377792636807325088051363840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (819368870147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (128706117889000575308147064772090889931510895914684375168718266107597335987840263570707610614343684987505061655335156955444823354814801377792636807325088051363840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-37850797644317127225041170182144065309008729644043065479659630583443357756584675691070280635806780001737367575992473290196685499713244289442102879393985008131413 : Int) * 819368870147 + (1 : Int) * 128706117889000575308147064772090889931510895914684375168718266107597335987840263570707610614343684987505061655335156955444823354814801377792636807325088051363840) * (128706117889000575308147064772090889931510895914684375168718266107597335987840263570707610614343684987505061655335156955444823354814801377792636807325088051363840 : Int) = (-37850797644160047645161707740440774719214041479685916134024637858664377154642735686073050166413776662943727302369629965147276204760188949425687969226138815716693 : Int) * 128706117889000575308147064772090889931510895914684375168718266107597335987840263570707610614343684987505061655335156955444823354814801377792636807325088051363840 * 819368870147 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G016082F04LogY * q11EdgeS000G016082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082F04LogY) * q11EdgeS000G016082F04LogP6) / ((1 : Rat) - (q11EdgeS000G016082F04LogY ^ 2))))) + ((q11EdgeS000G016082F04LogUp - q11EdgeS000G016082F04LogDown) / q11EdgeS000G016082F04LogDown)) = N3.frac (-37850797644160047645161707740440774719214041479685916134024637858664377154642735686073050166413776662943727302369629965147276204760188949425687969226138815716693) (128706117889000575308147064772090889931510895914684375168718266107597335987840263570707610614343684987505061655335156955444823354814801377792636807325088051363840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G016082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (128706117889000575308147064772090889931510895914684375168718266107597335987840263570707610614343684987505061655335156955444823354814801377792636807325088051363840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (12274371899509484797301012494286622040892686454266011731025530443916066740783716542311440526422852038145548024686351485771639190179329049853576355679043584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-37850797644160047645161707740440774719214041479685916134024637858664377154642735686073050166413776662943727302369629965147276204760188949425687969226138815716693 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 128706117889000575308147064772090889931510895914684375168718266107597335987840263570707610614343684987505061655335156955444823354814801377792636807325088051363840) * (12274371899509484797301012494286622040892686454266011731025530443916066740783716542311440526422852038145548024686351485771639190179329049853576355679043584000000000000000000000 : Int) = (47437944294862755312560365563399753276770640226044573969139853653441173148992875948187404028774248067510404547338257341444338217795257926336818460730481560337925392802936591547 : Int) * 128706117889000575308147064772090889931510895914684375168718266107597335987840263570707610614343684987505061655335156955444823354814801377792636807325088051363840 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G016082F04LogY * q11EdgeS000G016082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082F04LogY) * q11EdgeS000G016082F04LogP6) / ((1 : Rat) - (q11EdgeS000G016082F04LogY ^ 2))))) + ((q11EdgeS000G016082F04LogUp - q11EdgeS000G016082F04LogDown) / q11EdgeS000G016082F04LogDown)) + ((q11EdgeS000G016082F04LogK : Rat) * L2.hi)) = N3.frac (47437944294862755312560365563399753276770640226044573969139853653441173148992875948187404028774248067510404547338257341444338217795257926336818460730481560337925392802936591547) (12274371899509484797301012494286622040892686454266011731025530443916066740783716542311440526422852038145548024686351485771639190179329049853576355679043584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (12274371899509484797301012494286622040892686454266011731025530443916066740783716542311440526422852038145548024686351485771639190179329049853576355679043584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4249388219311 : Int) * 12274371899509484797301012494286622040892686454266011731025530443916066740783716542311440526422852038145548024686351485771639190179329049853576355679043584000000000000000000000 ≤ (47437944294161141575070739378824687293038374126574495455867935482287211704101070481940021870354467673188420715311291372517598896920520325694208901332866760818361162757241236293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2741908494441894805403635704548332005907728394853408062445555162538202104592010515197122468034285382467654140845343218422187082910930977145110542601289307874380047627078074368 rfl
  have hInt115 : (47437944294161141575070739378824687293038374126574495455867935482287211704101070481940021870354467673188420715311291372517598896920520325694208901332866760818361162757241236293 : Int) * 1099511627776 < ((4249388219311 : Int)+1) * 12274371899509484797301012494286622040892686454266011731025530443916066740783716542311440526422852038145548024686351485771639190179329049853576355679043584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9532463405067589991897376789738290034984958059412603668579975281377864636191706027114318058388566655677893883841008267349452107268398072708465813077754276125619952372921925631 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G016082F04LogY * q11EdgeS000G016082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G016082F04LogY) * q11EdgeS000G016082F04LogP6) / ((1 : Rat) - (q11EdgeS000G016082F04LogY ^ 2))))) + ((q11EdgeS000G016082F04LogK : Rat) * L2.lo))) = N3.frac (4249388219311) 1099511627776 := root129_rdn_cert (4249388219311 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (12274371899509484797301012494286622040892686454266011731025530443916066740783716542311440526422852038145548024686351485771639190179329049853576355679043584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4249388219375 : Int)-1) * 12274371899509484797301012494286622040892686454266011731025530443916066740783716542311440526422852038145548024686351485771639190179329049853576355679043584000000000000000000000 < (47437944294862755312560365563399753276770640226044573969139853653441173148992875948187404028774248067510404547338257341444338217795257926336818460730481560337925392802936591547 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 888941402566394691322871200561778231196838910223437083202253779559945832411651652449414580810197992821642606801386001816433581041461114059406366405512851601006964755212009471 rfl
  have hInt119 : (47437944294862755312560365563399753276770640226044573969139853653441173148992875948187404028774248067510404547338257341444338217795257926336818460730481560337925392802936591547 : Int) * 1099511627776 ≤ (4249388219375 : Int) * 12274371899509484797301012494286622040892686454266011731025530443916066740783716542311440526422852038145548024686351485771639190179329049853576355679043584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11385430496943090105978141293724843809695847544042574647823276664356120908372064889862025945612654045323905417884965483955205609137867935794169989273530732398993035244787990528 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G016082F04LogY * q11EdgeS000G016082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082F04LogY) * q11EdgeS000G016082F04LogP6) / ((1 : Rat) - (q11EdgeS000G016082F04LogY ^ 2))))) + ((q11EdgeS000G016082F04LogUp - q11EdgeS000G016082F04LogDown) / q11EdgeS000G016082F04LogDown)) + ((q11EdgeS000G016082F04LogK : Rat) * L2.hi))) = N3.frac (4249388219375) 1099511627776 := root129_rup_cert (4249388219375 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G016082F04LogPositive.lo = N3.frac (4249388219311) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G016082F04LogPositive.hi = N3.frac (4249388219375) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4249388219311 : Int) * 1099511627776 = (4249388219311 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G016082F04LogY * q11EdgeS000G016082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G016082F04LogY) * q11EdgeS000G016082F04LogP6) / ((1 : Rat) - (q11EdgeS000G016082F04LogY ^ 2))))) + ((q11EdgeS000G016082F04LogK : Rat) * L2.lo))) = q11EdgeS000G016082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4249388219375 : Int) * 1099511627776 = (4249388219375 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G016082F04LogY * q11EdgeS000G016082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082F04LogY) * q11EdgeS000G016082F04LogP6) / ((1 : Rat) - (q11EdgeS000G016082F04LogY ^ 2))))) + ((q11EdgeS000G016082F04LogUp - q11EdgeS000G016082F04LogDown) / q11EdgeS000G016082F04LogDown)) + ((q11EdgeS000G016082F04LogK : Rat) * L2.hi))) = q11EdgeS000G016082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G016082F04LogValue : QI := ⟨((4249388219311 : Rat) / 1099511627776), ((4249388219375 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G016082F04LogValue_exact : logI q11EdgeS000G016082F04LogArgument = q11EdgeS000G016082F04LogValue := by
  refine q11LogI082_exact q11EdgeS000G016082F04LogArgument q11EdgeS000G016082F04LogK q11EdgeS000G016082F04LogPositive q11EdgeS000G016082F04LogValue q11EdgeS000G016082F04LogK_exact q11EdgeS000G016082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082F04LogArgument = N3.frac (1192720629629549768891343160051189572887694521) (25008009379714108465839870883494888025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25008009379714108465839870883494888025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25008009379714108465839870883494888024999999 rfl
  have hInt7 : (0 : Int) * 25008009379714108465839870883494888025000000 < (1192720629629549768891343160051189572887694521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1192720629629549768891343160051189572887694520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G016082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G016082F04LogPositive.lo = N3.frac (4249388219311) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G016082F04LogPositive.hi = N3.frac (4249388219375) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G016082F04LogValue.lo = N3.frac (4249388219311) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G016082F04LogValue.hi = N3.frac (4249388219375) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4249388219311 : Int) * 1099511627776 = (4249388219311 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G016082F04LogPositive.lo = q11EdgeS000G016082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4249388219375 : Int) * 1099511627776 = (4249388219375 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G016082F04LogPositive.hi = q11EdgeS000G016082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G016082F04AtanMagnitude : Rat := ((34535483640992351981461 : Rat) / 144911394650000000000)
def q11EdgeS000G016082F04AtanReduced : Rat := ((144911394650000000000 : Rat) / 34535483640992351981461)
def q11EdgeS000G016082F04AtanRatio : Rat := ((144911394650000000000 : Rat) / 34535483640992351981461)
def q11EdgeS000G016082F04AtanDown : Rat := ((4613566877 : Rat) / 1099511627776)
def q11EdgeS000G016082F04AtanUp : Rat := ((2306783439 : Rat) / 549755813888)
def q11EdgeS000G016082F04AtanIndex : Nat := 0
theorem q11EdgeS000G016082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G016082F04AtanArgument = q11EdgeS000G016082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G016082F04AtanArgument = N3.frac (34535483640992351981461) (144911394650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (144911394650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144911394649999999999 rfl
  have hInt5 : (0 : Int) * 144911394650000000000 ≤ (34535483640992351981461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34535483640992351981461 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G016082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G016082F04AtanMagnitude = N3.frac (34535483640992351981461) (144911394650000000000) := rfl
  have hInt8 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34535483640992351981461 : Int) * 144911394650000000000 = (34535483640992351981461 : Int) * 144911394650000000000 := rfl
  have hBridge11 : q11EdgeS000G016082F04AtanArgument = q11EdgeS000G016082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G016082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G016082F04AtanMagnitude = q11EdgeS000G016082F04AtanReduced := by
  have hBridge1 : q11EdgeS000G016082F04AtanMagnitude = N3.frac (34535483640992351981461) (144911394650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (144911394650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144911394649999999999 rfl
  have hInt5 : (1 : Int) * 144911394650000000000 < (34535483640992351981461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34390572246342351981460 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G016082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34535483640992351981461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34535483640992351981461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 144911394650000000000 * (34535483640992351981461 : Int) = (144911394650000000000 : Int) * 1 * (34535483640992351981461 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G016082F04AtanMagnitude) = N3.frac (144911394650000000000) (34535483640992351981461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G016082F04AtanReduced = N3.frac (144911394650000000000) (34535483640992351981461) := rfl
  have hInt14 : (34535483640992351981461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34535483640992351981461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (144911394650000000000 : Int) * 34535483640992351981461 = (144911394650000000000 : Int) * 34535483640992351981461 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G016082F04AtanMagnitude) = q11EdgeS000G016082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G016082F04AtanIndex_exact : atIdx q11EdgeS000G016082F04AtanReduced = q11EdgeS000G016082F04AtanIndex := by
  have hBridge1 : q11EdgeS000G016082F04AtanReduced = N3.frac (144911394650000000000) (34535483640992351981461) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34535483640992351981461 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34535483640992351981460 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (144911394650000000000 : Int) * 8 < (1 : Int) * 34535483640992351981461 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33376192483792351981460 rfl
  have hBridge13 : q11EdgeS000G016082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G016082F04AtanIndex]
theorem q11EdgeS000G016082F04AtanRatio_exact : (q11EdgeS000G016082F04AtanReduced - (q11EdgeS000G016082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G016082F04AtanReduced * ((q11EdgeS000G016082F04AtanIndex : Rat) / 4)) = q11EdgeS000G016082F04AtanRatio := by
  have hBridge1 : q11EdgeS000G016082F04AtanReduced = N3.frac (144911394650000000000) (34535483640992351981461) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G016082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G016082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G016082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G016082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34535483640992351981461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34535483640992351981461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((144911394650000000000 : Int) * 1 - (0 : Int) * 34535483640992351981461) * (34535483640992351981461 : Int) = (144911394650000000000 : Int) * 34535483640992351981461 * 1 := rfl
  have hBridge16 : (q11EdgeS000G016082F04AtanReduced - ((q11EdgeS000G016082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (144911394650000000000) (34535483640992351981461) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34535483640992351981461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144911394650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34535483640992351981461 * 1 := rfl
  have hBridge22 : (q11EdgeS000G016082F04AtanReduced * ((q11EdgeS000G016082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G016082F04AtanReduced * ((q11EdgeS000G016082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34535483640992351981461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34535483640992351981461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (144911394650000000000 : Int) * 1 * (34535483640992351981461 : Int) = (144911394650000000000 : Int) * 34535483640992351981461 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G016082F04AtanReduced - ((q11EdgeS000G016082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G016082F04AtanReduced * ((q11EdgeS000G016082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (144911394650000000000) (34535483640992351981461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G016082F04AtanRatio = N3.frac (144911394650000000000) (34535483640992351981461) := rfl
  have hInt35 : (34535483640992351981461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34535483640992351981461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (144911394650000000000 : Int) * 34535483640992351981461 = (144911394650000000000 : Int) * 34535483640992351981461 := rfl
  have hBridge38 : ((q11EdgeS000G016082F04AtanReduced - ((q11EdgeS000G016082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G016082F04AtanReduced * ((q11EdgeS000G016082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G016082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G016082F04AtanDown_exact : rdn q11EdgeS000G016082F04AtanRatio = q11EdgeS000G016082F04AtanDown := by
  have hBridge1 : q11EdgeS000G016082F04AtanRatio = N3.frac (144911394650000000000) (34535483640992351981461) := rfl
  have hInt2 : 0 < (34535483640992351981461 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (4613566877 : Int) * 34535483640992351981461 ≤ (144911394650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7654163286406212332703 rfl
  have hInt4 : (144911394650000000000 : Int) * 1099511627776 < ((4613566877 : Int)+1) * 34535483640992351981461 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26881320354586139648757 rfl
  have hBridge5 : (rdn q11EdgeS000G016082F04AtanRatio) = N3.frac (4613566877) 1099511627776 := root129_rdn_cert (4613566877 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G016082F04AtanDown = N3.frac (4613566877) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4613566877 : Int) * 1099511627776 = (4613566877 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G016082F04AtanRatio) = q11EdgeS000G016082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G016082F04AtanUp_exact : rup q11EdgeS000G016082F04AtanRatio = q11EdgeS000G016082F04AtanUp := by
  have hBridge1 : q11EdgeS000G016082F04AtanRatio = N3.frac (144911394650000000000) (34535483640992351981461) := rfl
  have hInt2 : 0 < (34535483640992351981461 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((4613566878 : Int)-1) * 34535483640992351981461 < (144911394650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7654163286406212332702 rfl
  have hInt4 : (144911394650000000000 : Int) * 1099511627776 ≤ (4613566878 : Int) * 34535483640992351981461 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26881320354586139648758 rfl
  have hBridge5 : (rup q11EdgeS000G016082F04AtanRatio) = N3.frac (4613566878) 1099511627776 := root129_rup_cert (4613566878 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G016082F04AtanUp = N3.frac (2306783439) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4613566878 : Int) * 549755813888 = (2306783439 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G016082F04AtanRatio) = q11EdgeS000G016082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G016082F04AtanH0 : Rat := ((8947443316648426201410710817610442269341076446757357131049277720499735762866922169568291318758634348279286925514562542245453 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G016082F04AtanH1 : Rat := ((2467038964930762403706484877977977474887661823680213456469117309488369079031414749902561640190207003 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G016082F04AtanH2 : Rat := ((1224409617611906052751436563366446332023165323981611846829731277610438964413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G016082F04AtanH3 : Rat := ((144686680761436689294874588001569612782475869522799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G016082F04AtanH4 : Rat := ((13297992450766963957969775 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G016082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G016082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G016082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G016082F04AtanP1 : Rat := ((21284999328551533129 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G016082F04AtanP2 : Rat := ((453051196416439216144573663416384530641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G016082F04AtanP3 : Rat := ((9643194411523377467746849484582766947838311799299627105689 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G016082F04AtanP4 : Rat := ((205255386574366986044624834984895857321243048414966077707986293323125867870881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G016082F04AtanP5 : Rat := ((4368860765416986665586690205673110482102970445564747165819088764883087813136734293735635565916649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G016082F04AtanP6 : Rat := ((92991198458435698264913427398918642269120026136006453794986058106566957975605093755038628000054393851485567176164721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G016082F04AtanH6_exact : hsum (-q11EdgeS000G016082F04AtanDown ^ 2) 6 0 = q11EdgeS000G016082F04AtanH6 := by
  have hBridge1 : q11EdgeS000G016082F04AtanDown = N3.frac (4613566877) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4613566877 : Int) * (4613566877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (21284999328551533129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082F04AtanDown * q11EdgeS000G016082F04AtanDown) = N3.frac (21284999328551533129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F04AtanDown ^ 2) = (q11EdgeS000G016082F04AtanDown * q11EdgeS000G016082F04AtanDown) := pow_two q11EdgeS000G016082F04AtanDown
  have hBridge8 : (q11EdgeS000G016082F04AtanDown ^ 2) = N3.frac (21284999328551533129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082F04AtanDown ^ 2)) = N3.frac (-21284999328551533129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21284999328551533129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G016082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G016082F04AtanH5_exact : hsum (-q11EdgeS000G016082F04AtanDown ^ 2) 5 1 = q11EdgeS000G016082F04AtanH5 := by
  have hBridge1 : q11EdgeS000G016082F04AtanDown = N3.frac (4613566877) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4613566877 : Int) * (4613566877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (21284999328551533129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082F04AtanDown * q11EdgeS000G016082F04AtanDown) = N3.frac (21284999328551533129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F04AtanDown ^ 2) = (q11EdgeS000G016082F04AtanDown * q11EdgeS000G016082F04AtanDown) := pow_two q11EdgeS000G016082F04AtanDown
  have hBridge8 : (q11EdgeS000G016082F04AtanDown ^ 2) = N3.frac (21284999328551533129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082F04AtanDown ^ 2)) = N3.frac (-21284999328551533129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21284999328551533129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-21284999328551533129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G016082F04AtanDown ^ 2)) * q11EdgeS000G016082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G016082F04AtanDown ^ 2)) * q11EdgeS000G016082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G016082F04AtanDown ^ 2)) * q11EdgeS000G016082F04AtanH6)) = q11EdgeS000G016082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082F04AtanDown ^ 2) 5 0 q11EdgeS000G016082F04AtanH6 q11EdgeS000G016082F04AtanH5 q11EdgeS000G016082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_efd01faeb976979a : q11EdgeS000G016082F04AtanH4 = N3.frac (13297992450766963957969775) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G016082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F04AtanH4_exact : hsum (-q11EdgeS000G016082F04AtanDown ^ 2) 4 2 = q11EdgeS000G016082F04AtanH4 := by
  have hBridge1 : q11EdgeS000G016082F04AtanDown = N3.frac (4613566877) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4613566877 : Int) * (4613566877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (21284999328551533129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082F04AtanDown * q11EdgeS000G016082F04AtanDown) = N3.frac (21284999328551533129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F04AtanDown ^ 2) = (q11EdgeS000G016082F04AtanDown * q11EdgeS000G016082F04AtanDown) := pow_two q11EdgeS000G016082F04AtanDown
  have hBridge8 : (q11EdgeS000G016082F04AtanDown ^ 2) = N3.frac (21284999328551533129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082F04AtanDown ^ 2)) = N3.frac (-21284999328551533129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21284999328551533129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082F04AtanH4 = N3.frac (13297992450766963957969775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_efd01faeb976979a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-21284999328551533129 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-21284999328551533129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G016082F04AtanDown ^ 2)) * q11EdgeS000G016082F04AtanH5) = N3.frac (-21284999328551533129) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-21284999328551533129 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297992450766963957969775 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G016082F04AtanDown ^ 2)) * q11EdgeS000G016082F04AtanH5)) = N3.frac (13297992450766963957969775) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297992450766963957969775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297992450766963957969775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G016082F04AtanDown ^ 2)) * q11EdgeS000G016082F04AtanH5)) = q11EdgeS000G016082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082F04AtanDown ^ 2) 4 1 q11EdgeS000G016082F04AtanH5 q11EdgeS000G016082F04AtanH4 q11EdgeS000G016082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f51bb8f794934c30 : q11EdgeS000G016082F04AtanH3 = N3.frac (144686680761436689294874588001569612782475869522799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G016082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F04AtanH3_exact : hsum (-q11EdgeS000G016082F04AtanDown ^ 2) 3 3 = q11EdgeS000G016082F04AtanH3 := by
  have hBridge1 : q11EdgeS000G016082F04AtanDown = N3.frac (4613566877) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4613566877 : Int) * (4613566877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (21284999328551533129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082F04AtanDown * q11EdgeS000G016082F04AtanDown) = N3.frac (21284999328551533129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F04AtanDown ^ 2) = (q11EdgeS000G016082F04AtanDown * q11EdgeS000G016082F04AtanDown) := pow_two q11EdgeS000G016082F04AtanDown
  have hBridge8 : (q11EdgeS000G016082F04AtanDown ^ 2) = N3.frac (21284999328551533129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082F04AtanDown ^ 2)) = N3.frac (-21284999328551533129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21284999328551533129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082F04AtanH3 = N3.frac (144686680761436689294874588001569612782475869522799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f51bb8f794934c30
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082F04AtanH4 = N3.frac (13297992450766963957969775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_efd01faeb976979a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-21284999328551533129 : Int) * (13297992450766963957969775 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-283047760385658184315776763200880494493175975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082F04AtanDown ^ 2)) * q11EdgeS000G016082F04AtanH4) = N3.frac (-283047760385658184315776763200880494493175975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-283047760385658184315776763200880494493175975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144686680761436689294874588001569612782475869522799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G016082F04AtanDown ^ 2)) * q11EdgeS000G016082F04AtanH4)) = N3.frac (144686680761436689294874588001569612782475869522799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144686680761436689294874588001569612782475869522799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144686680761436689294874588001569612782475869522799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G016082F04AtanDown ^ 2)) * q11EdgeS000G016082F04AtanH4)) = q11EdgeS000G016082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082F04AtanDown ^ 2) 3 2 q11EdgeS000G016082F04AtanH4 q11EdgeS000G016082F04AtanH3 q11EdgeS000G016082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_dda4a7e38531ab9f : q11EdgeS000G016082F04AtanH2 = N3.frac (1224409617611906052751436563366446332023165323981611846829731277610438964413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G016082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F04AtanH2_exact : hsum (-q11EdgeS000G016082F04AtanDown ^ 2) 2 4 = q11EdgeS000G016082F04AtanH2 := by
  have hBridge1 : q11EdgeS000G016082F04AtanDown = N3.frac (4613566877) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4613566877 : Int) * (4613566877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (21284999328551533129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082F04AtanDown * q11EdgeS000G016082F04AtanDown) = N3.frac (21284999328551533129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F04AtanDown ^ 2) = (q11EdgeS000G016082F04AtanDown * q11EdgeS000G016082F04AtanDown) := pow_two q11EdgeS000G016082F04AtanDown
  have hBridge8 : (q11EdgeS000G016082F04AtanDown ^ 2) = N3.frac (21284999328551533129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082F04AtanDown ^ 2)) = N3.frac (-21284999328551533129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21284999328551533129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082F04AtanH2 = N3.frac (1224409617611906052751436563366446332023165323981611846829731277610438964413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dda4a7e38531ab9f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082F04AtanH3 = N3.frac (144686680761436689294874588001569612782475869522799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f51bb8f794934c30
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-21284999328551533129 : Int) * (144686680761436689294874588001569612782475869522799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-3079655902857529957720929679239889056203310638418229708363977069308071 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082F04AtanDown ^ 2)) * q11EdgeS000G016082F04AtanH3) = N3.frac (-3079655902857529957720929679239889056203310638418229708363977069308071) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-3079655902857529957720929679239889056203310638418229708363977069308071 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224409617611906052751436563366446332023165323981611846829731277610438964413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G016082F04AtanDown ^ 2)) * q11EdgeS000G016082F04AtanH3)) = N3.frac (1224409617611906052751436563366446332023165323981611846829731277610438964413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224409617611906052751436563366446332023165323981611846829731277610438964413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224409617611906052751436563366446332023165323981611846829731277610438964413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G016082F04AtanDown ^ 2)) * q11EdgeS000G016082F04AtanH3)) = q11EdgeS000G016082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082F04AtanDown ^ 2) 2 3 q11EdgeS000G016082F04AtanH3 q11EdgeS000G016082F04AtanH2 q11EdgeS000G016082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b916770517eec127 : q11EdgeS000G016082F04AtanH1 = N3.frac (2467038964930762403706484877977977474887661823680213456469117309488369079031414749902561640190207003) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G016082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F04AtanH1_exact : hsum (-q11EdgeS000G016082F04AtanDown ^ 2) 1 5 = q11EdgeS000G016082F04AtanH1 := by
  have hBridge1 : q11EdgeS000G016082F04AtanDown = N3.frac (4613566877) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4613566877 : Int) * (4613566877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (21284999328551533129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082F04AtanDown * q11EdgeS000G016082F04AtanDown) = N3.frac (21284999328551533129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F04AtanDown ^ 2) = (q11EdgeS000G016082F04AtanDown * q11EdgeS000G016082F04AtanDown) := pow_two q11EdgeS000G016082F04AtanDown
  have hBridge8 : (q11EdgeS000G016082F04AtanDown ^ 2) = N3.frac (21284999328551533129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082F04AtanDown ^ 2)) = N3.frac (-21284999328551533129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21284999328551533129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082F04AtanH1 = N3.frac (2467038964930762403706484877977977474887661823680213456469117309488369079031414749902561640190207003) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b916770517eec127
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082F04AtanH2 = N3.frac (1224409617611906052751436563366446332023165323981611846829731277610438964413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dda4a7e38531ab9f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-21284999328551533129 : Int) * (1224409617611906052751436563366446332023165323981611846829731277610438964413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-26061557888741459765192647855217478461899641720492819715747546294704245225085373959570221538277 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082F04AtanDown ^ 2)) * q11EdgeS000G016082F04AtanH2) = N3.frac (-26061557888741459765192647855217478461899641720492819715747546294704245225085373959570221538277) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-26061557888741459765192647855217478461899641720492819715747546294704245225085373959570221538277 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467038964930762403706484877977977474887661823680213456469117309488369079031414749902561640190207003 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G016082F04AtanDown ^ 2)) * q11EdgeS000G016082F04AtanH2)) = N3.frac (2467038964930762403706484877977977474887661823680213456469117309488369079031414749902561640190207003) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467038964930762403706484877977977474887661823680213456469117309488369079031414749902561640190207003 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467038964930762403706484877977977474887661823680213456469117309488369079031414749902561640190207003 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G016082F04AtanDown ^ 2)) * q11EdgeS000G016082F04AtanH2)) = q11EdgeS000G016082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082F04AtanDown ^ 2) 1 4 q11EdgeS000G016082F04AtanH2 q11EdgeS000G016082F04AtanH1 q11EdgeS000G016082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_43d62f96da562d23 : q11EdgeS000G016082F04AtanH0 = N3.frac (8947443316648426201410710817610442269341076446757357131049277720499735762866922169568291318758634348279286925514562542245453) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G016082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F04AtanH0_exact : hsum (-q11EdgeS000G016082F04AtanDown ^ 2) 0 6 = q11EdgeS000G016082F04AtanH0 := by
  have hBridge1 : q11EdgeS000G016082F04AtanDown = N3.frac (4613566877) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4613566877 : Int) * (4613566877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (21284999328551533129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082F04AtanDown * q11EdgeS000G016082F04AtanDown) = N3.frac (21284999328551533129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082F04AtanDown ^ 2) = (q11EdgeS000G016082F04AtanDown * q11EdgeS000G016082F04AtanDown) := pow_two q11EdgeS000G016082F04AtanDown
  have hBridge8 : (q11EdgeS000G016082F04AtanDown ^ 2) = N3.frac (21284999328551533129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082F04AtanDown ^ 2)) = N3.frac (-21284999328551533129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21284999328551533129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082F04AtanH0 = N3.frac (8947443316648426201410710817610442269341076446757357131049277720499735762866922169568291318758634348279286925514562542245453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_43d62f96da562d23
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082F04AtanH1 = N3.frac (2467038964930762403706484877977977474887661823680213456469117309488369079031414749902561640190207003) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b916770517eec127
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-21284999328551533129 : Int) * (2467038964930762403706484877977977474887661823680213456469117309488369079031414749902561640190207003 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-52510922712061747049113379993875211354125395902340908956949913608247421432569823429830357043237646117565371007522302387 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082F04AtanDown ^ 2)) * q11EdgeS000G016082F04AtanH1) = N3.frac (-52510922712061747049113379993875211354125395902340908956949913608247421432569823429830357043237646117565371007522302387) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-52510922712061747049113379993875211354125395902340908956949913608247421432569823429830357043237646117565371007522302387 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947443316648426201410710817610442269341076446757357131049277720499735762866922169568291318758634348279286925514562542245453 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G016082F04AtanDown ^ 2)) * q11EdgeS000G016082F04AtanH1)) = N3.frac (8947443316648426201410710817610442269341076446757357131049277720499735762866922169568291318758634348279286925514562542245453) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947443316648426201410710817610442269341076446757357131049277720499735762866922169568291318758634348279286925514562542245453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947443316648426201410710817610442269341076446757357131049277720499735762866922169568291318758634348279286925514562542245453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G016082F04AtanDown ^ 2)) * q11EdgeS000G016082F04AtanH1)) = q11EdgeS000G016082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082F04AtanDown ^ 2) 0 5 q11EdgeS000G016082F04AtanH1 q11EdgeS000G016082F04AtanH0 q11EdgeS000G016082F04AtanH1_exact hBridge33
theorem q11EdgeS000G016082F04AtanP0_exact : (q11EdgeS000G016082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G016082F04AtanP0 := by
  have hBridge1 : q11EdgeS000G016082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G016082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1189b71cb8be3253 : q11EdgeS000G016082F04AtanP1 = N3.frac (21284999328551533129) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G016082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F04AtanP1_exact : (q11EdgeS000G016082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G016082F04AtanP1 := by
  have hBridge1 : q11EdgeS000G016082F04AtanP1 = N3.frac (21284999328551533129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1189b71cb8be3253
  have hBridge2 : q11EdgeS000G016082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G016082F04AtanDown = N3.frac (4613566877) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4613566877 : Int) * (4613566877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (21284999328551533129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082F04AtanDown * q11EdgeS000G016082F04AtanDown) = N3.frac (21284999328551533129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F04AtanDown ^ 2) = (q11EdgeS000G016082F04AtanDown * q11EdgeS000G016082F04AtanDown) := pow_two q11EdgeS000G016082F04AtanDown
  have hBridge10 : (q11EdgeS000G016082F04AtanDown ^ 2) = N3.frac (21284999328551533129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (21284999328551533129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (21284999328551533129 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082F04AtanP0 * (q11EdgeS000G016082F04AtanDown ^ 2)) = N3.frac (21284999328551533129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21284999328551533129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (21284999328551533129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082F04AtanP0 * (q11EdgeS000G016082F04AtanDown ^ 2)) = q11EdgeS000G016082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F04AtanDown ^ 2) 0 q11EdgeS000G016082F04AtanP0 q11EdgeS000G016082F04AtanP1 q11EdgeS000G016082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_af658925269f6123 : q11EdgeS000G016082F04AtanP2 = N3.frac (453051196416439216144573663416384530641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G016082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F04AtanP2_exact : (q11EdgeS000G016082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G016082F04AtanP2 := by
  have hBridge1 : q11EdgeS000G016082F04AtanP2 = N3.frac (453051196416439216144573663416384530641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_af658925269f6123
  have hBridge2 : q11EdgeS000G016082F04AtanP1 = N3.frac (21284999328551533129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1189b71cb8be3253
  have hBridge3 : q11EdgeS000G016082F04AtanDown = N3.frac (4613566877) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4613566877 : Int) * (4613566877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (21284999328551533129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082F04AtanDown * q11EdgeS000G016082F04AtanDown) = N3.frac (21284999328551533129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F04AtanDown ^ 2) = (q11EdgeS000G016082F04AtanDown * q11EdgeS000G016082F04AtanDown) := pow_two q11EdgeS000G016082F04AtanDown
  have hBridge10 : (q11EdgeS000G016082F04AtanDown ^ 2) = N3.frac (21284999328551533129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21284999328551533129 : Int) * (21284999328551533129 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (453051196416439216144573663416384530641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082F04AtanP1 * (q11EdgeS000G016082F04AtanDown ^ 2)) = N3.frac (453051196416439216144573663416384530641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (453051196416439216144573663416384530641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (453051196416439216144573663416384530641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082F04AtanP1 * (q11EdgeS000G016082F04AtanDown ^ 2)) = q11EdgeS000G016082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F04AtanDown ^ 2) 1 q11EdgeS000G016082F04AtanP1 q11EdgeS000G016082F04AtanP2 q11EdgeS000G016082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_315f3180153e3d4b : q11EdgeS000G016082F04AtanP3 = N3.frac (9643194411523377467746849484582766947838311799299627105689) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G016082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F04AtanP3_exact : (q11EdgeS000G016082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G016082F04AtanP3 := by
  have hBridge1 : q11EdgeS000G016082F04AtanP3 = N3.frac (9643194411523377467746849484582766947838311799299627105689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_315f3180153e3d4b
  have hBridge2 : q11EdgeS000G016082F04AtanP2 = N3.frac (453051196416439216144573663416384530641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_af658925269f6123
  have hBridge3 : q11EdgeS000G016082F04AtanDown = N3.frac (4613566877) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4613566877 : Int) * (4613566877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (21284999328551533129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082F04AtanDown * q11EdgeS000G016082F04AtanDown) = N3.frac (21284999328551533129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F04AtanDown ^ 2) = (q11EdgeS000G016082F04AtanDown * q11EdgeS000G016082F04AtanDown) := pow_two q11EdgeS000G016082F04AtanDown
  have hBridge10 : (q11EdgeS000G016082F04AtanDown ^ 2) = N3.frac (21284999328551533129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (453051196416439216144573663416384530641 : Int) * (21284999328551533129 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (9643194411523377467746849484582766947838311799299627105689 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082F04AtanP2 * (q11EdgeS000G016082F04AtanDown ^ 2)) = N3.frac (9643194411523377467746849484582766947838311799299627105689) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9643194411523377467746849484582766947838311799299627105689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (9643194411523377467746849484582766947838311799299627105689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082F04AtanP2 * (q11EdgeS000G016082F04AtanDown ^ 2)) = q11EdgeS000G016082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F04AtanDown ^ 2) 2 q11EdgeS000G016082F04AtanP2 q11EdgeS000G016082F04AtanP3 q11EdgeS000G016082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_93c914a9d9c7f0f5 : q11EdgeS000G016082F04AtanP4 = N3.frac (205255386574366986044624834984895857321243048414966077707986293323125867870881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G016082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F04AtanP4_exact : (q11EdgeS000G016082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G016082F04AtanP4 := by
  have hBridge1 : q11EdgeS000G016082F04AtanP4 = N3.frac (205255386574366986044624834984895857321243048414966077707986293323125867870881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_93c914a9d9c7f0f5
  have hBridge2 : q11EdgeS000G016082F04AtanP3 = N3.frac (9643194411523377467746849484582766947838311799299627105689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_315f3180153e3d4b
  have hBridge3 : q11EdgeS000G016082F04AtanDown = N3.frac (4613566877) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4613566877 : Int) * (4613566877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (21284999328551533129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082F04AtanDown * q11EdgeS000G016082F04AtanDown) = N3.frac (21284999328551533129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F04AtanDown ^ 2) = (q11EdgeS000G016082F04AtanDown * q11EdgeS000G016082F04AtanDown) := pow_two q11EdgeS000G016082F04AtanDown
  have hBridge10 : (q11EdgeS000G016082F04AtanDown ^ 2) = N3.frac (21284999328551533129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9643194411523377467746849484582766947838311799299627105689 : Int) * (21284999328551533129 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (205255386574366986044624834984895857321243048414966077707986293323125867870881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082F04AtanP3 * (q11EdgeS000G016082F04AtanDown ^ 2)) = N3.frac (205255386574366986044624834984895857321243048414966077707986293323125867870881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (205255386574366986044624834984895857321243048414966077707986293323125867870881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (205255386574366986044624834984895857321243048414966077707986293323125867870881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082F04AtanP3 * (q11EdgeS000G016082F04AtanDown ^ 2)) = q11EdgeS000G016082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F04AtanDown ^ 2) 3 q11EdgeS000G016082F04AtanP3 q11EdgeS000G016082F04AtanP4 q11EdgeS000G016082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_49c28f4a5643192a : q11EdgeS000G016082F04AtanP5 = N3.frac (4368860765416986665586690205673110482102970445564747165819088764883087813136734293735635565916649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G016082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F04AtanP5_exact : (q11EdgeS000G016082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G016082F04AtanP5 := by
  have hBridge1 : q11EdgeS000G016082F04AtanP5 = N3.frac (4368860765416986665586690205673110482102970445564747165819088764883087813136734293735635565916649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_49c28f4a5643192a
  have hBridge2 : q11EdgeS000G016082F04AtanP4 = N3.frac (205255386574366986044624834984895857321243048414966077707986293323125867870881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_93c914a9d9c7f0f5
  have hBridge3 : q11EdgeS000G016082F04AtanDown = N3.frac (4613566877) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4613566877 : Int) * (4613566877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (21284999328551533129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082F04AtanDown * q11EdgeS000G016082F04AtanDown) = N3.frac (21284999328551533129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F04AtanDown ^ 2) = (q11EdgeS000G016082F04AtanDown * q11EdgeS000G016082F04AtanDown) := pow_two q11EdgeS000G016082F04AtanDown
  have hBridge10 : (q11EdgeS000G016082F04AtanDown ^ 2) = N3.frac (21284999328551533129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (205255386574366986044624834984895857321243048414966077707986293323125867870881 : Int) * (21284999328551533129 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4368860765416986665586690205673110482102970445564747165819088764883087813136734293735635565916649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082F04AtanP4 * (q11EdgeS000G016082F04AtanDown ^ 2)) = N3.frac (4368860765416986665586690205673110482102970445564747165819088764883087813136734293735635565916649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4368860765416986665586690205673110482102970445564747165819088764883087813136734293735635565916649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4368860765416986665586690205673110482102970445564747165819088764883087813136734293735635565916649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082F04AtanP4 * (q11EdgeS000G016082F04AtanDown ^ 2)) = q11EdgeS000G016082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F04AtanDown ^ 2) 4 q11EdgeS000G016082F04AtanP4 q11EdgeS000G016082F04AtanP5 q11EdgeS000G016082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9932a0fbad4541a7 : q11EdgeS000G016082F04AtanP6 = N3.frac (92991198458435698264913427398918642269120026136006453794986058106566957975605093755038628000054393851485567176164721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G016082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F04AtanP6_exact : (q11EdgeS000G016082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G016082F04AtanP6 := by
  have hBridge1 : q11EdgeS000G016082F04AtanP6 = N3.frac (92991198458435698264913427398918642269120026136006453794986058106566957975605093755038628000054393851485567176164721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9932a0fbad4541a7
  have hBridge2 : q11EdgeS000G016082F04AtanP5 = N3.frac (4368860765416986665586690205673110482102970445564747165819088764883087813136734293735635565916649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_49c28f4a5643192a
  have hBridge3 : q11EdgeS000G016082F04AtanDown = N3.frac (4613566877) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4613566877 : Int) * (4613566877 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (21284999328551533129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082F04AtanDown * q11EdgeS000G016082F04AtanDown) = N3.frac (21284999328551533129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082F04AtanDown ^ 2) = (q11EdgeS000G016082F04AtanDown * q11EdgeS000G016082F04AtanDown) := pow_two q11EdgeS000G016082F04AtanDown
  have hBridge10 : (q11EdgeS000G016082F04AtanDown ^ 2) = N3.frac (21284999328551533129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4368860765416986665586690205673110482102970445564747165819088764883087813136734293735635565916649 : Int) * (21284999328551533129 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (92991198458435698264913427398918642269120026136006453794986058106566957975605093755038628000054393851485567176164721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082F04AtanP5 * (q11EdgeS000G016082F04AtanDown ^ 2)) = N3.frac (92991198458435698264913427398918642269120026136006453794986058106566957975605093755038628000054393851485567176164721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (92991198458435698264913427398918642269120026136006453794986058106566957975605093755038628000054393851485567176164721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (92991198458435698264913427398918642269120026136006453794986058106566957975605093755038628000054393851485567176164721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082F04AtanP5 * (q11EdgeS000G016082F04AtanDown ^ 2)) = q11EdgeS000G016082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082F04AtanDown ^ 2) 5 q11EdgeS000G016082F04AtanP5 q11EdgeS000G016082F04AtanP6 q11EdgeS000G016082F04AtanP5_exact hBridge19
def q11EdgeS000G016082F04AtanSeries : QI := ⟨((648752107351177560729322033962406858241371721885787418203766082188328820947560403438607803908056861728098519959027428549847304235071013422625965297870565752523 : Rat) / (45045 * 2 ^ 520)), ((648752107491796724178305904027964021770913278851566162292356661201962572402438157362691522147031824889340911057566262220567335203700144537974364135754122707253 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G016082F04AtanShifted : QI := ⟨((648752107351177560729322033962406858241371721885787418203766082188328820947560403438607803908056861728098519959027428549847304235071013422625965297870565752523 : Rat) / (45045 * 2 ^ 520)), ((648752107491796724178305904027964021770913278851566162292356661201962572402438157362691522147031824889340911057566262220567335203700144537974364135754122707253 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G016082F04AtanPositive : QI := ⟨((4619900631239512320790387146287878351248959658511414948679829325647901525082804470891848075485354213139259252241471897144745593320757680362663613966497942237753590239153811807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4619900631242194418496648702847765578308475437257110675794856655316919731333382622026751329040258073333101074648861097064314624308214999035626828816189364652649096006230937249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G016082F04AtanValue : QI := ⟨((215311910797 : Rat) / 137438953472), ((861247643189 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_f882e5c0ed83c732 : q11EdgeS000G016082F04AtanSeries.lo = N3.frac (648752107351177560729322033962406858241371721885787418203766082188328820947560403438607803908056861728098519959027428549847304235071013422625965297870565752523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f21f31013e23205b : q11EdgeS000G016082F04AtanSeries.hi = N3.frac (648752107491796724178305904027964021770913278851566162292356661201962572402438157362691522147031824889340911057566262220567335203700144537974364135754122707253) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F04AtanSeries_exact : atser q11EdgeS000G016082F04AtanRatio = q11EdgeS000G016082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G016082F04AtanRatio q11EdgeS000G016082F04AtanDown q11EdgeS000G016082F04AtanUp q11EdgeS000G016082F04AtanH0 q11EdgeS000G016082F04AtanP6 q11EdgeS000G016082F04AtanSeries
    q11EdgeS000G016082F04AtanDown_exact q11EdgeS000G016082F04AtanUp_exact q11EdgeS000G016082F04AtanH0_exact q11EdgeS000G016082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082F04AtanDown = N3.frac (4613566877) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G016082F04AtanUp = N3.frac (2306783439) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G016082F04AtanH0 = N3.frac (8947443316648426201410710817610442269341076446757357131049277720499735762866922169568291318758634348279286925514562542245453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_43d62f96da562d23
  have hBridge7 : q11EdgeS000G016082F04AtanP6 = N3.frac (92991198458435698264913427398918642269120026136006453794986058106566957975605093755038628000054393851485567176164721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9932a0fbad4541a7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (4613566877 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4613566877 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G016082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (4613566877 : Int) * (8947443316648426201410710817610442269341076446757357131049277720499735762866922169568291318758634348279286925514562542245453 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (41279628119524201777007386101153124743152702910284596915868695946071644802815158680457246217711484186975800104733151926048535164660281 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G016082F04AtanDown * q11EdgeS000G016082F04AtanH0) = N3.frac (41279628119524201777007386101153124743152702910284596915868695946071644802815158680457246217711484186975800104733151926048535164660281) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4613566877 : Int) * (92991198458435698264913427398918642269120026136006453794986058106566957975605093755038628000054393851485567176164721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (429021113060372398749370959920195313590624272518453672286778626357254653498902634580725765996575705671526269967511980701546317 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G016082F04AtanDown * q11EdgeS000G016082F04AtanP6) = N3.frac (429021113060372398749370959920195313590624272518453672286778626357254653498902634580725765996575705671526269967511980701546317) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (429021113060372398749370959920195313590624272518453672286778626357254653498902634580725765996575705671526269967511980701546317 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (429021113060372398749370959920195313590624272518453672286778626357254653498902634580725765996575705671526269967511980701546317 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G016082F04AtanDown * q11EdgeS000G016082F04AtanP6) / (13 : Rat)) = N3.frac (429021113060372398749370959920195313590624272518453672286778626357254653498902634580725765996575705671526269967511980701546317) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((41279628119524201777007386101153124743152702910284596915868695946071644802815158680457246217711484186975800104733151926048535164660281 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (429021113060372398749370959920195313590624272518453672286778626357254653498902634580725765996575705671526269967511980701546317 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (648752107351177560729322033962406858241371721885787418203766082188328820947560403438607803908056861728098519959027428549847304235071013422625965297870565752523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G016082F04AtanDown * q11EdgeS000G016082F04AtanH0) - ((q11EdgeS000G016082F04AtanDown * q11EdgeS000G016082F04AtanP6) / (13 : Rat))) = N3.frac (648752107351177560729322033962406858241371721885787418203766082188328820947560403438607803908056861728098519959027428549847304235071013422625965297870565752523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((41279628119524201777007386101153124743152702910284596915868695946071644802815158680457246217711484186975800104733151926048535164660281 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (429021113060372398749370959920195313590624272518453672286778626357254653498902634580725765996575705671526269967511980701546317 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (648752107351177560729322033965379974554880102609120558956013035711511847156113287387555179788712636476845915216671858108203573875374690473500823324132281729333 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G016082F04AtanDown * q11EdgeS000G016082F04AtanH0) + ((q11EdgeS000G016082F04AtanDown * q11EdgeS000G016082F04AtanP6) / (13 : Rat))) = N3.frac (648752107351177560729322033965379974554880102609120558956013035711511847156113287387555179788712636476845915216671858108203573875374690473500823324132281729333) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2306783439 : Int) * 1099511627776 - (4613566877 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G016082F04AtanUp - q11EdgeS000G016082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((648752107351177560729322033965379974554880102609120558956013035711511847156113287387555179788712636476845915216671858108203573875374690473500823324132281729333 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (648752107491796724178305904027964021770913278851566162292356661201962572402438157362691522147031824889340911057566262220567335203700144537974364135754122707253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G016082F04AtanDown * q11EdgeS000G016082F04AtanH0) + ((q11EdgeS000G016082F04AtanDown * q11EdgeS000G016082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G016082F04AtanUp - q11EdgeS000G016082F04AtanDown)) = N3.frac (648752107491796724178305904027964021770913278851566162292356661201962572402438157362691522147031824889340911057566262220567335203700144537974364135754122707253) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G016082F04AtanSeries.lo = N3.frac (648752107351177560729322033962406858241371721885787418203766082188328820947560403438607803908056861728098519959027428549847304235071013422625965297870565752523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f882e5c0ed83c732
  have hBridge52 : q11EdgeS000G016082F04AtanSeries.hi = N3.frac (648752107491796724178305904027964021770913278851566162292356661201962572402438157362691522147031824889340911057566262220567335203700144537974364135754122707253) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f21f31013e23205b
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (648752107351177560729322033962406858241371721885787418203766082188328820947560403438607803908056861728098519959027428549847304235071013422625965297870565752523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (648752107351177560729322033962406858241371721885787418203766082188328820947560403438607803908056861728098519959027428549847304235071013422625965297870565752523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G016082F04AtanDown * q11EdgeS000G016082F04AtanH0) - ((q11EdgeS000G016082F04AtanDown * q11EdgeS000G016082F04AtanP6) / (13 : Rat))) = q11EdgeS000G016082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (648752107491796724178305904027964021770913278851566162292356661201962572402438157362691522147031824889340911057566262220567335203700144537974364135754122707253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (648752107491796724178305904027964021770913278851566162292356661201962572402438157362691522147031824889340911057566262220567335203700144537974364135754122707253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G016082F04AtanDown * q11EdgeS000G016082F04AtanH0) + ((q11EdgeS000G016082F04AtanDown * q11EdgeS000G016082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G016082F04AtanUp - q11EdgeS000G016082F04AtanDown)) = q11EdgeS000G016082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c069f6412d954a8d : q11EdgeS000G016082F04AtanShifted.lo = N3.frac (648752107351177560729322033962406858241371721885787418203766082188328820947560403438607803908056861728098519959027428549847304235071013422625965297870565752523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4d2a88ca5c2f2aec : q11EdgeS000G016082F04AtanShifted.hi = N3.frac (648752107491796724178305904027964021770913278851566162292356661201962572402438157362691522147031824889340911057566262220567335203700144537974364135754122707253) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F04AtanShifted_exact : atanS q11EdgeS000G016082F04AtanReduced = q11EdgeS000G016082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G016082F04AtanReduced q11EdgeS000G016082F04AtanRatio q11EdgeS000G016082F04AtanIndex q11EdgeS000G016082F04AtanSeries q11EdgeS000G016082F04AtanShifted
    q11EdgeS000G016082F04AtanIndex_exact q11EdgeS000G016082F04AtanRatio_exact q11EdgeS000G016082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082F04AtanSeries.lo = N3.frac (648752107351177560729322033962406858241371721885787418203766082188328820947560403438607803908056861728098519959027428549847304235071013422625965297870565752523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f882e5c0ed83c732
  have hBridge5 : q11EdgeS000G016082F04AtanSeries.hi = N3.frac (648752107491796724178305904027964021770913278851566162292356661201962572402438157362691522147031824889340911057566262220567335203700144537974364135754122707253) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f21f31013e23205b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (648752107351177560729322033962406858241371721885787418203766082188328820947560403438607803908056861728098519959027428549847304235071013422625965297870565752523 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (648752107351177560729322033962406858241371721885787418203766082188328820947560403438607803908056861728098519959027428549847304235071013422625965297870565752523 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G016082F04AtanSeries.lo) = N3.frac (648752107351177560729322033962406858241371721885787418203766082188328820947560403438607803908056861728098519959027428549847304235071013422625965297870565752523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (648752107491796724178305904027964021770913278851566162292356661201962572402438157362691522147031824889340911057566262220567335203700144537974364135754122707253 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (648752107491796724178305904027964021770913278851566162292356661201962572402438157362691522147031824889340911057566262220567335203700144537974364135754122707253 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G016082F04AtanSeries.hi) = N3.frac (648752107491796724178305904027964021770913278851566162292356661201962572402438157362691522147031824889340911057566262220567335203700144537974364135754122707253) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G016082F04AtanShifted.lo = N3.frac (648752107351177560729322033962406858241371721885787418203766082188328820947560403438607803908056861728098519959027428549847304235071013422625965297870565752523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c069f6412d954a8d
  have hBridge17 : q11EdgeS000G016082F04AtanShifted.hi = N3.frac (648752107491796724178305904027964021770913278851566162292356661201962572402438157362691522147031824889340911057566262220567335203700144537974364135754122707253) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d2a88ca5c2f2aec
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (648752107351177560729322033962406858241371721885787418203766082188328820947560403438607803908056861728098519959027428549847304235071013422625965297870565752523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (648752107351177560729322033962406858241371721885787418203766082188328820947560403438607803908056861728098519959027428549847304235071013422625965297870565752523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G016082F04AtanSeries.lo) = q11EdgeS000G016082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (648752107491796724178305904027964021770913278851566162292356661201962572402438157362691522147031824889340911057566262220567335203700144537974364135754122707253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (648752107491796724178305904027964021770913278851566162292356661201962572402438157362691522147031824889340911057566262220567335203700144537974364135754122707253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G016082F04AtanSeries.hi) = q11EdgeS000G016082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G016082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3f8b8f4acd1900f5 : q11EdgeS000G016082F04AtanPositive.lo = N3.frac (4619900631239512320790387146287878351248959658511414948679829325647901525082804470891848075485354213139259252241471897144745593320757680362663613966497942237753590239153811807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e80c4c2c4c895c8b : q11EdgeS000G016082F04AtanPositive.hi = N3.frac (4619900631242194418496648702847765578308475437257110675794856655316919731333382622026751329040258073333101074648861097064314624308214999035626828816189364652649096006230937249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082F04AtanPositive_exact : atanP q11EdgeS000G016082F04AtanMagnitude = q11EdgeS000G016082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G016082F04AtanMagnitude q11EdgeS000G016082F04AtanReduced q11EdgeS000G016082F04AtanShifted q11EdgeS000G016082F04AtanPositive
    q11EdgeS000G016082F04AtanReduced_exact q11EdgeS000G016082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082F04AtanMagnitude = N3.frac (34535483640992351981461) (144911394650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (144911394650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144911394649999999999 rfl
  have hInt7 : (1 : Int) * 144911394650000000000 < (34535483640992351981461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34390572246342351981460 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G016082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G016082F04AtanShifted.lo = N3.frac (648752107351177560729322033962406858241371721885787418203766082188328820947560403438607803908056861728098519959027428549847304235071013422625965297870565752523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c069f6412d954a8d
  have hBridge24 : q11EdgeS000G016082F04AtanShifted.hi = N3.frac (648752107491796724178305904027964021770913278851566162292356661201962572402438157362691522147031824889340911057566262220567335203700144537974364135754122707253) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d2a88ca5c2f2aec
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (648752107491796724178305904027964021770913278851566162292356661201962572402438157362691522147031824889340911057566262220567335203700144537974364135754122707253 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4619900631239512320790387146287878351248959658511414948679829325647901525082804470891848075485354213139259252241471897144745593320757680362663613966497942237753590239153811807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G016082F04AtanShifted.hi) = N3.frac (4619900631239512320790387146287878351248959658511414948679829325647901525082804470891848075485354213139259252241471897144745593320757680362663613966497942237753590239153811807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (648752107351177560729322033962406858241371721885787418203766082188328820947560403438607803908056861728098519959027428549847304235071013422625965297870565752523 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4619900631242194418496648702847765578308475437257110675794856655316919731333382622026751329040258073333101074648861097064314624308214999035626828816189364652649096006230937249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G016082F04AtanShifted.lo) = N3.frac (4619900631242194418496648702847765578308475437257110675794856655316919731333382622026751329040258073333101074648861097064314624308214999035626828816189364652649096006230937249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G016082F04AtanPositive.lo = N3.frac (4619900631239512320790387146287878351248959658511414948679829325647901525082804470891848075485354213139259252241471897144745593320757680362663613966497942237753590239153811807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f8b8f4acd1900f5
  have hBridge46 : q11EdgeS000G016082F04AtanPositive.hi = N3.frac (4619900631242194418496648702847765578308475437257110675794856655316919731333382622026751329040258073333101074648861097064314624308214999035626828816189364652649096006230937249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e80c4c2c4c895c8b
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4619900631239512320790387146287878351248959658511414948679829325647901525082804470891848075485354213139259252241471897144745593320757680362663613966497942237753590239153811807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4619900631239512320790387146287878351248959658511414948679829325647901525082804470891848075485354213139259252241471897144745593320757680362663613966497942237753590239153811807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G016082F04AtanShifted.hi) = q11EdgeS000G016082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4619900631242194418496648702847765578308475437257110675794856655316919731333382622026751329040258073333101074648861097064314624308214999035626828816189364652649096006230937249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4619900631242194418496648702847765578308475437257110675794856655316919731333382622026751329040258073333101074648861097064314624308214999035626828816189364652649096006230937249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G016082F04AtanShifted.lo) = q11EdgeS000G016082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G016082F04AtanValue_exact : atanI q11EdgeS000G016082F04AtanArgument = q11EdgeS000G016082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G016082F04AtanArgument q11EdgeS000G016082F04AtanMagnitude q11EdgeS000G016082F04AtanPositive q11EdgeS000G016082F04AtanValue
    q11EdgeS000G016082F04AtanMagnitude_exact q11EdgeS000G016082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082F04AtanArgument = N3.frac (34535483640992351981461) (144911394650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (144911394650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144911394649999999999 rfl
  have hInt7 : (0 : Int) * 144911394650000000000 ≤ (34535483640992351981461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34535483640992351981461 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G016082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G016082F04AtanPositive.lo = N3.frac (4619900631239512320790387146287878351248959658511414948679829325647901525082804470891848075485354213139259252241471897144745593320757680362663613966497942237753590239153811807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f8b8f4acd1900f5
  have hBridge10 : q11EdgeS000G016082F04AtanPositive.hi = N3.frac (4619900631242194418496648702847765578308475437257110675794856655316919731333382622026751329040258073333101074648861097064314624308214999035626828816189364652649096006230937249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e80c4c2c4c895c8b
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1722495286376 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4619900631239512320790387146287878351248959658511414948679829325647901525082804470891848075485354213139259252241471897144745593320757680362663613966497942237753590239153811807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2498136576613535729010502302710880402951799013198168054425440567330624259622640904517877334430395985628603864925509596579216473901899755512607983310008367040112748749737951232 rfl
  have hInt13 : (4619900631239512320790387146287878351248959658511414948679829325647901525082804470891848075485354213139259252241471897144745593320757680362663613966497942237753590239153811807 : Int) * 1099511627776 < ((1722495286376 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 450861022040098481684380295161103673280173806082029014420056626187182677558330401976460691746011069548629948805009271392987352520288395089135687195260471359887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G016082F04AtanPositive.lo) = N3.frac (1722495286376) 1099511627776 := root129_rdn_cert (1722495286376 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1722495286378 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4619900631242194418496648702847765578308475437257110675794856655316919731333382622026751329040258073333101074648861097064314624308214999035626828816189364652649096006230937249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2498136592825821479088715556038004245755998667769570620688730644165698017879687682454341217170941976666180265122624266025193740913856165665095343511309903545878453218101428223 rfl
  have hInt17 : (4619900631242194418496648702847765578308475437257110675794856655316919731333382622026751329040258073333101074648861097064314624308214999035626828816189364652649096006230937249 : Int) * 1099511627776 ≤ (1722495286378 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 450861005827812731606167041833979830475974151510626448156766549352108919301283624039996809005465078511053548607894601947010085508331984936648326993958934854121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G016082F04AtanPositive.hi) = N3.frac (1722495286378) 1099511627776 := root129_rup_cert (1722495286378 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G016082F04AtanValue.lo = N3.frac (215311910797) (137438953472) := rfl
  have hBridge20 : q11EdgeS000G016082F04AtanValue.hi = N3.frac (861247643189) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1722495286376 : Int) * 137438953472 = (215311910797 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G016082F04AtanPositive.lo) = q11EdgeS000G016082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1722495286378 : Int) * 549755813888 = (861247643189 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G016082F04AtanPositive.hi) = q11EdgeS000G016082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G016082F04 : EV := ⟨⟨((891226798611 : Rat) / 137438953472), ((3564907194555 : Rat) / 549755813888)⟩, ⟨((4249388219311 : Rat) / 2199023255552), ((4249388219375 : Rat) / 2199023255552)⟩, ⟨((215311910797 : Rat) / 137438953472), ((861247643189 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G016082F04AtU_exact : edge q11EdgeS000G016082F04U q11EdgeS000G016082Y = q11EdgeS000G016082F04 := by
  refine q11Edge082_exact q11EdgeS000G016082F04U q11EdgeS000G016082Y q11EdgeS000G016082F04LogArgument q11EdgeS000G016082F04AtanArgument q11EdgeS000G016082F04LogValue q11EdgeS000G016082F04AtanValue q11EdgeS000G016082F04
    q11EdgeS000G016082F04LogArgument_exact q11EdgeS000G016082F04AtanArgument_exact q11EdgeS000G016082F04LogValue_exact q11EdgeS000G016082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082F04U = N3.frac (34535483640992351981461) (5000800873831521445000) := rfl
  have hBridge5 : q11EdgeS000G016082Y = N3.frac (28982278930000000) (1000160174766304289) := rfl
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
  have hInt17 : 0 < (5000800873831521445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000800873831521444999 rfl
  have hInt18 : (0 : Int) * 5000800873831521445000 ≤ (34535483640992351981461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34535483640992351981461 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G016082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000160174766304289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000160174766304288 rfl
  have hInt22 : (0 : Int) * 1000160174766304289 ≤ (28982278930000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28982278930000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G016082F04LogValue.lo = N3.frac (4249388219311) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G016082F04LogValue.hi = N3.frac (4249388219375) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4249388219311 : Int) * (2199023255552 : Int) = (4249388219311 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F04LogValue.lo) = N3.frac (4249388219311) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4249388219375 : Int) * (2199023255552 : Int) = (4249388219375 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F04LogValue.hi) = N3.frac (4249388219375) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G016082F04AtanValue.lo = N3.frac (215311910797) (137438953472) := rfl
  have hBridge37 : q11EdgeS000G016082F04AtanValue.hi = N3.frac (861247643189) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4249388219311 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2050364963759 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F04LogValue.lo) - (1 : Rat)) = N3.frac (2050364963759) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10996877417940278691941203312640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34535483640992351981461 : Int) * (2050364963759 : Int) * (10996877417940278691941203312640000 : Int) = (70810345663962821137264455104871899 : Int) * 5000800873831521445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G016082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F04LogValue.lo) - (1 : Rat))) = N3.frac (70810345663962821137264455104871899) (10996877417940278691941203312640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1073913810345730341009883136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28982278930000000 : Int) * (215311910797 : Int) * (1073913810345730341009883136 : Int) = (48751795747421348493828125 : Int) * 1000160174766304289 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS000G016082Y * q11EdgeS000G016082F04AtanValue.lo) = N3.frac (48751795747421348493828125) (1073913810345730341009883136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10996877417940278691941203312640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1073913810345730341009883136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10996877417940278691941203312640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((70810345663962821137264455104871899 : Int) * 1073913810345730341009883136 + (48751795747421348493828125 : Int) * 10996877417940278691941203312640000) * (10996877417940278691941203312640000 : Int) = (71309564052416415745841255104871899 : Int) * 10996877417940278691941203312640000 * 1073913810345730341009883136 := rfl
  have hBridge57 : ((q11EdgeS000G016082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082F04AtanValue.lo)) = N3.frac (71309564052416415745841255104871899) (10996877417940278691941203312640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4249388219375 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2050364963823 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F04LogValue.hi) - (1 : Rat)) = N3.frac (2050364963823) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10996877417940278691941203312640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34535483640992351981461 : Int) * (2050364963823 : Int) * (10996877417940278691941203312640000 : Int) = (70810345666173092090287965631685403 : Int) * 5000800873831521445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G016082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F04LogValue.hi) - (1 : Rat))) = N3.frac (70810345666173092090287965631685403) (10996877417940278691941203312640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295655241382921364039532544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28982278930000000 : Int) * (861247643189 : Int) * (4295655241382921364039532544 : Int) = (195007182989911818029453125 : Int) * 1000160174766304289 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G016082Y * q11EdgeS000G016082F04AtanValue.hi) = N3.frac (195007182989911818029453125) (4295655241382921364039532544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10996877417940278691941203312640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295655241382921364039532544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10996877417940278691941203312640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((70810345666173092090287965631685403 : Int) * 4295655241382921364039532544 + (195007182989911818029453125 : Int) * 10996877417940278691941203312640000) * (10996877417940278691941203312640000 : Int) = (71309564054627266344443365631685403 : Int) * 10996877417940278691941203312640000 * 4295655241382921364039532544 := rfl
  have hBridge77 : ((q11EdgeS000G016082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082F04AtanValue.hi)) = N3.frac (71309564054627266344443365631685403) (10996877417940278691941203312640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10996877417940278691941203312640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7129814388888 : Int) * 10996877417940278691941203312640000 ≤ (71309564052416415745841255104871899 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1192773230296995914848451505946624 rfl
  have hInt80 : (71309564052416415745841255104871899 : Int) * 1099511627776 < ((7129814388888 : Int)+1) * 10996877417940278691941203312640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9804104187643282777092751806693375 rfl
  have hBridge81 : (rdn ((q11EdgeS000G016082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082F04AtanValue.lo))) = N3.frac (7129814388888) 1099511627776 := root129_rdn_cert (7129814388888 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10996877417940278691941203312640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7129814389110 : Int)-1) * 10996877417940278691941203312640000 < (71309564054627266344443365631685403 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1738804304045940481623196830793727 rfl
  have hInt84 : (71309564054627266344443365631685403 : Int) * 1099511627776 ≤ (7129814389110 : Int) * 10996877417940278691941203312640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9258073113894338210318006481846272 rfl
  have hBridge85 : (rup ((q11EdgeS000G016082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082F04AtanValue.hi))) = N3.frac (7129814389110) 1099511627776 := root129_rup_cert (7129814389110 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G016082F04.g.lo = N3.frac (891226798611) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7129814388888 : Int) * 137438953472 = (891226798611 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G016082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082F04AtanValue.lo))) = q11EdgeS000G016082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G016082F04.g.hi = N3.frac (3564907194555) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7129814389110 : Int) * 549755813888 = (3564907194555 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G016082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082F04AtanValue.hi))) = q11EdgeS000G016082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G016082F04.l.lo = N3.frac (4249388219311) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4249388219311 : Int) * 2199023255552 = (4249388219311 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F04LogValue.lo) = q11EdgeS000G016082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G016082F04.l.hi = N3.frac (4249388219375) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4249388219375 : Int) * 2199023255552 = (4249388219375 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082F04LogValue.hi) = q11EdgeS000G016082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G016082F04.a.lo = N3.frac (215311910797) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (215311910797 : Int) * 137438953472 = (215311910797 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS000G016082F04AtanValue.lo = q11EdgeS000G016082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G016082F04.a.hi = N3.frac (861247643189) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (861247643189 : Int) * 549755813888 = (861247643189 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G016082F04AtanValue.hi = q11EdgeS000G016082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G016082F04_exact : edge (q11EdgeS000G016082X + frequencyEdge 4) q11EdgeS000G016082Y = q11EdgeS000G016082F04 := by
  rw [q11EdgeS000G016082F04U_exact]
  exact q11EdgeS000G016082F04AtU_exact

end Li2Lean.P0.Q11Data
end
