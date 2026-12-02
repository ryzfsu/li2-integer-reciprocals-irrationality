/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G032.Coordinates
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
def q11EdgeS000G032082E2U : Rat := ((965746374122198 : Rat) / 2385667853775625)
def q11EdgeS000G032082E2LogArgument : Rat := ((951196154516000445023512913704 : Rat) / 5691411108538396866567844140625)
def q11EdgeS000G032082E2AtanArgument : Rat := ((482873187061099 : Rat) / 68062646484375)
theorem q11EdgeS000G032082E2U_exact : q11EdgeS000G032082X - 2 = q11EdgeS000G032082E2U := by
  have hBridge1 : q11EdgeS000G032082X = N3.frac (5737082081673448) (2385667853775625) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (2385667853775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2385667853775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((5737082081673448 : Int) * 1 - (2 : Int) * 2385667853775625) * (2385667853775625 : Int) = (965746374122198 : Int) * 2385667853775625 * 1 := rfl
  have hBridge7 : (q11EdgeS000G032082X - (2 : Rat)) = N3.frac (965746374122198) (2385667853775625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G032082E2U = N3.frac (965746374122198) (2385667853775625) := rfl
  have hInt9 : (2385667853775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2385667853775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (965746374122198 : Int) * 2385667853775625 = (965746374122198 : Int) * 2385667853775625 := rfl
  have hBridge12 : (q11EdgeS000G032082X - (2 : Rat)) = q11EdgeS000G032082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G032082E2LogArgument_exact : q11EdgeS000G032082E2U ^ 2 + q11EdgeS000G032082Y ^ 2 = q11EdgeS000G032082E2LogArgument := by
  have hBridge1 : q11EdgeS000G032082E2U = N3.frac (965746374122198) (2385667853775625) := rfl
  have hInt2 : (2385667853775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2385667853775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5691411108538396866567844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (965746374122198 : Int) * (965746374122198 : Int) * (5691411108538396866567844140625 : Int) = (932666059130172426835036351204 : Int) * 2385667853775625 * 2385667853775625 := rfl
  have hBridge6 : (q11EdgeS000G032082E2U * q11EdgeS000G032082E2U) = N3.frac (932666059130172426835036351204) (5691411108538396866567844140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082E2U ^ 2) = (q11EdgeS000G032082E2U * q11EdgeS000G032082E2U) := pow_two q11EdgeS000G032082E2U
  have hBridge8 : (q11EdgeS000G032082E2U ^ 2) = N3.frac (932666059130172426835036351204) (5691411108538396866567844140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082Y = N3.frac (217800468750) (3817068566041) := rfl
  have hInt10 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14570012437858295978413681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (217800468750 : Int) * (217800468750 : Int) * (14570012437858295978413681 : Int) = (47437044187719726562500 : Int) * 3817068566041 * 3817068566041 := rfl
  have hBridge14 : (q11EdgeS000G032082Y * q11EdgeS000G032082Y) = N3.frac (47437044187719726562500) (14570012437858295978413681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G032082Y ^ 2) = (q11EdgeS000G032082Y * q11EdgeS000G032082Y) := pow_two q11EdgeS000G032082Y
  have hBridge16 : (q11EdgeS000G032082Y ^ 2) = N3.frac (47437044187719726562500) (14570012437858295978413681) := hBridge15.trans hBridge14
  have hInt17 : (5691411108538396866567844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14570012437858295978413681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5691411108538396866567844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((932666059130172426835036351204 : Int) * 14570012437858295978413681 + (47437044187719726562500 : Int) * 5691411108538396866567844140625) * (5691411108538396866567844140625 : Int) = (951196154516000445023512913704 : Int) * 5691411108538396866567844140625 * 14570012437858295978413681 := rfl
  have hBridge21 : ((q11EdgeS000G032082E2U ^ 2) + (q11EdgeS000G032082Y ^ 2)) = N3.frac (951196154516000445023512913704) (5691411108538396866567844140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G032082E2LogArgument = N3.frac (951196154516000445023512913704) (5691411108538396866567844140625) := rfl
  have hInt23 : (5691411108538396866567844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5691411108538396866567844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (951196154516000445023512913704 : Int) * 5691411108538396866567844140625 = (951196154516000445023512913704 : Int) * 5691411108538396866567844140625 := rfl
  have hBridge26 : ((q11EdgeS000G032082E2U ^ 2) + (q11EdgeS000G032082Y ^ 2)) = q11EdgeS000G032082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G032082E2AtanArgument_exact : q11EdgeS000G032082E2U / q11EdgeS000G032082Y = q11EdgeS000G032082E2AtanArgument := by
  have hBridge1 : q11EdgeS000G032082E2U = N3.frac (965746374122198) (2385667853775625) := rfl
  have hBridge2 : q11EdgeS000G032082Y = N3.frac (217800468750) (3817068566041) := rfl
  have hInt3 : (2385667853775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68062646484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (217800468750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (965746374122198 : Int) * 3817068566041 * (68062646484375 : Int) = (482873187061099 : Int) * 2385667853775625 * (217800468750 : Int) := rfl
  have hBridge8 : (q11EdgeS000G032082E2U / q11EdgeS000G032082Y) = N3.frac (482873187061099) (68062646484375) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G032082E2AtanArgument = N3.frac (482873187061099) (68062646484375) := rfl
  have hInt10 : (68062646484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68062646484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (482873187061099 : Int) * 68062646484375 = (482873187061099 : Int) * 68062646484375 := rfl
  have hBridge13 : (q11EdgeS000G032082E2U / q11EdgeS000G032082Y) = q11EdgeS000G032082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G032082E2LogK : Int := -2
def q11EdgeS000G032082E2LogDown : Rat := ((367519130929 : Rat) / 549755813888)
def q11EdgeS000G032082E2LogUp : Rat := ((735038261859 : Rat) / 1099511627776)
def q11EdgeS000G032082E2LogY : Rat := ((-182236682959 : Rat) / 917274944817)
theorem q11EdgeS000G032082E2LogK_exact : logRed q11EdgeS000G032082E2LogArgument = q11EdgeS000G032082E2LogK := by
  have hBridge1 : q11EdgeS000G032082E2LogArgument = N3.frac (951196154516000445023512913704) (5691411108538396866567844140625) := rfl
  have hInt2 : (5691411108538396866567844140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (725674501984295861769980590394 : Int) * 951196154516000445023512913704 + (-121280783017454581762456964959 : Int) * 5691411108538396866567844140625 = 1 := rfl
  have hBridge4 : q11EdgeS000G032082E2LogArgument.num = (951196154516000445023512913704 : Int) ∧ q11EdgeS000G032082E2LogArgument.den = (5691411108538396866567844140625 : Nat) := N3.canonical hInt2 (725674501984295861769980590394) (-121280783017454581762456964959) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 99 ≤ 951196154516000445023512913704 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (951196154516000445023512913704 : Nat) < 2 ^ (99 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 951196154516000445023512913704 = 99 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 102 ≤ 5691411108538396866567844140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (5691411108538396866567844140625 : Nat) < 2 ^ (102 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 5691411108538396866567844140625 = 102 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (5691411108538396866567844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5691411108538396866567844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (951196154516000445023512913704 : Int) * 8 * (5691411108538396866567844140625 : Int) = (7609569236128003560188103309632 : Int) * 5691411108538396866567844140625 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G032082E2LogArgument / pow2z (-3 : Int)) = N3.frac (7609569236128003560188103309632) (5691411108538396866567844140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt41 : 0 < (5691411108538396866567844140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5691411108538396866567844140624 rfl
  have hInt42 : (4 : Int) * 5691411108538396866567844140625 < (7609569236128003560188103309632 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63063274230423214292933366395 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G032082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (99 : Int) - 102 = -3 := rfl
  have he : (Nat.log2 q11EdgeS000G032082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G032082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 951196154516000445023512913704 : Int) - (Nat.log2 5691411108538396866567844140625 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS000G032082E2LogArgument (-3) he hBridge43
theorem q11EdgeS000G032082E2LogDown_exact : rdn (q11EdgeS000G032082E2LogArgument / pow2z q11EdgeS000G032082E2LogK) = q11EdgeS000G032082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS000G032082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS000G032082E2LogK]
  have hBridge9 : pow2z q11EdgeS000G032082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G032082E2LogArgument = N3.frac (951196154516000445023512913704) (5691411108538396866567844140625) := rfl
  have hInt11 : (5691411108538396866567844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5691411108538396866567844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (951196154516000445023512913704 : Int) * 4 * (5691411108538396866567844140625 : Int) = (3804784618064001780094051654816 : Int) * 5691411108538396866567844140625 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS000G032082E2LogArgument / pow2z q11EdgeS000G032082E2LogK) = N3.frac (3804784618064001780094051654816) (5691411108538396866567844140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (5691411108538396866567844140625 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (735038261858 : Int) * 5691411108538396866567844140625 ≤ (3804784618064001780094051654816 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5260835323950622202516903987966 rfl
  have hInt19 : (3804784618064001780094051654816 : Int) * 1099511627776 < ((735038261858 : Int)+1) * 5691411108538396866567844140625 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 430575784587774664050940152658 rfl
  have hBridge20 : (rdn (q11EdgeS000G032082E2LogArgument / pow2z q11EdgeS000G032082E2LogK)) = N3.frac (735038261858) 1099511627776 := root129_rdn_cert (735038261858 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS000G032082E2LogDown = N3.frac (367519130929) (549755813888) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (735038261858 : Int) * 549755813888 = (367519130929 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS000G032082E2LogArgument / pow2z q11EdgeS000G032082E2LogK)) = q11EdgeS000G032082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS000G032082E2LogUp_exact : rup (q11EdgeS000G032082E2LogArgument / pow2z q11EdgeS000G032082E2LogK) = q11EdgeS000G032082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS000G032082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS000G032082E2LogK]
  have hBridge16 : pow2z q11EdgeS000G032082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS000G032082E2LogArgument = N3.frac (951196154516000445023512913704) (5691411108538396866567844140625) := rfl
  have hInt18 : (5691411108538396866567844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5691411108538396866567844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (951196154516000445023512913704 : Int) * 4 * (5691411108538396866567844140625 : Int) = (3804784618064001780094051654816 : Int) * 5691411108538396866567844140625 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G032082E2LogArgument / pow2z q11EdgeS000G032082E2LogK) = N3.frac (3804784618064001780094051654816) (5691411108538396866567844140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (5691411108538396866567844140625 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((735038261859 : Int)-1) * 5691411108538396866567844140625 < (3804784618064001780094051654816 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5260835323950622202516903987965 rfl
  have hInt26 : (3804784618064001780094051654816 : Int) * 1099511627776 ≤ (735038261859 : Int) * 5691411108538396866567844140625 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 430575784587774664050940152659 rfl
  have hBridge27 : (rup (q11EdgeS000G032082E2LogArgument / pow2z q11EdgeS000G032082E2LogK)) = N3.frac (735038261859) 1099511627776 := root129_rup_cert (735038261859 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS000G032082E2LogUp = N3.frac (735038261859) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (735038261859 : Int) * 1099511627776 = (735038261859 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS000G032082E2LogArgument / pow2z q11EdgeS000G032082E2LogK)) = q11EdgeS000G032082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS000G032082E2LogY_exact : logCoordinate q11EdgeS000G032082E2LogDown = q11EdgeS000G032082E2LogY := by
  have hBridge1 : q11EdgeS000G032082E2LogDown = N3.frac (367519130929) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((367519130929 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-182236682959 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G032082E2LogDown - (1 : Rat)) = N3.frac (-182236682959) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((367519130929 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (917274944817 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G032082E2LogDown + (1 : Rat)) = N3.frac (917274944817) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (917274944817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (917274944817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-182236682959 : Int) * 549755813888 * (917274944817 : Int) = (-182236682959 : Int) * 549755813888 * (917274944817 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G032082E2LogDown - (1 : Rat)) / (q11EdgeS000G032082E2LogDown + (1 : Rat))) = N3.frac (-182236682959) (917274944817) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G032082E2LogDown = ((q11EdgeS000G032082E2LogDown - (1 : Rat)) / (q11EdgeS000G032082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G032082E2LogDown = N3.frac (-182236682959) (917274944817) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G032082E2LogY = N3.frac (-182236682959) (917274944817) := rfl
  have hInt23 : (917274944817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (917274944817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-182236682959 : Int) * 917274944817 = (-182236682959 : Int) * 917274944817 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G032082E2LogDown = q11EdgeS000G032082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G032082E2LogH0 : Rat := ((23505641133075155197796655778792050132986453402680705482433274516258037931822539974790979229708197325775971401924327574804 : Rat) / 23193057223616697516299058551269826904749505754969694021824563642258973222938652185776899183477173449132581933712049604695)
def q11EdgeS000G032082E2LogH1 : Rat := ((9412283827353346361460915724288463329238510019088546002535246337024635617661538484374458777594589 : Rat) / 27565059706716963974734115975213982115777869181517222401629352430461153064844330256774636967235255)
def q11EdgeS000G032082E2LogH2 : Rat := ((6742824002430997425149306784050989154932035864379829172455134904617268384 : Rat) / 32761205618945295086229507091965957365716483360190004334096767353530454295)
def q11EdgeS000G032082E2LogH3 : Rat := ((1147736714611895650464229107301959178074879769105 : Rat) / 7787369989590665438784904861215256460753425184331)
def q11EdgeS000G032082E2LogH4 : Rat := ((1061579827313602897306612 : Rat) / 9255326568279334346798379)
def q11EdgeS000G032082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G032082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G032082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G032082E2LogP1 : Rat := ((33210208615899080995681 : Rat) / 841393324389030395163489)
def q11EdgeS000G032082E2LogP2 : Rat := ((1102917956311537553082504194620424738340653761 : Rat) / 707942726326424130798627714655932405523038653121)
def q11EdgeS000G032082E2LogP3 : Rat := ((36628135415327230643591631451410306562240090815900789894200357406241 : Rat) / 595658283980823547022354674399381043013026970185272806074486679155099169)
def q11EdgeS000G032082E2LogP4 : Rat := ((1216428018354418658623049698365004215340390071308255060578213593913815952950324220883445121 : Rat) / 501182903758490254086074835912981493014143076027585861847806407826566419360806004668629763040641)
def q11EdgeS000G032082E2LogP5 : Rat := ((40397828255774959973836305600955350366071492211315876573078688528046089377787615156107311418357575827838201522401 : Rat) / 421691949520303591205437428204905943722718286453994436760446611677435876780702767014125439699584971802410580612946356449)
def q11EdgeS000G032082E2LogP6 : Rat := ((1341620304003548918875930837420164796306664407814099689711313853591544796012619596828899210329930041706288866642330033747143621105750081 : Rat) / 354808791274979429852625926333031927761139333279199285509584061318611150350183068021712998549893865907527086562097989869351113052995254224490561)
theorem q11EdgeS000G032082E2LogH6_exact : hsum (q11EdgeS000G032082E2LogY ^ 2) 6 0 = q11EdgeS000G032082E2LogH6 := by
  have hBridge1 : q11EdgeS000G032082E2LogY = N3.frac (-182236682959) (917274944817) := rfl
  have hInt2 : (917274944817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917274944817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841393324389030395163489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182236682959 : Int) * (-182236682959 : Int) * (841393324389030395163489 : Int) = (33210208615899080995681 : Int) * 917274944817 * 917274944817 := rfl
  have hBridge6 : (q11EdgeS000G032082E2LogY * q11EdgeS000G032082E2LogY) = N3.frac (33210208615899080995681) (841393324389030395163489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082E2LogY ^ 2) = (q11EdgeS000G032082E2LogY * q11EdgeS000G032082E2LogY) := pow_two q11EdgeS000G032082E2LogY
  have hBridge8 : (q11EdgeS000G032082E2LogY ^ 2) = N3.frac (33210208615899080995681) (841393324389030395163489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G032082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G032082E2LogH5_exact : hsum (q11EdgeS000G032082E2LogY ^ 2) 5 1 = q11EdgeS000G032082E2LogH5 := by
  have hBridge1 : q11EdgeS000G032082E2LogY = N3.frac (-182236682959) (917274944817) := rfl
  have hInt2 : (917274944817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917274944817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841393324389030395163489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182236682959 : Int) * (-182236682959 : Int) * (841393324389030395163489 : Int) = (33210208615899080995681 : Int) * 917274944817 * 917274944817 := rfl
  have hBridge6 : (q11EdgeS000G032082E2LogY * q11EdgeS000G032082E2LogY) = N3.frac (33210208615899080995681) (841393324389030395163489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082E2LogY ^ 2) = (q11EdgeS000G032082E2LogY * q11EdgeS000G032082E2LogY) := pow_two q11EdgeS000G032082E2LogY
  have hBridge8 : (q11EdgeS000G032082E2LogY ^ 2) = N3.frac (33210208615899080995681) (841393324389030395163489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (841393324389030395163489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33210208615899080995681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 841393324389030395163489 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G032082E2LogY ^ 2) * q11EdgeS000G032082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G032082E2LogY ^ 2) * q11EdgeS000G032082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G032082E2LogY ^ 2) * q11EdgeS000G032082E2LogH6)) = q11EdgeS000G032082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082E2LogY ^ 2) 5 0 q11EdgeS000G032082E2LogH6 q11EdgeS000G032082E2LogH5 q11EdgeS000G032082E2LogH6_exact hBridge32
theorem q11EdgeS000G032082E2LogH4_exact : hsum (q11EdgeS000G032082E2LogY ^ 2) 4 2 = q11EdgeS000G032082E2LogH4 := by
  have hBridge1 : q11EdgeS000G032082E2LogY = N3.frac (-182236682959) (917274944817) := rfl
  have hInt2 : (917274944817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917274944817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841393324389030395163489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182236682959 : Int) * (-182236682959 : Int) * (841393324389030395163489 : Int) = (33210208615899080995681 : Int) * 917274944817 * 917274944817 := rfl
  have hBridge6 : (q11EdgeS000G032082E2LogY * q11EdgeS000G032082E2LogY) = N3.frac (33210208615899080995681) (841393324389030395163489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082E2LogY ^ 2) = (q11EdgeS000G032082E2LogY * q11EdgeS000G032082E2LogY) := pow_two q11EdgeS000G032082E2LogY
  have hBridge8 : (q11EdgeS000G032082E2LogY ^ 2) = N3.frac (33210208615899080995681) (841393324389030395163489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082E2LogH4 = N3.frac (1061579827313602897306612) (9255326568279334346798379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (841393324389030395163489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9255326568279334346798379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33210208615899080995681 : Int) * (1 : Int) * (9255326568279334346798379 : Int) = (33210208615899080995681 : Int) * 841393324389030395163489 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G032082E2LogY ^ 2) * q11EdgeS000G032082E2LogH5) = N3.frac (33210208615899080995681) (9255326568279334346798379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9255326568279334346798379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9255326568279334346798379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9255326568279334346798379 + (33210208615899080995681 : Int) * 9) * (9255326568279334346798379 : Int) = (1061579827313602897306612 : Int) * 9 * 9255326568279334346798379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G032082E2LogY ^ 2) * q11EdgeS000G032082E2LogH5)) = N3.frac (1061579827313602897306612) (9255326568279334346798379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9255326568279334346798379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9255326568279334346798379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1061579827313602897306612 : Int) * 9255326568279334346798379 = (1061579827313602897306612 : Int) * 9255326568279334346798379 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G032082E2LogY ^ 2) * q11EdgeS000G032082E2LogH5)) = q11EdgeS000G032082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082E2LogY ^ 2) 4 1 q11EdgeS000G032082E2LogH5 q11EdgeS000G032082E2LogH4 q11EdgeS000G032082E2LogH5_exact hBridge32
theorem q11EdgeS000G032082E2LogH3_exact : hsum (q11EdgeS000G032082E2LogY ^ 2) 3 3 = q11EdgeS000G032082E2LogH3 := by
  have hBridge1 : q11EdgeS000G032082E2LogY = N3.frac (-182236682959) (917274944817) := rfl
  have hInt2 : (917274944817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917274944817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841393324389030395163489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182236682959 : Int) * (-182236682959 : Int) * (841393324389030395163489 : Int) = (33210208615899080995681 : Int) * 917274944817 * 917274944817 := rfl
  have hBridge6 : (q11EdgeS000G032082E2LogY * q11EdgeS000G032082E2LogY) = N3.frac (33210208615899080995681) (841393324389030395163489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082E2LogY ^ 2) = (q11EdgeS000G032082E2LogY * q11EdgeS000G032082E2LogY) := pow_two q11EdgeS000G032082E2LogY
  have hBridge8 : (q11EdgeS000G032082E2LogY ^ 2) = N3.frac (33210208615899080995681) (841393324389030395163489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082E2LogH3 = N3.frac (1147736714611895650464229107301959178074879769105) (7787369989590665438784904861215256460753425184331) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082E2LogH4 = N3.frac (1061579827313602897306612) (9255326568279334346798379) := rfl
  have hInt19 : (841393324389030395163489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9255326568279334346798379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7787369989590665438784904861215256460753425184331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33210208615899080995681 : Int) * (1061579827313602897306612 : Int) * (7787369989590665438784904861215256460753425184331 : Int) = (35255287527514873494956984271208255110104742772 : Int) * 841393324389030395163489 * 9255326568279334346798379 := rfl
  have hBridge23 : ((q11EdgeS000G032082E2LogY ^ 2) * q11EdgeS000G032082E2LogH4) = N3.frac (35255287527514873494956984271208255110104742772) (7787369989590665438784904861215256460753425184331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7787369989590665438784904861215256460753425184331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7787369989590665438784904861215256460753425184331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7787369989590665438784904861215256460753425184331 + (35255287527514873494956984271208255110104742772 : Int) * 7) * (7787369989590665438784904861215256460753425184331 : Int) = (1147736714611895650464229107301959178074879769105 : Int) * 7 * 7787369989590665438784904861215256460753425184331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G032082E2LogY ^ 2) * q11EdgeS000G032082E2LogH4)) = N3.frac (1147736714611895650464229107301959178074879769105) (7787369989590665438784904861215256460753425184331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7787369989590665438784904861215256460753425184331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7787369989590665438784904861215256460753425184331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1147736714611895650464229107301959178074879769105 : Int) * 7787369989590665438784904861215256460753425184331 = (1147736714611895650464229107301959178074879769105 : Int) * 7787369989590665438784904861215256460753425184331 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G032082E2LogY ^ 2) * q11EdgeS000G032082E2LogH4)) = q11EdgeS000G032082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082E2LogY ^ 2) 3 2 q11EdgeS000G032082E2LogH4 q11EdgeS000G032082E2LogH3 q11EdgeS000G032082E2LogH4_exact hBridge32
theorem q11EdgeS000G032082E2LogH2_exact : hsum (q11EdgeS000G032082E2LogY ^ 2) 2 4 = q11EdgeS000G032082E2LogH2 := by
  have hBridge1 : q11EdgeS000G032082E2LogY = N3.frac (-182236682959) (917274944817) := rfl
  have hInt2 : (917274944817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917274944817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841393324389030395163489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182236682959 : Int) * (-182236682959 : Int) * (841393324389030395163489 : Int) = (33210208615899080995681 : Int) * 917274944817 * 917274944817 := rfl
  have hBridge6 : (q11EdgeS000G032082E2LogY * q11EdgeS000G032082E2LogY) = N3.frac (33210208615899080995681) (841393324389030395163489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082E2LogY ^ 2) = (q11EdgeS000G032082E2LogY * q11EdgeS000G032082E2LogY) := pow_two q11EdgeS000G032082E2LogY
  have hBridge8 : (q11EdgeS000G032082E2LogY ^ 2) = N3.frac (33210208615899080995681) (841393324389030395163489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082E2LogH2 = N3.frac (6742824002430997425149306784050989154932035864379829172455134904617268384) (32761205618945295086229507091965957365716483360190004334096767353530454295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082E2LogH3 = N3.frac (1147736714611895650464229107301959178074879769105) (7787369989590665438784904861215256460753425184331) := rfl
  have hInt19 : (841393324389030395163489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7787369989590665438784904861215256460753425184331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6552241123789059017245901418393191473143296672038000866819353470706090859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33210208615899080995681 : Int) * (1147736714611895650464229107301959178074879769105 : Int) * (6552241123789059017245901418393191473143296672038000866819353470706090859 : Int) = (38116575728387681580681073131559536357747838468365661127156286782235505 : Int) * 841393324389030395163489 * 7787369989590665438784904861215256460753425184331 := rfl
  have hBridge23 : ((q11EdgeS000G032082E2LogY ^ 2) * q11EdgeS000G032082E2LogH3) = N3.frac (38116575728387681580681073131559536357747838468365661127156286782235505) (6552241123789059017245901418393191473143296672038000866819353470706090859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6552241123789059017245901418393191473143296672038000866819353470706090859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32761205618945295086229507091965957365716483360190004334096767353530454295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6552241123789059017245901418393191473143296672038000866819353470706090859 + (38116575728387681580681073131559536357747838468365661127156286782235505 : Int) * 5) * (32761205618945295086229507091965957365716483360190004334096767353530454295 : Int) = (6742824002430997425149306784050989154932035864379829172455134904617268384 : Int) * 5 * 6552241123789059017245901418393191473143296672038000866819353470706090859 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G032082E2LogY ^ 2) * q11EdgeS000G032082E2LogH3)) = N3.frac (6742824002430997425149306784050989154932035864379829172455134904617268384) (32761205618945295086229507091965957365716483360190004334096767353530454295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32761205618945295086229507091965957365716483360190004334096767353530454295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32761205618945295086229507091965957365716483360190004334096767353530454295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6742824002430997425149306784050989154932035864379829172455134904617268384 : Int) * 32761205618945295086229507091965957365716483360190004334096767353530454295 = (6742824002430997425149306784050989154932035864379829172455134904617268384 : Int) * 32761205618945295086229507091965957365716483360190004334096767353530454295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G032082E2LogY ^ 2) * q11EdgeS000G032082E2LogH3)) = q11EdgeS000G032082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082E2LogY ^ 2) 2 3 q11EdgeS000G032082E2LogH3 q11EdgeS000G032082E2LogH2 q11EdgeS000G032082E2LogH3_exact hBridge32
theorem q11EdgeS000G032082E2LogH1_exact : hsum (q11EdgeS000G032082E2LogY ^ 2) 1 5 = q11EdgeS000G032082E2LogH1 := by
  have hBridge1 : q11EdgeS000G032082E2LogY = N3.frac (-182236682959) (917274944817) := rfl
  have hInt2 : (917274944817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917274944817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841393324389030395163489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182236682959 : Int) * (-182236682959 : Int) * (841393324389030395163489 : Int) = (33210208615899080995681 : Int) * 917274944817 * 917274944817 := rfl
  have hBridge6 : (q11EdgeS000G032082E2LogY * q11EdgeS000G032082E2LogY) = N3.frac (33210208615899080995681) (841393324389030395163489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082E2LogY ^ 2) = (q11EdgeS000G032082E2LogY * q11EdgeS000G032082E2LogY) := pow_two q11EdgeS000G032082E2LogY
  have hBridge8 : (q11EdgeS000G032082E2LogY ^ 2) = N3.frac (33210208615899080995681) (841393324389030395163489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082E2LogH1 = N3.frac (9412283827353346361460915724288463329238510019088546002535246337024635617661538484374458777594589) (27565059706716963974734115975213982115777869181517222401629352430461153064844330256774636967235255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082E2LogH2 = N3.frac (6742824002430997425149306784050989154932035864379829172455134904617268384) (32761205618945295086229507091965957365716483360190004334096767353530454295) := rfl
  have hInt19 : (841393324389030395163489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32761205618945295086229507091965957365716483360190004334096767353530454295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27565059706716963974734115975213982115777869181517222401629352430461153064844330256774636967235255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33210208615899080995681 : Int) * (6742824002430997425149306784050989154932035864379829172455134904617268384 : Int) * (27565059706716963974734115975213982115777869181517222401629352430461153064844330256774636967235255 : Int) = (223930591781025036549543732550469290645886958582805201992128860204251262713428398782913121849504 : Int) * 841393324389030395163489 * 32761205618945295086229507091965957365716483360190004334096767353530454295 := rfl
  have hBridge23 : ((q11EdgeS000G032082E2LogY ^ 2) * q11EdgeS000G032082E2LogH2) = N3.frac (223930591781025036549543732550469290645886958582805201992128860204251262713428398782913121849504) (27565059706716963974734115975213982115777869181517222401629352430461153064844330256774636967235255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27565059706716963974734115975213982115777869181517222401629352430461153064844330256774636967235255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27565059706716963974734115975213982115777869181517222401629352430461153064844330256774636967235255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27565059706716963974734115975213982115777869181517222401629352430461153064844330256774636967235255 + (223930591781025036549543732550469290645886958582805201992128860204251262713428398782913121849504 : Int) * 3) * (27565059706716963974734115975213982115777869181517222401629352430461153064844330256774636967235255 : Int) = (9412283827353346361460915724288463329238510019088546002535246337024635617661538484374458777594589 : Int) * 3 * 27565059706716963974734115975213982115777869181517222401629352430461153064844330256774636967235255 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G032082E2LogY ^ 2) * q11EdgeS000G032082E2LogH2)) = N3.frac (9412283827353346361460915724288463329238510019088546002535246337024635617661538484374458777594589) (27565059706716963974734115975213982115777869181517222401629352430461153064844330256774636967235255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27565059706716963974734115975213982115777869181517222401629352430461153064844330256774636967235255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27565059706716963974734115975213982115777869181517222401629352430461153064844330256774636967235255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9412283827353346361460915724288463329238510019088546002535246337024635617661538484374458777594589 : Int) * 27565059706716963974734115975213982115777869181517222401629352430461153064844330256774636967235255 = (9412283827353346361460915724288463329238510019088546002535246337024635617661538484374458777594589 : Int) * 27565059706716963974734115975213982115777869181517222401629352430461153064844330256774636967235255 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G032082E2LogY ^ 2) * q11EdgeS000G032082E2LogH2)) = q11EdgeS000G032082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082E2LogY ^ 2) 1 4 q11EdgeS000G032082E2LogH2 q11EdgeS000G032082E2LogH1 q11EdgeS000G032082E2LogH2_exact hBridge32
theorem q11EdgeS000G032082E2LogH0_exact : hsum (q11EdgeS000G032082E2LogY ^ 2) 0 6 = q11EdgeS000G032082E2LogH0 := by
  have hBridge1 : q11EdgeS000G032082E2LogY = N3.frac (-182236682959) (917274944817) := rfl
  have hInt2 : (917274944817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917274944817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841393324389030395163489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182236682959 : Int) * (-182236682959 : Int) * (841393324389030395163489 : Int) = (33210208615899080995681 : Int) * 917274944817 * 917274944817 := rfl
  have hBridge6 : (q11EdgeS000G032082E2LogY * q11EdgeS000G032082E2LogY) = N3.frac (33210208615899080995681) (841393324389030395163489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082E2LogY ^ 2) = (q11EdgeS000G032082E2LogY * q11EdgeS000G032082E2LogY) := pow_two q11EdgeS000G032082E2LogY
  have hBridge8 : (q11EdgeS000G032082E2LogY ^ 2) = N3.frac (33210208615899080995681) (841393324389030395163489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082E2LogH0 = N3.frac (23505641133075155197796655778792050132986453402680705482433274516258037931822539974790979229708197325775971401924327574804) (23193057223616697516299058551269826904749505754969694021824563642258973222938652185776899183477173449132581933712049604695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082E2LogH1 = N3.frac (9412283827353346361460915724288463329238510019088546002535246337024635617661538484374458777594589) (27565059706716963974734115975213982115777869181517222401629352430461153064844330256774636967235255) := rfl
  have hInt19 : (841393324389030395163489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27565059706716963974734115975213982115777869181517222401629352430461153064844330256774636967235255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23193057223616697516299058551269826904749505754969694021824563642258973222938652185776899183477173449132581933712049604695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33210208615899080995681 : Int) * (9412283827353346361460915724288463329238510019088546002535246337024635617661538484374458777594589 : Int) * (23193057223616697516299058551269826904749505754969694021824563642258973222938652185776899183477173449132581933712049604695 : Int) = (312583909458457681497597227522223228236947647711011460608710873999064708883887789014080046231023876643389468212277970109 : Int) * 841393324389030395163489 * 27565059706716963974734115975213982115777869181517222401629352430461153064844330256774636967235255 := rfl
  have hBridge23 : ((q11EdgeS000G032082E2LogY ^ 2) * q11EdgeS000G032082E2LogH1) = N3.frac (312583909458457681497597227522223228236947647711011460608710873999064708883887789014080046231023876643389468212277970109) (23193057223616697516299058551269826904749505754969694021824563642258973222938652185776899183477173449132581933712049604695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23193057223616697516299058551269826904749505754969694021824563642258973222938652185776899183477173449132581933712049604695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23193057223616697516299058551269826904749505754969694021824563642258973222938652185776899183477173449132581933712049604695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23193057223616697516299058551269826904749505754969694021824563642258973222938652185776899183477173449132581933712049604695 + (312583909458457681497597227522223228236947647711011460608710873999064708883887789014080046231023876643389468212277970109 : Int) * 1) * (23193057223616697516299058551269826904749505754969694021824563642258973222938652185776899183477173449132581933712049604695 : Int) = (23505641133075155197796655778792050132986453402680705482433274516258037931822539974790979229708197325775971401924327574804 : Int) * 1 * 23193057223616697516299058551269826904749505754969694021824563642258973222938652185776899183477173449132581933712049604695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G032082E2LogY ^ 2) * q11EdgeS000G032082E2LogH1)) = N3.frac (23505641133075155197796655778792050132986453402680705482433274516258037931822539974790979229708197325775971401924327574804) (23193057223616697516299058551269826904749505754969694021824563642258973222938652185776899183477173449132581933712049604695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23193057223616697516299058551269826904749505754969694021824563642258973222938652185776899183477173449132581933712049604695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23193057223616697516299058551269826904749505754969694021824563642258973222938652185776899183477173449132581933712049604695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23505641133075155197796655778792050132986453402680705482433274516258037931822539974790979229708197325775971401924327574804 : Int) * 23193057223616697516299058551269826904749505754969694021824563642258973222938652185776899183477173449132581933712049604695 = (23505641133075155197796655778792050132986453402680705482433274516258037931822539974790979229708197325775971401924327574804 : Int) * 23193057223616697516299058551269826904749505754969694021824563642258973222938652185776899183477173449132581933712049604695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G032082E2LogY ^ 2) * q11EdgeS000G032082E2LogH1)) = q11EdgeS000G032082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082E2LogY ^ 2) 0 5 q11EdgeS000G032082E2LogH1 q11EdgeS000G032082E2LogH0 q11EdgeS000G032082E2LogH1_exact hBridge32
theorem q11EdgeS000G032082E2LogP0_exact : (q11EdgeS000G032082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G032082E2LogP0 := by
  have hBridge1 : q11EdgeS000G032082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G032082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G032082E2LogP1_exact : (q11EdgeS000G032082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G032082E2LogP1 := by
  have hBridge1 : q11EdgeS000G032082E2LogP1 = N3.frac (33210208615899080995681) (841393324389030395163489) := rfl
  have hBridge2 : q11EdgeS000G032082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G032082E2LogY = N3.frac (-182236682959) (917274944817) := rfl
  have hInt4 : (917274944817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917274944817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841393324389030395163489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182236682959 : Int) * (-182236682959 : Int) * (841393324389030395163489 : Int) = (33210208615899080995681 : Int) * 917274944817 * 917274944817 := rfl
  have hBridge8 : (q11EdgeS000G032082E2LogY * q11EdgeS000G032082E2LogY) = N3.frac (33210208615899080995681) (841393324389030395163489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082E2LogY ^ 2) = (q11EdgeS000G032082E2LogY * q11EdgeS000G032082E2LogY) := pow_two q11EdgeS000G032082E2LogY
  have hBridge10 : (q11EdgeS000G032082E2LogY ^ 2) = N3.frac (33210208615899080995681) (841393324389030395163489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841393324389030395163489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (841393324389030395163489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33210208615899080995681 : Int) * (841393324389030395163489 : Int) = (33210208615899080995681 : Int) * 1 * 841393324389030395163489 := rfl
  have hBridge15 : (q11EdgeS000G032082E2LogP0 * (q11EdgeS000G032082E2LogY ^ 2)) = N3.frac (33210208615899080995681) (841393324389030395163489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (841393324389030395163489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (841393324389030395163489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33210208615899080995681 : Int) * 841393324389030395163489 = (33210208615899080995681 : Int) * 841393324389030395163489 := rfl
  have hBridge19 : (q11EdgeS000G032082E2LogP0 * (q11EdgeS000G032082E2LogY ^ 2)) = q11EdgeS000G032082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082E2LogY ^ 2) 0 q11EdgeS000G032082E2LogP0 q11EdgeS000G032082E2LogP1 q11EdgeS000G032082E2LogP0_exact hBridge19
theorem q11EdgeS000G032082E2LogP2_exact : (q11EdgeS000G032082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G032082E2LogP2 := by
  have hBridge1 : q11EdgeS000G032082E2LogP2 = N3.frac (1102917956311537553082504194620424738340653761) (707942726326424130798627714655932405523038653121) := rfl
  have hBridge2 : q11EdgeS000G032082E2LogP1 = N3.frac (33210208615899080995681) (841393324389030395163489) := rfl
  have hBridge3 : q11EdgeS000G032082E2LogY = N3.frac (-182236682959) (917274944817) := rfl
  have hInt4 : (917274944817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917274944817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841393324389030395163489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182236682959 : Int) * (-182236682959 : Int) * (841393324389030395163489 : Int) = (33210208615899080995681 : Int) * 917274944817 * 917274944817 := rfl
  have hBridge8 : (q11EdgeS000G032082E2LogY * q11EdgeS000G032082E2LogY) = N3.frac (33210208615899080995681) (841393324389030395163489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082E2LogY ^ 2) = (q11EdgeS000G032082E2LogY * q11EdgeS000G032082E2LogY) := pow_two q11EdgeS000G032082E2LogY
  have hBridge10 : (q11EdgeS000G032082E2LogY ^ 2) = N3.frac (33210208615899080995681) (841393324389030395163489) := hBridge9.trans hBridge8
  have hInt11 : (841393324389030395163489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841393324389030395163489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (707942726326424130798627714655932405523038653121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33210208615899080995681 : Int) * (33210208615899080995681 : Int) * (707942726326424130798627714655932405523038653121 : Int) = (1102917956311537553082504194620424738340653761 : Int) * 841393324389030395163489 * 841393324389030395163489 := rfl
  have hBridge15 : (q11EdgeS000G032082E2LogP1 * (q11EdgeS000G032082E2LogY ^ 2)) = N3.frac (1102917956311537553082504194620424738340653761) (707942726326424130798627714655932405523038653121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (707942726326424130798627714655932405523038653121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (707942726326424130798627714655932405523038653121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1102917956311537553082504194620424738340653761 : Int) * 707942726326424130798627714655932405523038653121 = (1102917956311537553082504194620424738340653761 : Int) * 707942726326424130798627714655932405523038653121 := rfl
  have hBridge19 : (q11EdgeS000G032082E2LogP1 * (q11EdgeS000G032082E2LogY ^ 2)) = q11EdgeS000G032082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082E2LogY ^ 2) 1 q11EdgeS000G032082E2LogP1 q11EdgeS000G032082E2LogP2 q11EdgeS000G032082E2LogP1_exact hBridge19
theorem q11EdgeS000G032082E2LogP3_exact : (q11EdgeS000G032082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G032082E2LogP3 := by
  have hBridge1 : q11EdgeS000G032082E2LogP3 = N3.frac (36628135415327230643591631451410306562240090815900789894200357406241) (595658283980823547022354674399381043013026970185272806074486679155099169) := rfl
  have hBridge2 : q11EdgeS000G032082E2LogP2 = N3.frac (1102917956311537553082504194620424738340653761) (707942726326424130798627714655932405523038653121) := rfl
  have hBridge3 : q11EdgeS000G032082E2LogY = N3.frac (-182236682959) (917274944817) := rfl
  have hInt4 : (917274944817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917274944817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841393324389030395163489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182236682959 : Int) * (-182236682959 : Int) * (841393324389030395163489 : Int) = (33210208615899080995681 : Int) * 917274944817 * 917274944817 := rfl
  have hBridge8 : (q11EdgeS000G032082E2LogY * q11EdgeS000G032082E2LogY) = N3.frac (33210208615899080995681) (841393324389030395163489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082E2LogY ^ 2) = (q11EdgeS000G032082E2LogY * q11EdgeS000G032082E2LogY) := pow_two q11EdgeS000G032082E2LogY
  have hBridge10 : (q11EdgeS000G032082E2LogY ^ 2) = N3.frac (33210208615899080995681) (841393324389030395163489) := hBridge9.trans hBridge8
  have hInt11 : (707942726326424130798627714655932405523038653121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841393324389030395163489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (595658283980823547022354674399381043013026970185272806074486679155099169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1102917956311537553082504194620424738340653761 : Int) * (33210208615899080995681 : Int) * (595658283980823547022354674399381043013026970185272806074486679155099169 : Int) = (36628135415327230643591631451410306562240090815900789894200357406241 : Int) * 707942726326424130798627714655932405523038653121 * 841393324389030395163489 := rfl
  have hBridge15 : (q11EdgeS000G032082E2LogP2 * (q11EdgeS000G032082E2LogY ^ 2)) = N3.frac (36628135415327230643591631451410306562240090815900789894200357406241) (595658283980823547022354674399381043013026970185272806074486679155099169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (595658283980823547022354674399381043013026970185272806074486679155099169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (595658283980823547022354674399381043013026970185272806074486679155099169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36628135415327230643591631451410306562240090815900789894200357406241 : Int) * 595658283980823547022354674399381043013026970185272806074486679155099169 = (36628135415327230643591631451410306562240090815900789894200357406241 : Int) * 595658283980823547022354674399381043013026970185272806074486679155099169 := rfl
  have hBridge19 : (q11EdgeS000G032082E2LogP2 * (q11EdgeS000G032082E2LogY ^ 2)) = q11EdgeS000G032082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082E2LogY ^ 2) 2 q11EdgeS000G032082E2LogP2 q11EdgeS000G032082E2LogP3 q11EdgeS000G032082E2LogP2_exact hBridge19
theorem q11EdgeS000G032082E2LogP4_exact : (q11EdgeS000G032082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G032082E2LogP4 := by
  have hBridge1 : q11EdgeS000G032082E2LogP4 = N3.frac (1216428018354418658623049698365004215340390071308255060578213593913815952950324220883445121) (501182903758490254086074835912981493014143076027585861847806407826566419360806004668629763040641) := rfl
  have hBridge2 : q11EdgeS000G032082E2LogP3 = N3.frac (36628135415327230643591631451410306562240090815900789894200357406241) (595658283980823547022354674399381043013026970185272806074486679155099169) := rfl
  have hBridge3 : q11EdgeS000G032082E2LogY = N3.frac (-182236682959) (917274944817) := rfl
  have hInt4 : (917274944817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917274944817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841393324389030395163489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182236682959 : Int) * (-182236682959 : Int) * (841393324389030395163489 : Int) = (33210208615899080995681 : Int) * 917274944817 * 917274944817 := rfl
  have hBridge8 : (q11EdgeS000G032082E2LogY * q11EdgeS000G032082E2LogY) = N3.frac (33210208615899080995681) (841393324389030395163489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082E2LogY ^ 2) = (q11EdgeS000G032082E2LogY * q11EdgeS000G032082E2LogY) := pow_two q11EdgeS000G032082E2LogY
  have hBridge10 : (q11EdgeS000G032082E2LogY ^ 2) = N3.frac (33210208615899080995681) (841393324389030395163489) := hBridge9.trans hBridge8
  have hInt11 : (595658283980823547022354674399381043013026970185272806074486679155099169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841393324389030395163489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (501182903758490254086074835912981493014143076027585861847806407826566419360806004668629763040641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36628135415327230643591631451410306562240090815900789894200357406241 : Int) * (33210208615899080995681 : Int) * (501182903758490254086074835912981493014143076027585861847806407826566419360806004668629763040641 : Int) = (1216428018354418658623049698365004215340390071308255060578213593913815952950324220883445121 : Int) * 595658283980823547022354674399381043013026970185272806074486679155099169 * 841393324389030395163489 := rfl
  have hBridge15 : (q11EdgeS000G032082E2LogP3 * (q11EdgeS000G032082E2LogY ^ 2)) = N3.frac (1216428018354418658623049698365004215340390071308255060578213593913815952950324220883445121) (501182903758490254086074835912981493014143076027585861847806407826566419360806004668629763040641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (501182903758490254086074835912981493014143076027585861847806407826566419360806004668629763040641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (501182903758490254086074835912981493014143076027585861847806407826566419360806004668629763040641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1216428018354418658623049698365004215340390071308255060578213593913815952950324220883445121 : Int) * 501182903758490254086074835912981493014143076027585861847806407826566419360806004668629763040641 = (1216428018354418658623049698365004215340390071308255060578213593913815952950324220883445121 : Int) * 501182903758490254086074835912981493014143076027585861847806407826566419360806004668629763040641 := rfl
  have hBridge19 : (q11EdgeS000G032082E2LogP3 * (q11EdgeS000G032082E2LogY ^ 2)) = q11EdgeS000G032082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082E2LogY ^ 2) 3 q11EdgeS000G032082E2LogP3 q11EdgeS000G032082E2LogP4 q11EdgeS000G032082E2LogP3_exact hBridge19
theorem q11EdgeS000G032082E2LogP5_exact : (q11EdgeS000G032082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G032082E2LogP5 := by
  have hBridge1 : q11EdgeS000G032082E2LogP5 = N3.frac (40397828255774959973836305600955350366071492211315876573078688528046089377787615156107311418357575827838201522401) (421691949520303591205437428204905943722718286453994436760446611677435876780702767014125439699584971802410580612946356449) := rfl
  have hBridge2 : q11EdgeS000G032082E2LogP4 = N3.frac (1216428018354418658623049698365004215340390071308255060578213593913815952950324220883445121) (501182903758490254086074835912981493014143076027585861847806407826566419360806004668629763040641) := rfl
  have hBridge3 : q11EdgeS000G032082E2LogY = N3.frac (-182236682959) (917274944817) := rfl
  have hInt4 : (917274944817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917274944817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841393324389030395163489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182236682959 : Int) * (-182236682959 : Int) * (841393324389030395163489 : Int) = (33210208615899080995681 : Int) * 917274944817 * 917274944817 := rfl
  have hBridge8 : (q11EdgeS000G032082E2LogY * q11EdgeS000G032082E2LogY) = N3.frac (33210208615899080995681) (841393324389030395163489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082E2LogY ^ 2) = (q11EdgeS000G032082E2LogY * q11EdgeS000G032082E2LogY) := pow_two q11EdgeS000G032082E2LogY
  have hBridge10 : (q11EdgeS000G032082E2LogY ^ 2) = N3.frac (33210208615899080995681) (841393324389030395163489) := hBridge9.trans hBridge8
  have hInt11 : (501182903758490254086074835912981493014143076027585861847806407826566419360806004668629763040641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841393324389030395163489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (421691949520303591205437428204905943722718286453994436760446611677435876780702767014125439699584971802410580612946356449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1216428018354418658623049698365004215340390071308255060578213593913815952950324220883445121 : Int) * (33210208615899080995681 : Int) * (421691949520303591205437428204905943722718286453994436760446611677435876780702767014125439699584971802410580612946356449 : Int) = (40397828255774959973836305600955350366071492211315876573078688528046089377787615156107311418357575827838201522401 : Int) * 501182903758490254086074835912981493014143076027585861847806407826566419360806004668629763040641 * 841393324389030395163489 := rfl
  have hBridge15 : (q11EdgeS000G032082E2LogP4 * (q11EdgeS000G032082E2LogY ^ 2)) = N3.frac (40397828255774959973836305600955350366071492211315876573078688528046089377787615156107311418357575827838201522401) (421691949520303591205437428204905943722718286453994436760446611677435876780702767014125439699584971802410580612946356449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (421691949520303591205437428204905943722718286453994436760446611677435876780702767014125439699584971802410580612946356449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (421691949520303591205437428204905943722718286453994436760446611677435876780702767014125439699584971802410580612946356449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40397828255774959973836305600955350366071492211315876573078688528046089377787615156107311418357575827838201522401 : Int) * 421691949520303591205437428204905943722718286453994436760446611677435876780702767014125439699584971802410580612946356449 = (40397828255774959973836305600955350366071492211315876573078688528046089377787615156107311418357575827838201522401 : Int) * 421691949520303591205437428204905943722718286453994436760446611677435876780702767014125439699584971802410580612946356449 := rfl
  have hBridge19 : (q11EdgeS000G032082E2LogP4 * (q11EdgeS000G032082E2LogY ^ 2)) = q11EdgeS000G032082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082E2LogY ^ 2) 4 q11EdgeS000G032082E2LogP4 q11EdgeS000G032082E2LogP5 q11EdgeS000G032082E2LogP4_exact hBridge19
theorem q11EdgeS000G032082E2LogP6_exact : (q11EdgeS000G032082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G032082E2LogP6 := by
  have hBridge1 : q11EdgeS000G032082E2LogP6 = N3.frac (1341620304003548918875930837420164796306664407814099689711313853591544796012619596828899210329930041706288866642330033747143621105750081) (354808791274979429852625926333031927761139333279199285509584061318611150350183068021712998549893865907527086562097989869351113052995254224490561) := rfl
  have hBridge2 : q11EdgeS000G032082E2LogP5 = N3.frac (40397828255774959973836305600955350366071492211315876573078688528046089377787615156107311418357575827838201522401) (421691949520303591205437428204905943722718286453994436760446611677435876780702767014125439699584971802410580612946356449) := rfl
  have hBridge3 : q11EdgeS000G032082E2LogY = N3.frac (-182236682959) (917274944817) := rfl
  have hInt4 : (917274944817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917274944817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841393324389030395163489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182236682959 : Int) * (-182236682959 : Int) * (841393324389030395163489 : Int) = (33210208615899080995681 : Int) * 917274944817 * 917274944817 := rfl
  have hBridge8 : (q11EdgeS000G032082E2LogY * q11EdgeS000G032082E2LogY) = N3.frac (33210208615899080995681) (841393324389030395163489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082E2LogY ^ 2) = (q11EdgeS000G032082E2LogY * q11EdgeS000G032082E2LogY) := pow_two q11EdgeS000G032082E2LogY
  have hBridge10 : (q11EdgeS000G032082E2LogY ^ 2) = N3.frac (33210208615899080995681) (841393324389030395163489) := hBridge9.trans hBridge8
  have hInt11 : (421691949520303591205437428204905943722718286453994436760446611677435876780702767014125439699584971802410580612946356449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841393324389030395163489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (354808791274979429852625926333031927761139333279199285509584061318611150350183068021712998549893865907527086562097989869351113052995254224490561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40397828255774959973836305600955350366071492211315876573078688528046089377787615156107311418357575827838201522401 : Int) * (33210208615899080995681 : Int) * (354808791274979429852625926333031927761139333279199285509584061318611150350183068021712998549893865907527086562097989869351113052995254224490561 : Int) = (1341620304003548918875930837420164796306664407814099689711313853591544796012619596828899210329930041706288866642330033747143621105750081 : Int) * 421691949520303591205437428204905943722718286453994436760446611677435876780702767014125439699584971802410580612946356449 * 841393324389030395163489 := rfl
  have hBridge15 : (q11EdgeS000G032082E2LogP5 * (q11EdgeS000G032082E2LogY ^ 2)) = N3.frac (1341620304003548918875930837420164796306664407814099689711313853591544796012619596828899210329930041706288866642330033747143621105750081) (354808791274979429852625926333031927761139333279199285509584061318611150350183068021712998549893865907527086562097989869351113052995254224490561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (354808791274979429852625926333031927761139333279199285509584061318611150350183068021712998549893865907527086562097989869351113052995254224490561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (354808791274979429852625926333031927761139333279199285509584061318611150350183068021712998549893865907527086562097989869351113052995254224490561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1341620304003548918875930837420164796306664407814099689711313853591544796012619596828899210329930041706288866642330033747143621105750081 : Int) * 354808791274979429852625926333031927761139333279199285509584061318611150350183068021712998549893865907527086562097989869351113052995254224490561 = (1341620304003548918875930837420164796306664407814099689711313853591544796012619596828899210329930041706288866642330033747143621105750081 : Int) * 354808791274979429852625926333031927761139333279199285509584061318611150350183068021712998549893865907527086562097989869351113052995254224490561 := rfl
  have hBridge19 : (q11EdgeS000G032082E2LogP5 * (q11EdgeS000G032082E2LogY ^ 2)) = q11EdgeS000G032082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082E2LogY ^ 2) 5 q11EdgeS000G032082E2LogP5 q11EdgeS000G032082E2LogP6 q11EdgeS000G032082E2LogP5_exact hBridge19
def q11EdgeS000G032082E2LogPositive : QI := ⟨((-1967018817945 : Rat) / 1099511627776), ((-1967018814503 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G032082E2LogPositive_exact : logPos q11EdgeS000G032082E2LogArgument q11EdgeS000G032082E2LogK = q11EdgeS000G032082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G032082E2LogArgument q11EdgeS000G032082E2LogK q11EdgeS000G032082E2LogDown q11EdgeS000G032082E2LogUp q11EdgeS000G032082E2LogY q11EdgeS000G032082E2LogH0 q11EdgeS000G032082E2LogP6 q11EdgeS000G032082E2LogPositive
    q11EdgeS000G032082E2LogDown_exact q11EdgeS000G032082E2LogUp_exact q11EdgeS000G032082E2LogY_exact q11EdgeS000G032082E2LogH0_exact q11EdgeS000G032082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082E2LogDown = N3.frac (367519130929) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G032082E2LogUp = N3.frac (735038261859) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G032082E2LogY = N3.frac (-182236682959) (917274944817) := rfl
  have hBridge7 : q11EdgeS000G032082E2LogH0 = N3.frac (23505641133075155197796655778792050132986453402680705482433274516258037931822539974790979229708197325775971401924327574804) (23193057223616697516299058551269826904749505754969694021824563642258973222938652185776899183477173449132581933712049604695) := rfl
  have hBridge8 : q11EdgeS000G032082E2LogP6 = N3.frac (1341620304003548918875930837420164796306664407814099689711313853591544796012619596828899210329930041706288866642330033747143621105750081) (354808791274979429852625926333031927761139333279199285509584061318611150350183068021712998549893865907527086562097989869351113052995254224490561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (367519130929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 367519130928 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G032082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (917274944817 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 917274944816 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-182236682959 : Int) * 1 < (0 : Int) * 917274944817 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182236682958 rfl
  have hBridge16 : q11EdgeS000G032082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G032082E2LogY) = N3.frac (182236682959) (917274944817) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-182236682959) (917274944817))
  have hInt18 : (917274944817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (23193057223616697516299058551269826904749505754969694021824563642258973222938652185776899183477173449132581933712049604695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21274410284930529443422999890685082439331244806597850007376501408608204192294132822284861630797396633732226649762451453114572789115815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-182236682959 : Int) * (23505641133075155197796655778792050132986453402680705482433274516258037931822539974790979229708197325775971401924327574804 : Int) * (21274410284930529443422999890685082439331244806597850007376501408608204192294132822284861630797396633732226649762451453114572789115815 : Int) = (-4283590070916246586500590094510182076074686096586150485708645791891530149616940274436087534177486790140847339032734446758817904565036 : Int) * 917274944817 * 23193057223616697516299058551269826904749505754969694021824563642258973222938652185776899183477173449132581933712049604695 := rfl
  have hBridge22 : (q11EdgeS000G032082E2LogY * q11EdgeS000G032082E2LogH0) = N3.frac (-4283590070916246586500590094510182076074686096586150485708645791891530149616940274436087534177486790140847339032734446758817904565036) (21274410284930529443422999890685082439331244806597850007376501408608204192294132822284861630797396633732226649762451453114572789115815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (21274410284930529443422999890685082439331244806597850007376501408608204192294132822284861630797396633732226649762451453114572789115815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21274410284930529443422999890685082439331244806597850007376501408608204192294132822284861630797396633732226649762451453114572789115815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4283590070916246586500590094510182076074686096586150485708645791891530149616940274436087534177486790140847339032734446758817904565036 : Int) * (21274410284930529443422999890685082439331244806597850007376501408608204192294132822284861630797396633732226649762451453114572789115815 : Int) = (-8567180141832493173001180189020364152149372193172300971417291583783060299233880548872175068354973580281694678065468893517635809130072 : Int) * 1 * 21274410284930529443422999890685082439331244806597850007376501408608204192294132822284861630797396633732226649762451453114572789115815 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G032082E2LogY * q11EdgeS000G032082E2LogH0)) = N3.frac (-8567180141832493173001180189020364152149372193172300971417291583783060299233880548872175068354973580281694678065468893517635809130072) (21274410284930529443422999890685082439331244806597850007376501408608204192294132822284861630797396633732226649762451453114572789115815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (917274944817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (354808791274979429852625926333031927761139333279199285509584061318611150350183068021712998549893865907527086562097989869351113052995254224490561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (325457214437343227590877569019675368701398212290725696269749547570651787192545063945464548102665496871533705951181215901155667265283750215332465471212372337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (182236682959 : Int) * (1341620304003548918875930837420164796306664407814099689711313853591544796012619596828899210329930041706288866642330033747143621105750081 : Int) * (325457214437343227590877569019675368701398212290725696269749547570651787192545063945464548102665496871533705951181215901155667265283750215332465471212372337 : Int) = (244492433992051942740040218674949945458070415825627567363940976972306892473998084830378507161860918799078611586769729209021982851287798523085569679 : Int) * 917274944817 * 354808791274979429852625926333031927761139333279199285509584061318611150350183068021712998549893865907527086562097989869351113052995254224490561 := rfl
  have hBridge32 : ((-q11EdgeS000G032082E2LogY) * q11EdgeS000G032082E2LogP6) = N3.frac (244492433992051942740040218674949945458070415825627567363940976972306892473998084830378507161860918799078611586769729209021982851287798523085569679) (325457214437343227590877569019675368701398212290725696269749547570651787192545063945464548102665496871533705951181215901155667265283750215332465471212372337) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (917274944817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (917274944817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (841393324389030395163489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-182236682959 : Int) * (-182236682959 : Int) * (841393324389030395163489 : Int) = (33210208615899080995681 : Int) * 917274944817 * 917274944817 := rfl
  have hBridge37 : (q11EdgeS000G032082E2LogY * q11EdgeS000G032082E2LogY) = N3.frac (33210208615899080995681) (841393324389030395163489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G032082E2LogY ^ 2) = (q11EdgeS000G032082E2LogY * q11EdgeS000G032082E2LogY) := pow_two q11EdgeS000G032082E2LogY
  have hBridge39 : (q11EdgeS000G032082E2LogY ^ 2) = N3.frac (33210208615899080995681) (841393324389030395163489) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (841393324389030395163489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (841393324389030395163489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 841393324389030395163489 - (33210208615899080995681 : Int) * 1) * (841393324389030395163489 : Int) = (808183115773131314167808 : Int) * 1 * 841393324389030395163489 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G032082E2LogY ^ 2)) = N3.frac (808183115773131314167808) (841393324389030395163489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (325457214437343227590877569019675368701398212290725696269749547570651787192545063945464548102665496871533705951181215901155667265283750215332465471212372337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (841393324389030395163489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (312611258005656465925787039685481168327266633759970833887714237463533500354223255041496690956471588016523221771790084974625659237324981252831457813215576064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (808183115773131314167808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (244492433992051942740040218674949945458070415825627567363940976972306892473998084830378507161860918799078611586769729209021982851287798523085569679 : Int) * 841393324389030395163489 * (312611258005656465925787039685481168327266633759970833887714237463533500354223255041496690956471588016523221771790084974625659237324981252831457813215576064 : Int) = (244492433992051942740040218674949945458070415825627567363940976972306892473998084830378507161860918799078611586769729209021982851287798523085569679 : Int) * 325457214437343227590877569019675368701398212290725696269749547570651787192545063945464548102665496871533705951181215901155667265283750215332465471212372337 * (808183115773131314167808 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G032082E2LogY) * q11EdgeS000G032082E2LogP6) / ((1 : Rat) - (q11EdgeS000G032082E2LogY ^ 2))) = N3.frac (244492433992051942740040218674949945458070415825627567363940976972306892473998084830378507161860918799078611586769729209021982851287798523085569679) (312611258005656465925787039685481168327266633759970833887714237463533500354223255041496690956471588016523221771790084974625659237324981252831457813215576064) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (312611258005656465925787039685481168327266633759970833887714237463533500354223255041496690956471588016523221771790084974625659237324981252831457813215576064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (156305629002828232962893519842740584163633316879985416943857118731766750177111627520748345478235794008261610885895042487312829618662490626415728906607788032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (244492433992051942740040218674949945458070415825627567363940976972306892473998084830378507161860918799078611586769729209021982851287798523085569679 : Int) * (156305629002828232962893519842740584163633316879985416943857118731766750177111627520748345478235794008261610885895042487312829618662490626415728906607788032 : Int) = (244492433992051942740040218674949945458070415825627567363940976972306892473998084830378507161860918799078611586769729209021982851287798523085569679 : Int) * 1 * 312611258005656465925787039685481168327266633759970833887714237463533500354223255041496690956471588016523221771790084974625659237324981252831457813215576064 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G032082E2LogY) * q11EdgeS000G032082E2LogP6) / ((1 : Rat) - (q11EdgeS000G032082E2LogY ^ 2)))) = N3.frac (244492433992051942740040218674949945458070415825627567363940976972306892473998084830378507161860918799078611586769729209021982851287798523085569679) (156305629002828232962893519842740584163633316879985416943857118731766750177111627520748345478235794008261610885895042487312829618662490626415728906607788032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS000G032082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS000G032082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS000G032082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS000G032082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((735038261859 : Int) * 549755813888 - (367519130929 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G032082E2LogUp - q11EdgeS000G032082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (735038261858 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (367519130929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (735038261858 : Int) = (1 : Int) * 1099511627776 * (367519130929 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G032082E2LogUp - q11EdgeS000G032082E2LogDown) / q11EdgeS000G032082E2LogDown) = N3.frac (1) (735038261858) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (21274410284930529443422999890685082439331244806597850007376501408608204192294132822284861630797396633732226649762451453114572789115815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (156305629002828232962893519842740584163633316879985416943857118731766750177111627520748345478235794008261610885895042487312829618662490626415728906607788032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (8596809595155552812959143591350732128999832428399197931912141530247171259741139513641159001302968670454388598724227336802205629026436984452865089863428341760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-8567180141832493173001180189020364152149372193172300971417291583783060299233880548872175068354973580281694678065468893517635809130072 : Int) * 156305629002828232962893519842740584163633316879985416943857118731766750177111627520748345478235794008261610885895042487312829618662490626415728906607788032 - (244492433992051942740040218674949945458070415825627567363940976972306892473998084830378507161860918799078611586769729209021982851287798523085569679 : Int) * 21274410284930529443422999890685082439331244806597850007376501408608204192294132822284861630797396633732226649762451453114572789115815) * (8596809595155552812959143591350732128999832428399197931912141530247171259741139513641159001302968670454388598724227336802205629026436984452865089863428341760 : Int) = (-3461925183655024560832672292611124765312986059814493493621414907252884594862179616922302279836260608719963073362751301001414996429465601072765514836259893433 : Int) * 21274410284930529443422999890685082439331244806597850007376501408608204192294132822284861630797396633732226649762451453114572789115815 * 156305629002828232962893519842740584163633316879985416943857118731766750177111627520748345478235794008261610885895042487312829618662490626415728906607788032 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G032082E2LogY * q11EdgeS000G032082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G032082E2LogY) * q11EdgeS000G032082E2LogP6) / ((1 : Rat) - (q11EdgeS000G032082E2LogY ^ 2))))) = N3.frac (-3461925183655024560832672292611124765312986059814493493621414907252884594862179616922302279836260608719963073362751301001414996429465601072765514836259893433) (8596809595155552812959143591350732128999832428399197931912141530247171259741139513641159001302968670454388598724227336802205629026436984452865089863428341760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G032082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (8596809595155552812959143591350732128999832428399197931912141530247171259741139513641159001302968670454388598724227336802205629026436984452865089863428341760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (819855651393466264053263053069184506320937388267440598670210030579297185873140288700214290743157259984434947845862134628506243612903307385717877374976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3461925183655024560832672292611124765312986059814493493621414907252884594862179616922302279836260608719963073362751301001414996429465601072765514836259893433 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 8596809595155552812959143591350732128999832428399197931912141530247171259741139513641159001302968670454388598724227336802205629026436984452865089863428341760) * (819855651393466264053263053069184506320937388267440598670210030579297185873140288700214290743157259984434947845862134628506243612903307385717877374976000000000000000000000 : Int) = (-1466716179756215778890045416938522851421222791415853074563518443963188847473710729481331109076042971175864595384744286585372059614795469544917987201490456603948210714163561 : Int) * 8596809595155552812959143591350732128999832428399197931912141530247171259741139513641159001302968670454388598724227336802205629026436984452865089863428341760 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G032082E2LogY * q11EdgeS000G032082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G032082E2LogY) * q11EdgeS000G032082E2LogP6) / ((1 : Rat) - (q11EdgeS000G032082E2LogY ^ 2))))) + ((q11EdgeS000G032082E2LogK : Rat) * L2.hi)) = N3.frac (-1466716179756215778890045416938522851421222791415853074563518443963188847473710729481331109076042971175864595384744286585372059614795469544917987201490456603948210714163561) (819855651393466264053263053069184506320937388267440598670210030579297185873140288700214290743157259984434947845862134628506243612903307385717877374976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (21274410284930529443422999890685082439331244806597850007376501408608204192294132822284861630797396633732226649762451453114572789115815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (156305629002828232962893519842740584163633316879985416943857118731766750177111627520748345478235794008261610885895042487312829618662490626415728906607788032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2865603198385184270986381197116910709666610809466399310637380510082390419913713171213719667100989556818129532908075778934068543008812328150955029954476113920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-8567180141832493173001180189020364152149372193172300971417291583783060299233880548872175068354973580281694678065468893517635809130072 : Int) * 156305629002828232962893519842740584163633316879985416943857118731766750177111627520748345478235794008261610885895042487312829618662490626415728906607788032 + (244492433992051942740040218674949945458070415825627567363940976972306892473998084830378507161860918799078611586769729209021982851287798523085569679 : Int) * 21274410284930529443422999890685082439331244806597850007376501408608204192294132822284861630797396633732226649762451453114572789115815) * (2865603198385184270986381197116910709666610809466399310637380510082390419913713171213719667100989556818129532908075778934068543008812328150955029954476113920 : Int) = (-1153975052253618940568986197068900237022830686475582584267460832406459042636140481594170982831541606971754001821368008818914927812349162477035892432282409581 : Int) * 21274410284930529443422999890685082439331244806597850007376501408608204192294132822284861630797396633732226649762451453114572789115815 * 156305629002828232962893519842740584163633316879985416943857118731766750177111627520748345478235794008261610885895042487312829618662490626415728906607788032 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G032082E2LogY * q11EdgeS000G032082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082E2LogY) * q11EdgeS000G032082E2LogP6) / ((1 : Rat) - (q11EdgeS000G032082E2LogY ^ 2))))) = N3.frac (-1153975052253618940568986197068900237022830686475582584267460832406459042636140481594170982831541606971754001821368008818914927812349162477035892432282409581) (2865603198385184270986381197116910709666610809466399310637380510082390419913713171213719667100989556818129532908075778934068543008812328150955029954476113920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2865603198385184270986381197116910709666610809466399310637380510082390419913713171213719667100989556818129532908075778934068543008812328150955029954476113920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (735038261858 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2865603198385184270986381197116910709666610809466399310637380510082390419913713171213719667100989556818129532908075778934068543008812328150955029954476113920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1153975052253618940568986197068900237022830686475582584267460832406459042636140481594170982831541606971754001821368008818914927812349162477035892432282409581 : Int) * 735038261858 + (1 : Int) * 2865603198385184270986381197116910709666610809466399310637380510082390419913713171213719667100989556818129532908075778934068543008812328150955029954476113920) * (2865603198385184270986381197116910709666610809466399310637380510082390419913713171213719667100989556818129532908075778934068543008812328150955029954476113920 : Int) = (-1153975052249720363655259790003664317371643315633470942643767707678753637524295354345821397949007477448547173237098338253283381138859465731637964744543263341 : Int) * 2865603198385184270986381197116910709666610809466399310637380510082390419913713171213719667100989556818129532908075778934068543008812328150955029954476113920 * 735038261858 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G032082E2LogY * q11EdgeS000G032082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082E2LogY) * q11EdgeS000G032082E2LogP6) / ((1 : Rat) - (q11EdgeS000G032082E2LogY ^ 2))))) + ((q11EdgeS000G032082E2LogUp - q11EdgeS000G032082E2LogDown) / q11EdgeS000G032082E2LogDown)) = N3.frac (-1153975052249720363655259790003664317371643315633470942643767707678753637524295354345821397949007477448547173237098338253283381138859465731637964744543263341) (2865603198385184270986381197116910709666610809466399310637380510082390419913713171213719667100989556818129532908075778934068543008812328150955029954476113920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G032082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2865603198385184270986381197116910709666610809466399310637380510082390419913713171213719667100989556818129532908075778934068543008812328150955029954476113920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (273285217131155421351087684356394835440312462755813532890070010193099061957713429566738096914385753328144982615287378209502081204301102461905959124992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1153975052249720363655259790003664317371643315633470942643767707678753637524295354345821397949007477448547173237098338253283381138859465731637964744543263341 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 2865603198385184270986381197116910709666610809466399310637380510082390419913713171213719667100989556818129532908075778934068543008812328150955029954476113920) * (273285217131155421351087684356394835440312462755813532890070010193099061957713429566738096914385753328144982615287378209502081204301102461905959124992000000000000000000000 : Int) = (-488905392396757561231295143423933743022112105599082737133885946588453452146301879304912251211690517744554839707930057109926773631289866262558720957985483578380275084127453 : Int) * 2865603198385184270986381197116910709666610809466399310637380510082390419913713171213719667100989556818129532908075778934068543008812328150955029954476113920 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G032082E2LogY * q11EdgeS000G032082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082E2LogY) * q11EdgeS000G032082E2LogP6) / ((1 : Rat) - (q11EdgeS000G032082E2LogY ^ 2))))) + ((q11EdgeS000G032082E2LogUp - q11EdgeS000G032082E2LogDown) / q11EdgeS000G032082E2LogDown)) + ((q11EdgeS000G032082E2LogK : Rat) * L2.lo)) = N3.frac (-488905392396757561231295143423933743022112105599082737133885946588453452146301879304912251211690517744554839707930057109926773631289866262558720957985483578380275084127453) (273285217131155421351087684356394835440312462755813532890070010193099061957713429566738096914385753328144982615287378209502081204301102461905959124992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (819855651393466264053263053069184506320937388267440598670210030579297185873140288700214290743157259984434947845862134628506243612903307385717877374976000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1967018817945 : Int) * 819855651393466264053263053069184506320937388267440598670210030579297185873140288700214290743157259984434947845862134628506243612903307385717877374976000000000000000000000 ≤ (-1466716179756215778890045416938522851421222791415853074563518443963188847473710729481331109076042971175864595384744286585372059614795469544917987201490456603948210714163561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 350972912995200267645249041396975852181384181791208207207043835540293865276794702374334529329950174867652575400528954851791590792757273047444208807733889267379586585329664 rfl
  have hInt115 : (-1466716179756215778890045416938522851421222791415853074563518443963188847473710729481331109076042971175864595384744286585372059614795469544917987201490456603948210714163561 : Int) * 1099511627776 < ((-1967018817945 : Int)+1) * 819855651393466264053263053069184506320937388267440598670210030579297185873140288700214290743157259984434947845862134628506243612903307385717877374976000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 468882738398265996408014011672208654139553206476232391463166195039003320596345586325879761413207085116782372445333179776714652820146034338273668567242110732620413414670335 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G032082E2LogY * q11EdgeS000G032082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G032082E2LogY) * q11EdgeS000G032082E2LogP6) / ((1 : Rat) - (q11EdgeS000G032082E2LogY ^ 2))))) + ((q11EdgeS000G032082E2LogK : Rat) * L2.hi))) = N3.frac (-1967018817945) 1099511627776 := root129_rdn_cert (-1967018817945 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (273285217131155421351087684356394835440312462755813532890070010193099061957713429566738096914385753328144982615287378209502081204301102461905959124992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1967018814503 : Int)-1) * 273285217131155421351087684356394835440312462755813532890070010193099061957713429566738096914385753328144982615287378209502081204301102461905959124992000000000000000000000 < (-488905392396757561231295143423933743022112105599082737133885946588453452146301879304912251211690517744554839707930057109926773631289866262558720957985483578380275084127453 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 170648615931792874937543611736622552474724340925066421791863838109015391693316980177655368815012233593330684436836875101699889639210855075659843440554460720368811321065471 rfl
  have hInt119 : (-488905392396757561231295143423933743022112105599082737133885946588453452146301879304912251211690517744554839707930057109926773631289866262558720957985483578380275084127453 : Int) * 1099511627776 ≤ (-1967018814503 : Int) * 273285217131155421351087684356394835440312462755813532890070010193099061957713429566738096914385753328144982615287378209502081204301102461905959124992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102636601199362546413544072619772282965588121830747111098206172084083670264396449389082728099373519734814298178450503107802191565090247386246115684437539279631188678934528 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G032082E2LogY * q11EdgeS000G032082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082E2LogY) * q11EdgeS000G032082E2LogP6) / ((1 : Rat) - (q11EdgeS000G032082E2LogY ^ 2))))) + ((q11EdgeS000G032082E2LogUp - q11EdgeS000G032082E2LogDown) / q11EdgeS000G032082E2LogDown)) + ((q11EdgeS000G032082E2LogK : Rat) * L2.lo))) = N3.frac (-1967018814503) 1099511627776 := root129_rup_cert (-1967018814503 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G032082E2LogPositive.lo = N3.frac (-1967018817945) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G032082E2LogPositive.hi = N3.frac (-1967018814503) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1967018817945 : Int) * 1099511627776 = (-1967018817945 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G032082E2LogY * q11EdgeS000G032082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G032082E2LogY) * q11EdgeS000G032082E2LogP6) / ((1 : Rat) - (q11EdgeS000G032082E2LogY ^ 2))))) + ((q11EdgeS000G032082E2LogK : Rat) * L2.hi))) = q11EdgeS000G032082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1967018814503 : Int) * 1099511627776 = (-1967018814503 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G032082E2LogY * q11EdgeS000G032082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082E2LogY) * q11EdgeS000G032082E2LogP6) / ((1 : Rat) - (q11EdgeS000G032082E2LogY ^ 2))))) + ((q11EdgeS000G032082E2LogUp - q11EdgeS000G032082E2LogDown) / q11EdgeS000G032082E2LogDown)) + ((q11EdgeS000G032082E2LogK : Rat) * L2.lo))) = q11EdgeS000G032082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G032082E2LogValue : QI := ⟨((-1967018817945 : Rat) / 1099511627776), ((-1967018814503 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G032082E2LogValue_exact : logI q11EdgeS000G032082E2LogArgument = q11EdgeS000G032082E2LogValue := by
  refine q11LogI082_exact q11EdgeS000G032082E2LogArgument q11EdgeS000G032082E2LogK q11EdgeS000G032082E2LogPositive q11EdgeS000G032082E2LogValue q11EdgeS000G032082E2LogK_exact q11EdgeS000G032082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082E2LogArgument = N3.frac (951196154516000445023512913704) (5691411108538396866567844140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5691411108538396866567844140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5691411108538396866567844140624 rfl
  have hInt7 : (0 : Int) * 5691411108538396866567844140625 < (951196154516000445023512913704 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 951196154516000445023512913703 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G032082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G032082E2LogPositive.lo = N3.frac (-1967018817945) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G032082E2LogPositive.hi = N3.frac (-1967018814503) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G032082E2LogValue.lo = N3.frac (-1967018817945) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G032082E2LogValue.hi = N3.frac (-1967018814503) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1967018817945 : Int) * 1099511627776 = (-1967018817945 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G032082E2LogPositive.lo = q11EdgeS000G032082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1967018814503 : Int) * 1099511627776 = (-1967018814503 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G032082E2LogPositive.hi = q11EdgeS000G032082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G032082E2AtanMagnitude : Rat := ((482873187061099 : Rat) / 68062646484375)
def q11EdgeS000G032082E2AtanReduced : Rat := ((68062646484375 : Rat) / 482873187061099)
def q11EdgeS000G032082E2AtanRatio : Rat := ((-210622601123599 : Rat) / 1999555394728771)
def q11EdgeS000G032082E2AtanDown : Rat := ((-7238546617 : Rat) / 68719476736)
def q11EdgeS000G032082E2AtanUp : Rat := ((-115816745871 : Rat) / 1099511627776)
def q11EdgeS000G032082E2AtanIndex : Nat := 1
theorem q11EdgeS000G032082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G032082E2AtanArgument = q11EdgeS000G032082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS000G032082E2AtanArgument = N3.frac (482873187061099) (68062646484375) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (68062646484375 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68062646484374 rfl
  have hInt5 : (0 : Int) * 68062646484375 ≤ (482873187061099 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 482873187061099 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G032082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G032082E2AtanMagnitude = N3.frac (482873187061099) (68062646484375) := rfl
  have hInt8 : (68062646484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (68062646484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (482873187061099 : Int) * 68062646484375 = (482873187061099 : Int) * 68062646484375 := rfl
  have hBridge11 : q11EdgeS000G032082E2AtanArgument = q11EdgeS000G032082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G032082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS000G032082E2AtanMagnitude = q11EdgeS000G032082E2AtanReduced := by
  have hBridge1 : q11EdgeS000G032082E2AtanMagnitude = N3.frac (482873187061099) (68062646484375) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (68062646484375 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68062646484374 rfl
  have hInt5 : (1 : Int) * 68062646484375 < (482873187061099 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 414810540576723 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G032082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68062646484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (482873187061099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (482873187061099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 68062646484375 * (482873187061099 : Int) = (68062646484375 : Int) * 1 * (482873187061099 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G032082E2AtanMagnitude) = N3.frac (68062646484375) (482873187061099) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G032082E2AtanReduced = N3.frac (68062646484375) (482873187061099) := rfl
  have hInt14 : (482873187061099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (482873187061099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (68062646484375 : Int) * 482873187061099 = (68062646484375 : Int) * 482873187061099 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G032082E2AtanMagnitude) = q11EdgeS000G032082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G032082E2AtanIndex_exact : atIdx q11EdgeS000G032082E2AtanReduced = q11EdgeS000G032082E2AtanIndex := by
  have hBridge1 : q11EdgeS000G032082E2AtanReduced = N3.frac (68062646484375) (482873187061099) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (482873187061099 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 482873187061098 rfl
  have hInt12 : (1 : Int) * 482873187061099 ≤ (68062646484375 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61627984813901 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS000G032082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (482873187061099 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 482873187061098 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (68062646484375 : Int) * 8 < (3 : Int) * 482873187061099 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 904118389308296 rfl
  have hBridge25 : q11EdgeS000G032082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS000G032082E2AtanIndex]
theorem q11EdgeS000G032082E2AtanRatio_exact : (q11EdgeS000G032082E2AtanReduced - (q11EdgeS000G032082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS000G032082E2AtanReduced * ((q11EdgeS000G032082E2AtanIndex : Rat) / 4)) = q11EdgeS000G032082E2AtanRatio := by
  have hBridge1 : q11EdgeS000G032082E2AtanReduced = N3.frac (68062646484375) (482873187061099) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS000G032082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS000G032082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS000G032082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G032082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (482873187061099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1931492748244396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((68062646484375 : Int) * 4 - (1 : Int) * 482873187061099) * (1931492748244396 : Int) = (-210622601123599 : Int) * 482873187061099 * 4 := rfl
  have hBridge16 : (q11EdgeS000G032082E2AtanReduced - ((q11EdgeS000G032082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-210622601123599) (1931492748244396) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (482873187061099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1931492748244396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68062646484375 : Int) * (1 : Int) * (1931492748244396 : Int) = (68062646484375 : Int) * 482873187061099 * 4 := rfl
  have hBridge22 : (q11EdgeS000G032082E2AtanReduced * ((q11EdgeS000G032082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (68062646484375) (1931492748244396) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1931492748244396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1931492748244396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1931492748244396 + (68062646484375 : Int) * 1) * (1931492748244396 : Int) = (1999555394728771 : Int) * 1 * 1931492748244396 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G032082E2AtanReduced * ((q11EdgeS000G032082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1999555394728771) (1931492748244396) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1931492748244396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1931492748244396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1999555394728771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1999555394728771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-210622601123599 : Int) * 1931492748244396 * (1999555394728771 : Int) = (-210622601123599 : Int) * 1931492748244396 * (1999555394728771 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G032082E2AtanReduced - ((q11EdgeS000G032082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G032082E2AtanReduced * ((q11EdgeS000G032082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-210622601123599) (1999555394728771) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G032082E2AtanRatio = N3.frac (-210622601123599) (1999555394728771) := rfl
  have hInt35 : (1999555394728771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1999555394728771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-210622601123599 : Int) * 1999555394728771 = (-210622601123599 : Int) * 1999555394728771 := rfl
  have hBridge38 : ((q11EdgeS000G032082E2AtanReduced - ((q11EdgeS000G032082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G032082E2AtanReduced * ((q11EdgeS000G032082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G032082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G032082E2AtanDown_exact : rdn q11EdgeS000G032082E2AtanRatio = q11EdgeS000G032082E2AtanDown := by
  have hBridge1 : q11EdgeS000G032082E2AtanRatio = N3.frac (-210622601123599) (1999555394728771) := rfl
  have hInt2 : 0 < (1999555394728771 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-115816745872 : Int) * 1999555394728771 ≤ (-210622601123599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 465216216397488 rfl
  have hInt4 : (-210622601123599 : Int) * 1099511627776 < ((-115816745872 : Int)+1) * 1999555394728771 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1534339178331282 rfl
  have hBridge5 : (rdn q11EdgeS000G032082E2AtanRatio) = N3.frac (-115816745872) 1099511627776 := root129_rdn_cert (-115816745872 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G032082E2AtanDown = N3.frac (-7238546617) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-115816745872 : Int) * 68719476736 = (-7238546617 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G032082E2AtanRatio) = q11EdgeS000G032082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G032082E2AtanUp_exact : rup q11EdgeS000G032082E2AtanRatio = q11EdgeS000G032082E2AtanUp := by
  have hBridge1 : q11EdgeS000G032082E2AtanRatio = N3.frac (-210622601123599) (1999555394728771) := rfl
  have hInt2 : 0 < (1999555394728771 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-115816745871 : Int)-1) * 1999555394728771 < (-210622601123599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 465216216397487 rfl
  have hInt4 : (-210622601123599 : Int) * 1099511627776 ≤ (-115816745871 : Int) * 1999555394728771 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1534339178331283 rfl
  have hBridge5 : (rup q11EdgeS000G032082E2AtanRatio) = N3.frac (-115816745871) 1099511627776 := root129_rup_cert (-115816745871 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G032082E2AtanUp = N3.frac (-115816745871) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-115816745871 : Int) * 1099511627776 = (-115816745871 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G032082E2AtanRatio) = q11EdgeS000G032082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G032082E2AtanH0 : Rat := ((8107801818783143327911703235343946846665023279057364373845011257879836367843301247956947620315514050333603670773 : Rat) / (3465 * 2 ^ 360))
def q11EdgeS000G032082E2AtanH1 : Rat := ((570614409950949112253744564211570816362258338975650065836138408948303037796691326438683003 : Rat) / (3465 * 2 ^ 288))
def q11EdgeS000G032082E2AtanH2 : Rat := ((72407965530944040136090308505424436621184370209851689533143974985493 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS000G032082E2AtanH3 : Rat := ((2188894182424276816949617409484075802011722719 : Rat) / (693 * 2 ^ 144))
def q11EdgeS000G032082E2AtanH4 : Rat := ((51474462297427758048455 : Rat) / (99 * 2 ^ 72))
def q11EdgeS000G032082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G032082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G032082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G032082E2AtanP1 : Rat := ((52396557126482144689 : Rat) / (1 * 2 ^ 72))
def q11EdgeS000G032082E2AtanP2 : Rat := ((2745399198708706823356604471129130906721 : Rat) / (1 * 2 ^ 144))
def q11EdgeS000G032082E2AtanP3 : Rat := ((143849465950139062146432575893843973275567618143707284554769 : Rat) / (1 * 2 ^ 216))
def q11EdgeS000G032082E2AtanP4 : Rat := ((7537216760270409493422964527554469664227902343651985673144659890252587602971841 : Rat) / (1 * 2 ^ 288))
def q11EdgeS000G032082E2AtanP5 : Rat := ((394924208554187187260355246289388433615947105539129647186860193758071384603230082307169079754702449 : Rat) / (1 * 2 ^ 360))
def q11EdgeS000G032082E2AtanP6 : Rat := ((20692668854140217433496392818305169331813346850301315549787159179893804359955026920698590323137551374589348782560643361 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS000G032082E2AtanH6_exact : hsum (-q11EdgeS000G032082E2AtanDown ^ 2) 6 0 = q11EdgeS000G032082E2AtanH6 := by
  have hBridge1 : q11EdgeS000G032082E2AtanDown = N3.frac (-7238546617) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7238546617 : Int) * (-7238546617 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (52396557126482144689 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G032082E2AtanDown * q11EdgeS000G032082E2AtanDown) = N3.frac (52396557126482144689) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082E2AtanDown ^ 2) = (q11EdgeS000G032082E2AtanDown * q11EdgeS000G032082E2AtanDown) := pow_two q11EdgeS000G032082E2AtanDown
  have hBridge8 : (q11EdgeS000G032082E2AtanDown ^ 2) = N3.frac (52396557126482144689) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082E2AtanDown ^ 2)) = N3.frac (-52396557126482144689) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52396557126482144689) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G032082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G032082E2AtanH5_exact : hsum (-q11EdgeS000G032082E2AtanDown ^ 2) 5 1 = q11EdgeS000G032082E2AtanH5 := by
  have hBridge1 : q11EdgeS000G032082E2AtanDown = N3.frac (-7238546617) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7238546617 : Int) * (-7238546617 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (52396557126482144689 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G032082E2AtanDown * q11EdgeS000G032082E2AtanDown) = N3.frac (52396557126482144689) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082E2AtanDown ^ 2) = (q11EdgeS000G032082E2AtanDown * q11EdgeS000G032082E2AtanDown) := pow_two q11EdgeS000G032082E2AtanDown
  have hBridge8 : (q11EdgeS000G032082E2AtanDown ^ 2) = N3.frac (52396557126482144689) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082E2AtanDown ^ 2)) = N3.frac (-52396557126482144689) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52396557126482144689) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-52396557126482144689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G032082E2AtanDown ^ 2)) * q11EdgeS000G032082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G032082E2AtanDown ^ 2)) * q11EdgeS000G032082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G032082E2AtanDown ^ 2)) * q11EdgeS000G032082E2AtanH6)) = q11EdgeS000G032082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082E2AtanDown ^ 2) 5 0 q11EdgeS000G032082E2AtanH6 q11EdgeS000G032082E2AtanH5 q11EdgeS000G032082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9363c2c9e245eb29 : q11EdgeS000G032082E2AtanH4 = N3.frac (51474462297427758048455) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G032082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082E2AtanH4_exact : hsum (-q11EdgeS000G032082E2AtanDown ^ 2) 4 2 = q11EdgeS000G032082E2AtanH4 := by
  have hBridge1 : q11EdgeS000G032082E2AtanDown = N3.frac (-7238546617) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7238546617 : Int) * (-7238546617 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (52396557126482144689 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G032082E2AtanDown * q11EdgeS000G032082E2AtanDown) = N3.frac (52396557126482144689) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082E2AtanDown ^ 2) = (q11EdgeS000G032082E2AtanDown * q11EdgeS000G032082E2AtanDown) := pow_two q11EdgeS000G032082E2AtanDown
  have hBridge8 : (q11EdgeS000G032082E2AtanDown ^ 2) = N3.frac (52396557126482144689) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082E2AtanDown ^ 2)) = N3.frac (-52396557126482144689) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52396557126482144689) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082E2AtanH4 = N3.frac (51474462297427758048455) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_9363c2c9e245eb29
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-52396557126482144689 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-52396557126482144689 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G032082E2AtanDown ^ 2)) * q11EdgeS000G032082E2AtanH5) = N3.frac (-52396557126482144689) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-52396557126482144689 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51474462297427758048455 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G032082E2AtanDown ^ 2)) * q11EdgeS000G032082E2AtanH5)) = N3.frac (51474462297427758048455) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51474462297427758048455 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51474462297427758048455 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G032082E2AtanDown ^ 2)) * q11EdgeS000G032082E2AtanH5)) = q11EdgeS000G032082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082E2AtanDown ^ 2) 4 1 q11EdgeS000G032082E2AtanH5 q11EdgeS000G032082E2AtanH4 q11EdgeS000G032082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e4e73cb67b60c75d : q11EdgeS000G032082E2AtanH3 = N3.frac (2188894182424276816949617409484075802011722719) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G032082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082E2AtanH3_exact : hsum (-q11EdgeS000G032082E2AtanDown ^ 2) 3 3 = q11EdgeS000G032082E2AtanH3 := by
  have hBridge1 : q11EdgeS000G032082E2AtanDown = N3.frac (-7238546617) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7238546617 : Int) * (-7238546617 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (52396557126482144689 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G032082E2AtanDown * q11EdgeS000G032082E2AtanDown) = N3.frac (52396557126482144689) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082E2AtanDown ^ 2) = (q11EdgeS000G032082E2AtanDown * q11EdgeS000G032082E2AtanDown) := pow_two q11EdgeS000G032082E2AtanDown
  have hBridge8 : (q11EdgeS000G032082E2AtanDown ^ 2) = N3.frac (52396557126482144689) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082E2AtanDown ^ 2)) = N3.frac (-52396557126482144689) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52396557126482144689) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082E2AtanH3 = N3.frac (2188894182424276816949617409484075802011722719) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_e4e73cb67b60c75d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082E2AtanH4 = N3.frac (51474462297427758048455) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_9363c2c9e245eb29
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-52396557126482144689 : Int) * (51474462297427758048455 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-2697084604322124866059814215444569582905495 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082E2AtanDown ^ 2)) * q11EdgeS000G032082E2AtanH4) = N3.frac (-2697084604322124866059814215444569582905495) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-2697084604322124866059814215444569582905495 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2188894182424276816949617409484075802011722719 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G032082E2AtanDown ^ 2)) * q11EdgeS000G032082E2AtanH4)) = N3.frac (2188894182424276816949617409484075802011722719) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2188894182424276816949617409484075802011722719 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2188894182424276816949617409484075802011722719 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G032082E2AtanDown ^ 2)) * q11EdgeS000G032082E2AtanH4)) = q11EdgeS000G032082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082E2AtanDown ^ 2) 3 2 q11EdgeS000G032082E2AtanH4 q11EdgeS000G032082E2AtanH3 q11EdgeS000G032082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2e9fb3609ab17bb3 : q11EdgeS000G032082E2AtanH2 = N3.frac (72407965530944040136090308505424436621184370209851689533143974985493) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G032082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082E2AtanH2_exact : hsum (-q11EdgeS000G032082E2AtanDown ^ 2) 2 4 = q11EdgeS000G032082E2AtanH2 := by
  have hBridge1 : q11EdgeS000G032082E2AtanDown = N3.frac (-7238546617) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7238546617 : Int) * (-7238546617 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (52396557126482144689 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G032082E2AtanDown * q11EdgeS000G032082E2AtanDown) = N3.frac (52396557126482144689) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082E2AtanDown ^ 2) = (q11EdgeS000G032082E2AtanDown * q11EdgeS000G032082E2AtanDown) := pow_two q11EdgeS000G032082E2AtanDown
  have hBridge8 : (q11EdgeS000G032082E2AtanDown ^ 2) = N3.frac (52396557126482144689) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082E2AtanDown ^ 2)) = N3.frac (-52396557126482144689) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52396557126482144689) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082E2AtanH2 = N3.frac (72407965530944040136090308505424436621184370209851689533143974985493) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_2e9fb3609ab17bb3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082E2AtanH3 = N3.frac (2188894182424276816949617409484075802011722719) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_e4e73cb67b60c75d
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-52396557126482144689 : Int) * (2188894182424276816949617409484075802011722719 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-114690519073218049113376935871834595161986180545768913218706489391 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082E2AtanDown ^ 2)) * q11EdgeS000G032082E2AtanH3) = N3.frac (-114690519073218049113376935871834595161986180545768913218706489391) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-114690519073218049113376935871834595161986180545768913218706489391 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72407965530944040136090308505424436621184370209851689533143974985493 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G032082E2AtanDown ^ 2)) * q11EdgeS000G032082E2AtanH3)) = N3.frac (72407965530944040136090308505424436621184370209851689533143974985493) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72407965530944040136090308505424436621184370209851689533143974985493 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72407965530944040136090308505424436621184370209851689533143974985493 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G032082E2AtanDown ^ 2)) * q11EdgeS000G032082E2AtanH3)) = q11EdgeS000G032082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082E2AtanDown ^ 2) 2 3 q11EdgeS000G032082E2AtanH3 q11EdgeS000G032082E2AtanH2 q11EdgeS000G032082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c91140c3abe78a7e : q11EdgeS000G032082E2AtanH1 = N3.frac (570614409950949112253744564211570816362258338975650065836138408948303037796691326438683003) (((3465 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G032082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082E2AtanH1_exact : hsum (-q11EdgeS000G032082E2AtanDown ^ 2) 1 5 = q11EdgeS000G032082E2AtanH1 := by
  have hBridge1 : q11EdgeS000G032082E2AtanDown = N3.frac (-7238546617) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7238546617 : Int) * (-7238546617 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (52396557126482144689 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G032082E2AtanDown * q11EdgeS000G032082E2AtanDown) = N3.frac (52396557126482144689) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082E2AtanDown ^ 2) = (q11EdgeS000G032082E2AtanDown * q11EdgeS000G032082E2AtanDown) := pow_two q11EdgeS000G032082E2AtanDown
  have hBridge8 : (q11EdgeS000G032082E2AtanDown ^ 2) = N3.frac (52396557126482144689) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082E2AtanDown ^ 2)) = N3.frac (-52396557126482144689) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52396557126482144689) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082E2AtanH1 = N3.frac (570614409950949112253744564211570816362258338975650065836138408948303037796691326438683003) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_c91140c3abe78a7e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082E2AtanH2 = N3.frac (72407965530944040136090308505424436621184370209851689533143974985493) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_2e9fb3609ab17bb3
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-52396557126482144689 : Int) * (72407965530944040136090308505424436621184370209851689533143974985493 : Int) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (-3793928102354459435721932398007253953768515195286547807597484363296181252784722301996677 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082E2AtanDown ^ 2)) * q11EdgeS000G032082E2AtanH2) = N3.frac (-3793928102354459435721932398007253953768515195286547807597484363296181252784722301996677) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) + (-3793928102354459435721932398007253953768515195286547807597484363296181252784722301996677 : Int) * 3) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (570614409950949112253744564211570816362258338975650065836138408948303037796691326438683003 : Int) * 3 * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G032082E2AtanDown ^ 2)) * q11EdgeS000G032082E2AtanH2)) = N3.frac (570614409950949112253744564211570816362258338975650065836138408948303037796691326438683003) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (570614409950949112253744564211570816362258338975650065836138408948303037796691326438683003 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) = (570614409950949112253744564211570816362258338975650065836138408948303037796691326438683003 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G032082E2AtanDown ^ 2)) * q11EdgeS000G032082E2AtanH2)) = q11EdgeS000G032082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082E2AtanDown ^ 2) 1 4 q11EdgeS000G032082E2AtanH2 q11EdgeS000G032082E2AtanH1 q11EdgeS000G032082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8cf3c6da72f1dce0 : q11EdgeS000G032082E2AtanH0 = N3.frac (8107801818783143327911703235343946846665023279057364373845011257879836367843301247956947620315514050333603670773) (((3465 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G032082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082E2AtanH0_exact : hsum (-q11EdgeS000G032082E2AtanDown ^ 2) 0 6 = q11EdgeS000G032082E2AtanH0 := by
  have hBridge1 : q11EdgeS000G032082E2AtanDown = N3.frac (-7238546617) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7238546617 : Int) * (-7238546617 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (52396557126482144689 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G032082E2AtanDown * q11EdgeS000G032082E2AtanDown) = N3.frac (52396557126482144689) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082E2AtanDown ^ 2) = (q11EdgeS000G032082E2AtanDown * q11EdgeS000G032082E2AtanDown) := pow_two q11EdgeS000G032082E2AtanDown
  have hBridge8 : (q11EdgeS000G032082E2AtanDown ^ 2) = N3.frac (52396557126482144689) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082E2AtanDown ^ 2)) = N3.frac (-52396557126482144689) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52396557126482144689) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082E2AtanH0 = N3.frac (8107801818783143327911703235343946846665023279057364373845011257879836367843301247956947620315514050333603670773) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_8cf3c6da72f1dce0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082E2AtanH1 = N3.frac (570614409950949112253744564211570816362258338975650065836138408948303037796691326438683003) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_c91140c3abe78a7e
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-52396557126482144689 : Int) * (570614409950949112253744564211570816362258338975650065836138408948303037796691326438683003 : Int) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (-29898230528188806725347032531105953191716752909963978155751958479267904178817008644769409087709505672051021067 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082E2AtanDown ^ 2)) * q11EdgeS000G032082E2AtanH1) = N3.frac (-29898230528188806725347032531105953191716752909963978155751958479267904178817008644769409087709505672051021067) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) + (-29898230528188806725347032531105953191716752909963978155751958479267904178817008644769409087709505672051021067 : Int) * 1) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (8107801818783143327911703235343946846665023279057364373845011257879836367843301247956947620315514050333603670773 : Int) * 1 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G032082E2AtanDown ^ 2)) * q11EdgeS000G032082E2AtanH1)) = N3.frac (8107801818783143327911703235343946846665023279057364373845011257879836367843301247956947620315514050333603670773) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8107801818783143327911703235343946846665023279057364373845011257879836367843301247956947620315514050333603670773 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) = (8107801818783143327911703235343946846665023279057364373845011257879836367843301247956947620315514050333603670773 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G032082E2AtanDown ^ 2)) * q11EdgeS000G032082E2AtanH1)) = q11EdgeS000G032082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082E2AtanDown ^ 2) 0 5 q11EdgeS000G032082E2AtanH1 q11EdgeS000G032082E2AtanH0 q11EdgeS000G032082E2AtanH1_exact hBridge33
theorem q11EdgeS000G032082E2AtanP0_exact : (q11EdgeS000G032082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G032082E2AtanP0 := by
  have hBridge1 : q11EdgeS000G032082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G032082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bbaac693b7b527c5 : q11EdgeS000G032082E2AtanP1 = N3.frac (52396557126482144689) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G032082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082E2AtanP1_exact : (q11EdgeS000G032082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G032082E2AtanP1 := by
  have hBridge1 : q11EdgeS000G032082E2AtanP1 = N3.frac (52396557126482144689) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_bbaac693b7b527c5
  have hBridge2 : q11EdgeS000G032082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G032082E2AtanDown = N3.frac (-7238546617) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7238546617 : Int) * (-7238546617 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (52396557126482144689 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G032082E2AtanDown * q11EdgeS000G032082E2AtanDown) = N3.frac (52396557126482144689) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082E2AtanDown ^ 2) = (q11EdgeS000G032082E2AtanDown * q11EdgeS000G032082E2AtanDown) := pow_two q11EdgeS000G032082E2AtanDown
  have hBridge10 : (q11EdgeS000G032082E2AtanDown ^ 2) = N3.frac (52396557126482144689) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (52396557126482144689 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (52396557126482144689 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082E2AtanP0 * (q11EdgeS000G032082E2AtanDown ^ 2)) = N3.frac (52396557126482144689) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52396557126482144689 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (52396557126482144689 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082E2AtanP0 * (q11EdgeS000G032082E2AtanDown ^ 2)) = q11EdgeS000G032082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082E2AtanDown ^ 2) 0 q11EdgeS000G032082E2AtanP0 q11EdgeS000G032082E2AtanP1 q11EdgeS000G032082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7c24f19ee1e2c269 : q11EdgeS000G032082E2AtanP2 = N3.frac (2745399198708706823356604471129130906721) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G032082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082E2AtanP2_exact : (q11EdgeS000G032082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G032082E2AtanP2 := by
  have hBridge1 : q11EdgeS000G032082E2AtanP2 = N3.frac (2745399198708706823356604471129130906721) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_7c24f19ee1e2c269
  have hBridge2 : q11EdgeS000G032082E2AtanP1 = N3.frac (52396557126482144689) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_bbaac693b7b527c5
  have hBridge3 : q11EdgeS000G032082E2AtanDown = N3.frac (-7238546617) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7238546617 : Int) * (-7238546617 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (52396557126482144689 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G032082E2AtanDown * q11EdgeS000G032082E2AtanDown) = N3.frac (52396557126482144689) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082E2AtanDown ^ 2) = (q11EdgeS000G032082E2AtanDown * q11EdgeS000G032082E2AtanDown) := pow_two q11EdgeS000G032082E2AtanDown
  have hBridge10 : (q11EdgeS000G032082E2AtanDown ^ 2) = N3.frac (52396557126482144689) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (52396557126482144689 : Int) * (52396557126482144689 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (2745399198708706823356604471129130906721 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082E2AtanP1 * (q11EdgeS000G032082E2AtanDown ^ 2)) = N3.frac (2745399198708706823356604471129130906721) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2745399198708706823356604471129130906721 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (2745399198708706823356604471129130906721 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082E2AtanP1 * (q11EdgeS000G032082E2AtanDown ^ 2)) = q11EdgeS000G032082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082E2AtanDown ^ 2) 1 q11EdgeS000G032082E2AtanP1 q11EdgeS000G032082E2AtanP2 q11EdgeS000G032082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d95d23a6a6690641 : q11EdgeS000G032082E2AtanP3 = N3.frac (143849465950139062146432575893843973275567618143707284554769) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G032082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082E2AtanP3_exact : (q11EdgeS000G032082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G032082E2AtanP3 := by
  have hBridge1 : q11EdgeS000G032082E2AtanP3 = N3.frac (143849465950139062146432575893843973275567618143707284554769) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_d95d23a6a6690641
  have hBridge2 : q11EdgeS000G032082E2AtanP2 = N3.frac (2745399198708706823356604471129130906721) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_7c24f19ee1e2c269
  have hBridge3 : q11EdgeS000G032082E2AtanDown = N3.frac (-7238546617) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7238546617 : Int) * (-7238546617 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (52396557126482144689 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G032082E2AtanDown * q11EdgeS000G032082E2AtanDown) = N3.frac (52396557126482144689) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082E2AtanDown ^ 2) = (q11EdgeS000G032082E2AtanDown * q11EdgeS000G032082E2AtanDown) := pow_two q11EdgeS000G032082E2AtanDown
  have hBridge10 : (q11EdgeS000G032082E2AtanDown ^ 2) = N3.frac (52396557126482144689) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2745399198708706823356604471129130906721 : Int) * (52396557126482144689 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (143849465950139062146432575893843973275567618143707284554769 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082E2AtanP2 * (q11EdgeS000G032082E2AtanDown ^ 2)) = N3.frac (143849465950139062146432575893843973275567618143707284554769) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (143849465950139062146432575893843973275567618143707284554769 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (143849465950139062146432575893843973275567618143707284554769 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082E2AtanP2 * (q11EdgeS000G032082E2AtanDown ^ 2)) = q11EdgeS000G032082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082E2AtanDown ^ 2) 2 q11EdgeS000G032082E2AtanP2 q11EdgeS000G032082E2AtanP3 q11EdgeS000G032082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2c5c0447928b8684 : q11EdgeS000G032082E2AtanP4 = N3.frac (7537216760270409493422964527554469664227902343651985673144659890252587602971841) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G032082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082E2AtanP4_exact : (q11EdgeS000G032082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G032082E2AtanP4 := by
  have hBridge1 : q11EdgeS000G032082E2AtanP4 = N3.frac (7537216760270409493422964527554469664227902343651985673144659890252587602971841) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_2c5c0447928b8684
  have hBridge2 : q11EdgeS000G032082E2AtanP3 = N3.frac (143849465950139062146432575893843973275567618143707284554769) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_d95d23a6a6690641
  have hBridge3 : q11EdgeS000G032082E2AtanDown = N3.frac (-7238546617) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7238546617 : Int) * (-7238546617 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (52396557126482144689 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G032082E2AtanDown * q11EdgeS000G032082E2AtanDown) = N3.frac (52396557126482144689) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082E2AtanDown ^ 2) = (q11EdgeS000G032082E2AtanDown * q11EdgeS000G032082E2AtanDown) := pow_two q11EdgeS000G032082E2AtanDown
  have hBridge10 : (q11EdgeS000G032082E2AtanDown ^ 2) = N3.frac (52396557126482144689) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (143849465950139062146432575893843973275567618143707284554769 : Int) * (52396557126482144689 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (7537216760270409493422964527554469664227902343651985673144659890252587602971841 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082E2AtanP3 * (q11EdgeS000G032082E2AtanDown ^ 2)) = N3.frac (7537216760270409493422964527554469664227902343651985673144659890252587602971841) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7537216760270409493422964527554469664227902343651985673144659890252587602971841 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (7537216760270409493422964527554469664227902343651985673144659890252587602971841 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082E2AtanP3 * (q11EdgeS000G032082E2AtanDown ^ 2)) = q11EdgeS000G032082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082E2AtanDown ^ 2) 3 q11EdgeS000G032082E2AtanP3 q11EdgeS000G032082E2AtanP4 q11EdgeS000G032082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d45809c79b85895e : q11EdgeS000G032082E2AtanP5 = N3.frac (394924208554187187260355246289388433615947105539129647186860193758071384603230082307169079754702449) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G032082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082E2AtanP5_exact : (q11EdgeS000G032082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G032082E2AtanP5 := by
  have hBridge1 : q11EdgeS000G032082E2AtanP5 = N3.frac (394924208554187187260355246289388433615947105539129647186860193758071384603230082307169079754702449) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_d45809c79b85895e
  have hBridge2 : q11EdgeS000G032082E2AtanP4 = N3.frac (7537216760270409493422964527554469664227902343651985673144659890252587602971841) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_2c5c0447928b8684
  have hBridge3 : q11EdgeS000G032082E2AtanDown = N3.frac (-7238546617) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7238546617 : Int) * (-7238546617 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (52396557126482144689 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G032082E2AtanDown * q11EdgeS000G032082E2AtanDown) = N3.frac (52396557126482144689) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082E2AtanDown ^ 2) = (q11EdgeS000G032082E2AtanDown * q11EdgeS000G032082E2AtanDown) := pow_two q11EdgeS000G032082E2AtanDown
  have hBridge10 : (q11EdgeS000G032082E2AtanDown ^ 2) = N3.frac (52396557126482144689) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7537216760270409493422964527554469664227902343651985673144659890252587602971841 : Int) * (52396557126482144689 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (394924208554187187260355246289388433615947105539129647186860193758071384603230082307169079754702449 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082E2AtanP4 * (q11EdgeS000G032082E2AtanDown ^ 2)) = N3.frac (394924208554187187260355246289388433615947105539129647186860193758071384603230082307169079754702449) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (394924208554187187260355246289388433615947105539129647186860193758071384603230082307169079754702449 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (394924208554187187260355246289388433615947105539129647186860193758071384603230082307169079754702449 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082E2AtanP4 * (q11EdgeS000G032082E2AtanDown ^ 2)) = q11EdgeS000G032082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082E2AtanDown ^ 2) 4 q11EdgeS000G032082E2AtanP4 q11EdgeS000G032082E2AtanP5 q11EdgeS000G032082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d866b860a2c5a27a : q11EdgeS000G032082E2AtanP6 = N3.frac (20692668854140217433496392818305169331813346850301315549787159179893804359955026920698590323137551374589348782560643361) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS000G032082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082E2AtanP6_exact : (q11EdgeS000G032082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G032082E2AtanP6 := by
  have hBridge1 : q11EdgeS000G032082E2AtanP6 = N3.frac (20692668854140217433496392818305169331813346850301315549787159179893804359955026920698590323137551374589348782560643361) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_d866b860a2c5a27a
  have hBridge2 : q11EdgeS000G032082E2AtanP5 = N3.frac (394924208554187187260355246289388433615947105539129647186860193758071384603230082307169079754702449) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_d45809c79b85895e
  have hBridge3 : q11EdgeS000G032082E2AtanDown = N3.frac (-7238546617) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7238546617 : Int) * (-7238546617 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (52396557126482144689 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G032082E2AtanDown * q11EdgeS000G032082E2AtanDown) = N3.frac (52396557126482144689) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082E2AtanDown ^ 2) = (q11EdgeS000G032082E2AtanDown * q11EdgeS000G032082E2AtanDown) := pow_two q11EdgeS000G032082E2AtanDown
  have hBridge10 : (q11EdgeS000G032082E2AtanDown ^ 2) = N3.frac (52396557126482144689) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (394924208554187187260355246289388433615947105539129647186860193758071384603230082307169079754702449 : Int) * (52396557126482144689 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (20692668854140217433496392818305169331813346850301315549787159179893804359955026920698590323137551374589348782560643361 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082E2AtanP5 * (q11EdgeS000G032082E2AtanDown ^ 2)) = N3.frac (20692668854140217433496392818305169331813346850301315549787159179893804359955026920698590323137551374589348782560643361) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20692668854140217433496392818305169331813346850301315549787159179893804359955026920698590323137551374589348782560643361 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (20692668854140217433496392818305169331813346850301315549787159179893804359955026920698590323137551374589348782560643361 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082E2AtanP5 * (q11EdgeS000G032082E2AtanDown ^ 2)) = q11EdgeS000G032082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082E2AtanDown ^ 2) 5 q11EdgeS000G032082E2AtanP5 q11EdgeS000G032082E2AtanP6 q11EdgeS000G032082E2AtanP5_exact hBridge19
def q11EdgeS000G032082E2AtanSeries : QI := ⟨((-3602944235025708476164824500071445176052220926814441674322386819540937684566809801473393967553881434248949136770143671559830330699184816812483873 : Rat) / (45045 * 2 ^ 468)), ((-3602944234993446740574359766828203882745593268823675058416742340515591441330082387982522610695426983179965596269150016592759159449690878863710943 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS000G032082E2AtanShifted : QI := ⟨((458467637307121569976583169963697858460488521969465405102453585722839959794447348167650186389298127176190197070962609882424486790347721713371454507619639955119 : Rat) / (4295825958251953125 * 2 ^ 468)), ((458467637310198288846662824099026670927169408695412815232265456419806157678123548717496208258576223683847399001774704299520423757003839704329605668567317672273 : Rat) / (4295825958251953125 * 2 ^ 468))⟩
def q11EdgeS000G032082E2AtanPositive : QI := ⟨((4684390275213358424915948241070422972898465537937267530866395588958339671783790148029571394851402849241598071418872714721429110863371591068480775945537871744687 : Rat) / (4295825958251953125 * 2 ^ 468)), ((4684390275216435143802398120373699591557543570126372523121187347201385990680156211590463365087214950477369411289385549043867321722904839051946960171666023051601 : Rat) / (4295825958251953125 * 2 ^ 468))⟩
def q11EdgeS000G032082E2AtanValue : QI := ⟨((786571584049 : Rat) / 549755813888), ((393285792025 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_1c8205256cf252ab : q11EdgeS000G032082E2AtanSeries.lo = N3.frac (-3602944235025708476164824500071445176052220926814441674322386819540937684566809801473393967553881434248949136770143671559830330699184816812483873) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G032082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_73885344c0d0c8c2 : q11EdgeS000G032082E2AtanSeries.hi = N3.frac (-3602944234993446740574359766828203882745593268823675058416742340515591441330082387982522610695426983179965596269150016592759159449690878863710943) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G032082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082E2AtanSeries_exact : atser q11EdgeS000G032082E2AtanRatio = q11EdgeS000G032082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G032082E2AtanRatio q11EdgeS000G032082E2AtanDown q11EdgeS000G032082E2AtanUp q11EdgeS000G032082E2AtanH0 q11EdgeS000G032082E2AtanP6 q11EdgeS000G032082E2AtanSeries
    q11EdgeS000G032082E2AtanDown_exact q11EdgeS000G032082E2AtanUp_exact q11EdgeS000G032082E2AtanH0_exact q11EdgeS000G032082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082E2AtanDown = N3.frac (-7238546617) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G032082E2AtanUp = N3.frac (-115816745871) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G032082E2AtanH0 = N3.frac (8107801818783143327911703235343946846665023279057364373845011257879836367843301247956947620315514050333603670773) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_8cf3c6da72f1dce0
  have hBridge7 : q11EdgeS000G032082E2AtanP6 = N3.frac (20692668854140217433496392818305169331813346850301315549787159179893804359955026920698590323137551374589348782560643361) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_d866b860a2c5a27a
  have hInt8 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-7238546617 : Int) * 1 < (0 : Int) * 68719476736 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7238546616 rfl
  have hBridge11 : q11EdgeS000G032082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-7238546617 : Int) * (8107801818783143327911703235343946846665023279057364373845011257879836367843301247956947620315514050333603670773 : Int) * (((3465 * 2 ^ 396 : Nat) : Int) : Int) = (-58688701426659169192881381128906881278354921988846931837232129523053004132965695834510641358681064701658274572492680924941 : Int) * 68719476736 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G032082E2AtanDown * q11EdgeS000G032082E2AtanH0) = N3.frac (-58688701426659169192881381128906881278354921988846931837232129523053004132965695834510641358681064701658274572492680924941) (((3465 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS000G032082E2AtanDown) = N3.frac (7238546617) (68719476736) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-7238546617) (68719476736))
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (7238546617 : Int) * (20692668854140217433496392818305169331813346850301315549787159179893804359955026920698590323137551374589348782560643361 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (149784848130837937346879736716645979140409652318696193103561336151660791969012310388966708260216259328197430394237413598110059737 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS000G032082E2AtanDown) * q11EdgeS000G032082E2AtanP6) = N3.frac (149784848130837937346879736716645979140409652318696193103561336151660791969012310388966708260216259328197430394237413598110059737) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (149784848130837937346879736716645979140409652318696193103561336151660791969012310388966708260216259328197430394237413598110059737 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (149784848130837937346879736716645979140409652318696193103561336151660791969012310388966708260216259328197430394237413598110059737 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS000G032082E2AtanDown) * q11EdgeS000G032082E2AtanP6) / (13 : Rat)) = N3.frac (149784848130837937346879736716645979140409652318696193103561336151660791969012310388966708260216259328197430394237413598110059737) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-58688701426659169192881381128906881278354921988846931837232129523053004132965695834510641358681064701658274572492680924941 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (149784848130837937346879736716645979140409652318696193103561336151660791969012310388966708260216259328197430394237413598110059737 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (-3602944235025708476164824500071445176052220926814441674322386819540937684566809801473393967553881434248949136770143671559830330699184816812483873 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS000G032082E2AtanDown * q11EdgeS000G032082E2AtanH0) - (((-q11EdgeS000G032082E2AtanDown) * q11EdgeS000G032082E2AtanP6) / (13 : Rat))) = N3.frac (-3602944235025708476164824500071445176052220926814441674322386819540937684566809801473393967553881434248949136770143671559830330699184816812483873) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-58688701426659169192881381128906881278354921988846931837232129523053004132965695834510641358681064701658274572492680924941 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (149784848130837937346879736716645979140409652318696193103561336151660791969012310388966708260216259328197430394237413598110059737 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (-3602944235024670467167277793165631299476774570178998635431818254922730004507278792185048712242885894960705838092999263367198265422949914098506463 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS000G032082E2AtanDown * q11EdgeS000G032082E2AtanH0) + (((-q11EdgeS000G032082E2AtanDown) * q11EdgeS000G032082E2AtanP6) / (13 : Rat))) = N3.frac (-3602944235024670467167277793165631299476774570178998635431818254922730004507278792185048712242885894960705838092999263367198265422949914098506463) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-115816745871 : Int) * 68719476736 - (-7238546617 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge44 : (q11EdgeS000G032082E2AtanUp - q11EdgeS000G032082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-3602944235024670467167277793165631299476774570178998635431818254922730004507278792185048712242885894960705838092999263367198265422949914098506463 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 468 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (-3602944234993446740574359766828203882745593268823675058416742340515591441330082387982522610695426983179965596269150016592759159449690878863710943 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS000G032082E2AtanDown * q11EdgeS000G032082E2AtanH0) + (((-q11EdgeS000G032082E2AtanDown) * q11EdgeS000G032082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G032082E2AtanUp - q11EdgeS000G032082E2AtanDown)) = N3.frac (-3602944234993446740574359766828203882745593268823675058416742340515591441330082387982522610695426983179965596269150016592759159449690878863710943) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS000G032082E2AtanSeries.lo = N3.frac (-3602944235025708476164824500071445176052220926814441674322386819540937684566809801473393967553881434248949136770143671559830330699184816812483873) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1c8205256cf252ab
  have hBridge53 : q11EdgeS000G032082E2AtanSeries.hi = N3.frac (-3602944234993446740574359766828203882745593268823675058416742340515591441330082387982522610695426983179965596269150016592759159449690878863710943) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_73885344c0d0c8c2
  have hInt54 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-3602944235025708476164824500071445176052220926814441674322386819540937684566809801473393967553881434248949136770143671559830330699184816812483873 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (-3602944235025708476164824500071445176052220926814441674322386819540937684566809801473393967553881434248949136770143671559830330699184816812483873 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS000G032082E2AtanDown * q11EdgeS000G032082E2AtanH0) - (((-q11EdgeS000G032082E2AtanDown) * q11EdgeS000G032082E2AtanP6) / (13 : Rat))) = q11EdgeS000G032082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-3602944234993446740574359766828203882745593268823675058416742340515591441330082387982522610695426983179965596269150016592759159449690878863710943 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (-3602944234993446740574359766828203882745593268823675058416742340515591441330082387982522610695426983179965596269150016592759159449690878863710943 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS000G032082E2AtanDown * q11EdgeS000G032082E2AtanH0) + (((-q11EdgeS000G032082E2AtanDown) * q11EdgeS000G032082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G032082E2AtanUp - q11EdgeS000G032082E2AtanDown)) = q11EdgeS000G032082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_e2e541a4e9db67a0 : q11EdgeS000G032082E2AtanShifted.lo = N3.frac (458467637307121569976583169963697858460488521969465405102453585722839959794447348167650186389298127176190197070962609882424486790347721713371454507619639955119) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G032082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e9c6739b0cdce3bb : q11EdgeS000G032082E2AtanShifted.hi = N3.frac (458467637310198288846662824099026670927169408695412815232265456419806157678123548717496208258576223683847399001774704299520423757003839704329605668567317672273) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G032082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082E2AtanShifted_exact : atanS q11EdgeS000G032082E2AtanReduced = q11EdgeS000G032082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G032082E2AtanReduced q11EdgeS000G032082E2AtanRatio q11EdgeS000G032082E2AtanIndex q11EdgeS000G032082E2AtanSeries q11EdgeS000G032082E2AtanShifted
    q11EdgeS000G032082E2AtanIndex_exact q11EdgeS000G032082E2AtanRatio_exact q11EdgeS000G032082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS000G032082E2AtanSeries.lo = N3.frac (-3602944235025708476164824500071445176052220926814441674322386819540937684566809801473393967553881434248949136770143671559830330699184816812483873) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1c8205256cf252ab
  have hBridge9 : q11EdgeS000G032082E2AtanSeries.hi = N3.frac (-3602944234993446740574359766828203882745593268823675058416742340515591441330082387982522610695426983179965596269150016592759159449690878863710943) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_73885344c0d0c8c2
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (-3602944235025708476164824500071445176052220926814441674322386819540937684566809801473393967553881434248949136770143671559830330699184816812483873 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (458467637307121569976583169963697858460488521969465405102453585722839959794447348167650186389298127176190197070962609882424486790347721713371454507619639955119 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS000G032082E2AtanSeries.lo) = N3.frac (458467637307121569976583169963697858460488521969465405102453585722839959794447348167650186389298127176190197070962609882424486790347721713371454507619639955119) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (-3602944234993446740574359766828203882745593268823675058416742340515591441330082387982522610695426983179965596269150016592759159449690878863710943 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (458467637310198288846662824099026670927169408695412815232265456419806157678123548717496208258576223683847399001774704299520423757003839704329605668567317672273 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS000G032082E2AtanSeries.hi) = N3.frac (458467637310198288846662824099026670927169408695412815232265456419806157678123548717496208258576223683847399001774704299520423757003839704329605668567317672273) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS000G032082E2AtanShifted.lo = N3.frac (458467637307121569976583169963697858460488521969465405102453585722839959794447348167650186389298127176190197070962609882424486790347721713371454507619639955119) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e2e541a4e9db67a0
  have hBridge21 : q11EdgeS000G032082E2AtanShifted.hi = N3.frac (458467637310198288846662824099026670927169408695412815232265456419806157678123548717496208258576223683847399001774704299520423757003839704329605668567317672273) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e9c6739b0cdce3bb
  have hInt22 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (458467637307121569976583169963697858460488521969465405102453585722839959794447348167650186389298127176190197070962609882424486790347721713371454507619639955119 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (458467637307121569976583169963697858460488521969465405102453585722839959794447348167650186389298127176190197070962609882424486790347721713371454507619639955119 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS000G032082E2AtanSeries.lo) = q11EdgeS000G032082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (458467637310198288846662824099026670927169408695412815232265456419806157678123548717496208258576223683847399001774704299520423757003839704329605668567317672273 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (458467637310198288846662824099026670927169408695412815232265456419806157678123548717496208258576223683847399001774704299520423757003839704329605668567317672273 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS000G032082E2AtanSeries.hi) = q11EdgeS000G032082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS000G032082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7b65a698890d843e : q11EdgeS000G032082E2AtanPositive.lo = N3.frac (4684390275213358424915948241070422972898465537937267530866395588958339671783790148029571394851402849241598071418872714721429110863371591068480775945537871744687) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G032082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2c4df21433f5edcd : q11EdgeS000G032082E2AtanPositive.hi = N3.frac (4684390275216435143802398120373699591557543570126372523121187347201385990680156211590463365087214950477369411289385549043867321722904839051946960171666023051601) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G032082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082E2AtanPositive_exact : atanP q11EdgeS000G032082E2AtanMagnitude = q11EdgeS000G032082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G032082E2AtanMagnitude q11EdgeS000G032082E2AtanReduced q11EdgeS000G032082E2AtanShifted q11EdgeS000G032082E2AtanPositive
    q11EdgeS000G032082E2AtanReduced_exact q11EdgeS000G032082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082E2AtanMagnitude = N3.frac (482873187061099) (68062646484375) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (68062646484375 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68062646484374 rfl
  have hInt7 : (1 : Int) * 68062646484375 < (482873187061099 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 414810540576723 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G032082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G032082E2AtanShifted.lo = N3.frac (458467637307121569976583169963697858460488521969465405102453585722839959794447348167650186389298127176190197070962609882424486790347721713371454507619639955119) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e2e541a4e9db67a0
  have hBridge24 : q11EdgeS000G032082E2AtanShifted.hi = N3.frac (458467637310198288846662824099026670927169408695412815232265456419806157678123548717496208258576223683847399001774704299520423757003839704329605668567317672273) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e9c6739b0cdce3bb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) - (458467637310198288846662824099026670927169408695412815232265456419806157678123548717496208258576223683847399001774704299520423757003839704329605668567317672273 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (4684390275213358424915948241070422972898465537937267530866395588958339671783790148029571394851402849241598071418872714721429110863371591068480775945537871744687 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G032082E2AtanShifted.hi) = N3.frac (4684390275213358424915948241070422972898465537937267530866395588958339671783790148029571394851402849241598071418872714721429110863371591068480775945537871744687) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) - (458467637307121569976583169963697858460488521969465405102453585722839959794447348167650186389298127176190197070962609882424486790347721713371454507619639955119 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (4684390275216435143802398120373699591557543570126372523121187347201385990680156211590463365087214950477369411289385549043867321722904839051946960171666023051601 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G032082E2AtanShifted.lo) = N3.frac (4684390275216435143802398120373699591557543570126372523121187347201385990680156211590463365087214950477369411289385549043867321722904839051946960171666023051601) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G032082E2AtanPositive.lo = N3.frac (4684390275213358424915948241070422972898465537937267530866395588958339671783790148029571394851402849241598071418872714721429110863371591068480775945537871744687) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7b65a698890d843e
  have hBridge46 : q11EdgeS000G032082E2AtanPositive.hi = N3.frac (4684390275216435143802398120373699591557543570126372523121187347201385990680156211590463365087214950477369411289385549043867321722904839051946960171666023051601) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2c4df21433f5edcd
  have hInt47 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (4684390275213358424915948241070422972898465537937267530866395588958339671783790148029571394851402849241598071418872714721429110863371591068480775945537871744687 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (4684390275213358424915948241070422972898465537937267530866395588958339671783790148029571394851402849241598071418872714721429110863371591068480775945537871744687 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G032082E2AtanShifted.hi) = q11EdgeS000G032082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (4684390275216435143802398120373699591557543570126372523121187347201385990680156211590463365087214950477369411289385549043867321722904839051946960171666023051601 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (4684390275216435143802398120373699591557543570126372523121187347201385990680156211590463365087214950477369411289385549043867321722904839051946960171666023051601 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G032082E2AtanShifted.lo) = q11EdgeS000G032082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G032082E2AtanValue_exact : atanI q11EdgeS000G032082E2AtanArgument = q11EdgeS000G032082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G032082E2AtanArgument q11EdgeS000G032082E2AtanMagnitude q11EdgeS000G032082E2AtanPositive q11EdgeS000G032082E2AtanValue
    q11EdgeS000G032082E2AtanMagnitude_exact q11EdgeS000G032082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082E2AtanArgument = N3.frac (482873187061099) (68062646484375) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (68062646484375 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68062646484374 rfl
  have hInt7 : (0 : Int) * 68062646484375 ≤ (482873187061099 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 482873187061099 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G032082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G032082E2AtanPositive.lo = N3.frac (4684390275213358424915948241070422972898465537937267530866395588958339671783790148029571394851402849241598071418872714721429110863371591068480775945537871744687) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7b65a698890d843e
  have hBridge10 : q11EdgeS000G032082E2AtanPositive.hi = N3.frac (4684390275216435143802398120373699591557543570126372523121187347201385990680156211590463365087214950477369411289385549043867321722904839051946960171666023051601) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2c4df21433f5edcd
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1573143168098 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) ≤ (4684390275213358424915948241070422972898465537937267530866395588958339671783790148029571394851402849241598071418872714721429110863371591068480775945537871744687 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1299155755748139537211563040321920635593197988072706008240508378066219664228825855672679461786345219714289957538171899868471806647286751945890885855520449626112 rfl
  have hInt13 : (4684390275213358424915948241070422972898465537937267530866395588958339671783790148029571394851402849241598071418872714721429110863371591068480775945537871744687 : Int) * 1099511627776 < ((1573143168098 : Int)+1) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1974889277841421701267866052309595789402779521143318194297464224142970009077975089950148126153802761354164821037254098633134806388807966006109114144479550373887 rfl
  have hBridge14 : (rdn q11EdgeS000G032082E2AtanPositive.lo) = N3.frac (1573143168098) 1099511627776 := root129_rdn_cert (1573143168098 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1573143168100 : Int)-1) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) < (4684390275216435143802398120373699591557543570126372523121187347201385990680156211590463365087214950477369411289385549043867321722904839051946960171666023051601 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1407998913208247201316541699934505782242975165490640447423459698565268387923833998515357872868044298601930708726185164713386771504365787115549399298154352869375 rfl
  have hInt17 : (4684390275216435143802398120373699591557543570126372523121187347201385990680156211590463365087214950477369411289385549043867321722904839051946960171666023051601 : Int) * 1099511627776 ≤ (1573143168100 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1866046120381314037162887392697010642753002343725383755114512903643921285382966947107469715072103682466524069849240833788219841531728930836450600701845647130624 rfl
  have hBridge18 : (rup q11EdgeS000G032082E2AtanPositive.hi) = N3.frac (1573143168100) 1099511627776 := root129_rup_cert (1573143168100 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G032082E2AtanValue.lo = N3.frac (786571584049) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G032082E2AtanValue.hi = N3.frac (393285792025) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1573143168098 : Int) * 549755813888 = (786571584049 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G032082E2AtanPositive.lo) = q11EdgeS000G032082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1573143168100 : Int) * 274877906944 = (393285792025 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G032082E2AtanPositive.hi) = q11EdgeS000G032082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G032082E2 : EV := ⟨⟨((-753468441123 : Rat) / 1099511627776), ((-753468440425 : Rat) / 1099511627776)⟩, ⟨((-1967018817945 : Rat) / 2199023255552), ((-1967018814503 : Rat) / 2199023255552)⟩, ⟨((786571584049 : Rat) / 549755813888), ((393285792025 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G032082E2AtU_exact : edge q11EdgeS000G032082E2U q11EdgeS000G032082Y = q11EdgeS000G032082E2 := by
  refine q11Edge082_exact q11EdgeS000G032082E2U q11EdgeS000G032082Y q11EdgeS000G032082E2LogArgument q11EdgeS000G032082E2AtanArgument q11EdgeS000G032082E2LogValue q11EdgeS000G032082E2AtanValue q11EdgeS000G032082E2
    q11EdgeS000G032082E2LogArgument_exact q11EdgeS000G032082E2AtanArgument_exact q11EdgeS000G032082E2LogValue_exact q11EdgeS000G032082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082E2U = N3.frac (965746374122198) (2385667853775625) := rfl
  have hBridge5 : q11EdgeS000G032082Y = N3.frac (217800468750) (3817068566041) := rfl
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
  have hInt17 : 0 < (2385667853775625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2385667853775624 rfl
  have hInt18 : (0 : Int) * 2385667853775625 ≤ (965746374122198 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 965746374122198 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G032082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3817068566041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3817068566040 rfl
  have hInt22 : (0 : Int) * 3817068566041 ≤ (217800468750 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 217800468750 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G032082E2LogValue.lo = N3.frac (-1967018817945) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G032082E2LogValue.hi = N3.frac (-1967018814503) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1967018817945 : Int) * (2199023255552 : Int) = (-1967018817945 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082E2LogValue.lo) = N3.frac (-1967018817945) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1967018814503 : Int) * (2199023255552 : Int) = (-1967018814503 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082E2LogValue.hi) = N3.frac (-1967018814503) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G032082E2AtanValue.lo = N3.frac (786571584049) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G032082E2AtanValue.hi = N3.frac (393285792025) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1967018817945 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4166042073497 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4166042073497) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2385667853775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2623069545237713791221760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (965746374122198 : Int) * (-4166042073497 : Int) * (2623069545237713791221760000 : Int) = (-2011670013460125629587593203 : Int) * 2385667853775625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082E2LogValue.lo) - (1 : Rat))) = N3.frac (-2011670013460125629587593203) (2623069545237713791221760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1049227818095085516488704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (217800468750 : Int) * (786571584049 : Int) * (1049227818095085516488704 : Int) = (85657829855651111484375 : Int) * 3817068566041 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G032082Y * q11EdgeS000G032082E2AtanValue.lo) = N3.frac (85657829855651111484375) (1049227818095085516488704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2623069545237713791221760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1049227818095085516488704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2623069545237713791221760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2011670013460125629587593203 : Int) * 1049227818095085516488704 + (85657829855651111484375 : Int) * 2623069545237713791221760000) * (2623069545237713791221760000 : Int) = (-1797525438820997850876655703 : Int) * 2623069545237713791221760000 * 1049227818095085516488704 := rfl
  have hBridge57 : ((q11EdgeS000G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082E2AtanValue.lo)) = N3.frac (-1797525438820997850876655703) (2623069545237713791221760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1967018814503 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4166042070055 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4166042070055) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2385667853775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (524613909047542758244352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (965746374122198 : Int) * (-4166042070055 : Int) * (524613909047542758244352000 : Int) = (-402334002359615223944658089 : Int) * 2385667853775625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082E2LogValue.hi) - (1 : Rat))) = N3.frac (-402334002359615223944658089) (524613909047542758244352000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (524613909047542758244352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (217800468750 : Int) * (393285792025 : Int) * (524613909047542758244352 : Int) = (42828914927880005859375 : Int) * 3817068566041 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G032082Y * q11EdgeS000G032082E2AtanValue.hi) = N3.frac (42828914927880005859375) (524613909047542758244352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (524613909047542758244352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (524613909047542758244352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (524613909047542758244352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-402334002359615223944658089 : Int) * 524613909047542758244352 + (42828914927880005859375 : Int) * 524613909047542758244352000) * (524613909047542758244352000 : Int) = (-359505087431735218085283089 : Int) * 524613909047542758244352000 * 524613909047542758244352 := rfl
  have hBridge77 : ((q11EdgeS000G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082E2AtanValue.hi)) = N3.frac (-359505087431735218085283089) (524613909047542758244352000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2623069545237713791221760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-753468441123 : Int) * 2623069545237713791221760000 ≤ (-1797525438820997850876655703 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 632689434308368191792873472 rfl
  have hInt80 : (-1797525438820997850876655703 : Int) * 1099511627776 < ((-753468441123 : Int)+1) * 2623069545237713791221760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1990380110929345599428886527 rfl
  have hBridge81 : (rdn ((q11EdgeS000G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082E2AtanValue.lo))) = N3.frac (-753468441123) 1099511627776 := root129_rdn_cert (-753468441123 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (524613909047542758244352000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-753468440425 : Int)-1) * 524613909047542758244352000 < (-359505087431735218085283089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19064224746292086818471935 rfl
  have hInt84 : (-359505087431735218085283089 : Int) * 1099511627776 ≤ (-753468440425 : Int) * 524613909047542758244352000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 505549684301250671425880064 rfl
  have hBridge85 : (rup ((q11EdgeS000G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082E2AtanValue.hi))) = N3.frac (-753468440425) 1099511627776 := root129_rup_cert (-753468440425 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G032082E2.g.lo = N3.frac (-753468441123) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-753468441123 : Int) * 1099511627776 = (-753468441123 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082E2AtanValue.lo))) = q11EdgeS000G032082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G032082E2.g.hi = N3.frac (-753468440425) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-753468440425 : Int) * 1099511627776 = (-753468440425 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082E2AtanValue.hi))) = q11EdgeS000G032082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G032082E2.l.lo = N3.frac (-1967018817945) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1967018817945 : Int) * 2199023255552 = (-1967018817945 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082E2LogValue.lo) = q11EdgeS000G032082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G032082E2.l.hi = N3.frac (-1967018814503) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1967018814503 : Int) * 2199023255552 = (-1967018814503 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082E2LogValue.hi) = q11EdgeS000G032082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G032082E2.a.lo = N3.frac (786571584049) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (786571584049 : Int) * 549755813888 = (786571584049 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G032082E2AtanValue.lo = q11EdgeS000G032082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G032082E2.a.hi = N3.frac (393285792025) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (393285792025 : Int) * 274877906944 = (393285792025 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G032082E2AtanValue.hi = q11EdgeS000G032082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G032082E2_exact : edge (q11EdgeS000G032082X - 2) q11EdgeS000G032082Y = q11EdgeS000G032082E2 := by
  rw [q11EdgeS000G032082E2U_exact]
  exact q11EdgeS000G032082E2AtU_exact

end Li2Lean.P0.Q11Data
end
