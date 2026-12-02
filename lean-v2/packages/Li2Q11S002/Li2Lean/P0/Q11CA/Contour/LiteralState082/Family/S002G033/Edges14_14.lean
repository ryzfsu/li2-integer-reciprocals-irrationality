/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G033.Coordinates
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
def q11EdgeS002G033082E0U : Rat := ((45876616752774401 : Rat) / 19218764272370000)
def q11EdgeS002G033082E0LogArgument : Rat := ((2119195139672838494121831777471301 : Rat) / 369360900156925575545416900000000)
def q11EdgeS002G033082E0AtanArgument : Rat := ((45876616752774401 : Rat) / 3811977832031250)
theorem q11EdgeS002G033082E0U_exact : q11EdgeS002G033082X = q11EdgeS002G033082E0U := by
  have hBridge1 : q11EdgeS002G033082X = N3.frac (45876616752774401) (19218764272370000) := rfl
  have hBridge2 : q11EdgeS002G033082E0U = N3.frac (45876616752774401) (19218764272370000) := rfl
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45876616752774401 : Int) * 19218764272370000 = (45876616752774401 : Int) * 19218764272370000 := rfl
  have hBridge6 : q11EdgeS002G033082X = q11EdgeS002G033082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS002G033082E0LogArgument_exact : q11EdgeS002G033082E0U ^ 2 + q11EdgeS002G033082Y ^ 2 = q11EdgeS002G033082E0LogArgument := by
  have hBridge1 : q11EdgeS002G033082E0U = N3.frac (45876616752774401) (19218764272370000) := rfl
  have hInt2 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45876616752774401 : Int) * (45876616752774401 : Int) * (369360900156925575545416900000000 : Int) = (2104663964680940825283330800908801 : Int) * 19218764272370000 * 19218764272370000 := rfl
  have hBridge6 : (q11EdgeS002G033082E0U * q11EdgeS002G033082E0U) = N3.frac (2104663964680940825283330800908801) (369360900156925575545416900000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082E0U ^ 2) = (q11EdgeS002G033082E0U * q11EdgeS002G033082E0U) := pow_two q11EdgeS002G033082E0U
  have hBridge8 : (q11EdgeS002G033082E0U ^ 2) = N3.frac (2104663964680940825283330800908801) (369360900156925575545416900000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082Y = N3.frac (3049582265625) (15375011417896) := rfl
  have hInt10 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (236390976100432368349066816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3049582265625 : Int) * (3049582265625 : Int) * (236390976100432368349066816 : Int) = (9299951994814508056640625 : Int) * 15375011417896 * 15375011417896 := rfl
  have hBridge14 : (q11EdgeS002G033082Y * q11EdgeS002G033082Y) = N3.frac (9299951994814508056640625) (236390976100432368349066816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G033082Y ^ 2) = (q11EdgeS002G033082Y * q11EdgeS002G033082Y) := pow_two q11EdgeS002G033082Y
  have hBridge16 : (q11EdgeS002G033082Y ^ 2) = N3.frac (9299951994814508056640625) (236390976100432368349066816) := hBridge15.trans hBridge14
  have hInt17 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (236390976100432368349066816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2104663964680940825283330800908801 : Int) * 236390976100432368349066816 + (9299951994814508056640625 : Int) * 369360900156925575545416900000000) * (369360900156925575545416900000000 : Int) = (2119195139672838494121831777471301 : Int) * 369360900156925575545416900000000 * 236390976100432368349066816 := rfl
  have hBridge21 : ((q11EdgeS002G033082E0U ^ 2) + (q11EdgeS002G033082Y ^ 2)) = N3.frac (2119195139672838494121831777471301) (369360900156925575545416900000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G033082E0LogArgument = N3.frac (2119195139672838494121831777471301) (369360900156925575545416900000000) := rfl
  have hInt23 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2119195139672838494121831777471301 : Int) * 369360900156925575545416900000000 = (2119195139672838494121831777471301 : Int) * 369360900156925575545416900000000 := rfl
  have hBridge26 : ((q11EdgeS002G033082E0U ^ 2) + (q11EdgeS002G033082Y ^ 2)) = q11EdgeS002G033082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G033082E0AtanArgument_exact : q11EdgeS002G033082E0U / q11EdgeS002G033082Y = q11EdgeS002G033082E0AtanArgument := by
  have hBridge1 : q11EdgeS002G033082E0U = N3.frac (45876616752774401) (19218764272370000) := rfl
  have hBridge2 : q11EdgeS002G033082Y = N3.frac (3049582265625) (15375011417896) := rfl
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3049582265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45876616752774401 : Int) * 15375011417896 * (3811977832031250 : Int) = (45876616752774401 : Int) * 19218764272370000 * (3049582265625 : Int) := rfl
  have hBridge8 : (q11EdgeS002G033082E0U / q11EdgeS002G033082Y) = N3.frac (45876616752774401) (3811977832031250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G033082E0AtanArgument = N3.frac (45876616752774401) (3811977832031250) := rfl
  have hInt10 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (45876616752774401 : Int) * 3811977832031250 = (45876616752774401 : Int) * 3811977832031250 := rfl
  have hBridge13 : (q11EdgeS002G033082E0U / q11EdgeS002G033082Y) = q11EdgeS002G033082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G033082E0LogK : Int := 3
def q11EdgeS002G033082E0LogDown : Rat := ((788551148959 : Rat) / 1099511627776)
def q11EdgeS002G033082E0LogUp : Rat := ((24642223405 : Rat) / 34359738368)
def q11EdgeS002G033082E0LogY : Rat := ((-310960478817 : Rat) / 1888062776735)
theorem q11EdgeS002G033082E0LogK_exact : logRed q11EdgeS002G033082E0LogArgument = q11EdgeS002G033082E0LogK := by
  have hBridge1 : q11EdgeS002G033082E0LogArgument = N3.frac (2119195139672838494121831777471301) (369360900156925575545416900000000) := rfl
  have hInt2 : (369360900156925575545416900000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (83878752821123144388278749218701 : Int) * 2119195139672838494121831777471301 + (-481251386448383970919972302302488 : Int) * 369360900156925575545416900000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G033082E0LogArgument.num = (2119195139672838494121831777471301 : Int) ∧ q11EdgeS002G033082E0LogArgument.den = (369360900156925575545416900000000 : Nat) := N3.canonical hInt2 (83878752821123144388278749218701) (-481251386448383970919972302302488) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 110 ≤ 2119195139672838494121831777471301 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2119195139672838494121831777471301 : Nat) < 2 ^ (110 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2119195139672838494121831777471301 = 110 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 108 ≤ 369360900156925575545416900000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (369360900156925575545416900000000 : Nat) < 2 ^ (108 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 369360900156925575545416900000000 = 108 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1477443600627702302181667600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2119195139672838494121831777471301 : Int) * 1 * (1477443600627702302181667600000000 : Int) = (2119195139672838494121831777471301 : Int) * 369360900156925575545416900000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G033082E0LogArgument / pow2z (2 : Int)) = N3.frac (2119195139672838494121831777471301) (1477443600627702302181667600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1477443600627702302181667600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1477443600627702302181667599999999 rfl
  have hInt41 : (4 : Int) * 1477443600627702302181667600000000 < (2119195139672838494121831777471301 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 447811016507706273638824932413902 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G033082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (110 : Int) - 108 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G033082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G033082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2119195139672838494121831777471301 : Int) - (Nat.log2 369360900156925575545416900000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G033082E0LogArgument (2) he hBridge42
theorem q11EdgeS002G033082E0LogDown_exact : rdn (q11EdgeS002G033082E0LogArgument / pow2z q11EdgeS002G033082E0LogK) = q11EdgeS002G033082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G033082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G033082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G033082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082E0LogArgument = N3.frac (2119195139672838494121831777471301) (369360900156925575545416900000000) := rfl
  have hInt10 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2954887201255404604363335200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2119195139672838494121831777471301 : Int) * 1 * (2954887201255404604363335200000000 : Int) = (2119195139672838494121831777471301 : Int) * 369360900156925575545416900000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082E0LogArgument / pow2z q11EdgeS002G033082E0LogK) = N3.frac (2119195139672838494121831777471301) (2954887201255404604363335200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2954887201255404604363335200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (788551148959 : Int) * 2954887201255404604363335200000000 ≤ (2119195139672838494121831777471301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2477160787121068653065510834456576 rfl
  have hInt18 : (2119195139672838494121831777471301 : Int) * 1099511627776 < ((788551148959 : Int)+1) * 2954887201255404604363335200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 477726414134335951297824365543423 rfl
  have hBridge19 : (rdn (q11EdgeS002G033082E0LogArgument / pow2z q11EdgeS002G033082E0LogK)) = N3.frac (788551148959) 1099511627776 := root129_rdn_cert (788551148959 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G033082E0LogDown = N3.frac (788551148959) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (788551148959 : Int) * 1099511627776 = (788551148959 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G033082E0LogArgument / pow2z q11EdgeS002G033082E0LogK)) = q11EdgeS002G033082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G033082E0LogUp_exact : rup (q11EdgeS002G033082E0LogArgument / pow2z q11EdgeS002G033082E0LogK) = q11EdgeS002G033082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G033082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G033082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G033082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082E0LogArgument = N3.frac (2119195139672838494121831777471301) (369360900156925575545416900000000) := rfl
  have hInt10 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2954887201255404604363335200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2119195139672838494121831777471301 : Int) * 1 * (2954887201255404604363335200000000 : Int) = (2119195139672838494121831777471301 : Int) * 369360900156925575545416900000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082E0LogArgument / pow2z q11EdgeS002G033082E0LogK) = N3.frac (2119195139672838494121831777471301) (2954887201255404604363335200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2954887201255404604363335200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((788551148960 : Int)-1) * 2954887201255404604363335200000000 < (2119195139672838494121831777471301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2477160787121068653065510834456575 rfl
  have hInt18 : (2119195139672838494121831777471301 : Int) * 1099511627776 ≤ (788551148960 : Int) * 2954887201255404604363335200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 477726414134335951297824365543424 rfl
  have hBridge19 : (rup (q11EdgeS002G033082E0LogArgument / pow2z q11EdgeS002G033082E0LogK)) = N3.frac (788551148960) 1099511627776 := root129_rup_cert (788551148960 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G033082E0LogUp = N3.frac (24642223405) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (788551148960 : Int) * 34359738368 = (24642223405 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G033082E0LogArgument / pow2z q11EdgeS002G033082E0LogK)) = q11EdgeS002G033082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G033082E0LogY_exact : logCoordinate q11EdgeS002G033082E0LogDown = q11EdgeS002G033082E0LogY := by
  have hBridge1 : q11EdgeS002G033082E0LogDown = N3.frac (788551148959) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((788551148959 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-310960478817 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G033082E0LogDown - (1 : Rat)) = N3.frac (-310960478817) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((788551148959 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1888062776735 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G033082E0LogDown + (1 : Rat)) = N3.frac (1888062776735) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1888062776735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1888062776735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-310960478817 : Int) * 1099511627776 * (1888062776735 : Int) = (-310960478817 : Int) * 1099511627776 * (1888062776735 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G033082E0LogDown - (1 : Rat)) / (q11EdgeS002G033082E0LogDown + (1 : Rat))) = N3.frac (-310960478817) (1888062776735) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G033082E0LogDown = ((q11EdgeS002G033082E0LogDown - (1 : Rat)) / (q11EdgeS002G033082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G033082E0LogDown = N3.frac (-310960478817) (1888062776735) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G033082E0LogY = N3.frac (-310960478817) (1888062776735) := rfl
  have hInt23 : (1888062776735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1888062776735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-310960478817 : Int) * 1888062776735 = (-310960478817 : Int) * 1888062776735 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G033082E0LogDown = q11EdgeS002G033082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G033082E0LogH0 : Rat := ((44733078089501221119265135556880787845540081539050781071438244576487383980986303237398912987496814605411675208940446861959068 : Rat) / 44325641232674157317387689492769262782828710503462583255085303580718681196361515463716986802364899612066894897787019267578125)
def q11EdgeS002G033082E0LogH1 : Rat := ((12640701467968974549349618162641979259346597183255623896443379776431812738034499246277114601403886061 : Rat) / 37302970890552668421479346919475516377304683049315734890502116684763513657035378656742797013277734375)
def q11EdgeS002G033082E0LogH2 : Rat := ((711428748154945610398971216346741436585949690380411895773222032298884880608 : Rat) / 3488103044659101768122580434855654612298029514469461999162549063130789578125)
def q11EdgeS002G033082E0LogH3 : Rat := ((142798867949710866955247883442157828190908671941047 : Rat) / 978490122343698038902213310056616112245029262898125)
def q11EdgeS002G033082E0LogH4 : Rat := ((40082859312289944181337876 : Rat) / 352913323840335567268762275)
def q11EdgeS002G033082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G033082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G033082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G033082E0LogP1 : Rat := ((96696419386097905719489 : Rat) / 3564781048892278457260225)
def q11EdgeS002G033082E0LogP2 : Rat := ((9350197522092130882020002420757416658754421121 : Rat) / 12707663926541532972756017013722287172013367050625)
def q11EdgeS002G033082E0LogP3 : Rat := ((904130620939074125713972935964843717515554129684180557696411202927169 : Rat) / 45300039541027295689903642011112397562312071616486519469643494326373890625)
def q11EdgeS002G033082E0LogP4 : Rat := ((87426193702137824373534690077421780816947647850698556735374802655196936852954018463810896641 : Rat) / 161484722469924971521555614370023880421232394152881969222952886081227331848638002843042411312890625)
def q11EdgeS002G033082E0LogP5 : Rat := ((8453799891552150554793515595198641362008670061542392072816385786092340115387839226038223287967567878770475318336449 : Rat) / 575657678346417627498541421984016399776996240304708873442666280269073781770928772256064763667076618338531102568662587890625)
def q11EdgeS002G033082E0LogP6 : Rat := ((817452179719675743897324800099691542780376272695428307643326411949717424248670097254122433999330120326035987386091597268732560353918354561 : Rat) / 2052093582418636482344868460221288057720519597196983954231702960554773970886731296297066649807879526594388162432459960872753543517603981699462890625)
theorem q11EdgeS002G033082E0LogH6_exact : hsum (q11EdgeS002G033082E0LogY ^ 2) 6 0 = q11EdgeS002G033082E0LogH6 := by
  have hBridge1 : q11EdgeS002G033082E0LogY = N3.frac (-310960478817) (1888062776735) := rfl
  have hInt2 : (1888062776735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888062776735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3564781048892278457260225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310960478817 : Int) * (-310960478817 : Int) * (3564781048892278457260225 : Int) = (96696419386097905719489 : Int) * 1888062776735 * 1888062776735 := rfl
  have hBridge6 : (q11EdgeS002G033082E0LogY * q11EdgeS002G033082E0LogY) = N3.frac (96696419386097905719489) (3564781048892278457260225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082E0LogY ^ 2) = (q11EdgeS002G033082E0LogY * q11EdgeS002G033082E0LogY) := pow_two q11EdgeS002G033082E0LogY
  have hBridge8 : (q11EdgeS002G033082E0LogY ^ 2) = N3.frac (96696419386097905719489) (3564781048892278457260225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G033082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G033082E0LogH5_exact : hsum (q11EdgeS002G033082E0LogY ^ 2) 5 1 = q11EdgeS002G033082E0LogH5 := by
  have hBridge1 : q11EdgeS002G033082E0LogY = N3.frac (-310960478817) (1888062776735) := rfl
  have hInt2 : (1888062776735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888062776735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3564781048892278457260225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310960478817 : Int) * (-310960478817 : Int) * (3564781048892278457260225 : Int) = (96696419386097905719489 : Int) * 1888062776735 * 1888062776735 := rfl
  have hBridge6 : (q11EdgeS002G033082E0LogY * q11EdgeS002G033082E0LogY) = N3.frac (96696419386097905719489) (3564781048892278457260225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082E0LogY ^ 2) = (q11EdgeS002G033082E0LogY * q11EdgeS002G033082E0LogY) := pow_two q11EdgeS002G033082E0LogY
  have hBridge8 : (q11EdgeS002G033082E0LogY ^ 2) = N3.frac (96696419386097905719489) (3564781048892278457260225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3564781048892278457260225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96696419386097905719489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3564781048892278457260225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G033082E0LogY ^ 2) * q11EdgeS002G033082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G033082E0LogY ^ 2) * q11EdgeS002G033082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G033082E0LogY ^ 2) * q11EdgeS002G033082E0LogH6)) = q11EdgeS002G033082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082E0LogY ^ 2) 5 0 q11EdgeS002G033082E0LogH6 q11EdgeS002G033082E0LogH5 q11EdgeS002G033082E0LogH6_exact hBridge32
theorem q11EdgeS002G033082E0LogH4_exact : hsum (q11EdgeS002G033082E0LogY ^ 2) 4 2 = q11EdgeS002G033082E0LogH4 := by
  have hBridge1 : q11EdgeS002G033082E0LogY = N3.frac (-310960478817) (1888062776735) := rfl
  have hInt2 : (1888062776735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888062776735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3564781048892278457260225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310960478817 : Int) * (-310960478817 : Int) * (3564781048892278457260225 : Int) = (96696419386097905719489 : Int) * 1888062776735 * 1888062776735 := rfl
  have hBridge6 : (q11EdgeS002G033082E0LogY * q11EdgeS002G033082E0LogY) = N3.frac (96696419386097905719489) (3564781048892278457260225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082E0LogY ^ 2) = (q11EdgeS002G033082E0LogY * q11EdgeS002G033082E0LogY) := pow_two q11EdgeS002G033082E0LogY
  have hBridge8 : (q11EdgeS002G033082E0LogY ^ 2) = N3.frac (96696419386097905719489) (3564781048892278457260225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082E0LogH4 = N3.frac (40082859312289944181337876) (352913323840335567268762275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3564781048892278457260225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39212591537815063029862475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96696419386097905719489 : Int) * (1 : Int) * (39212591537815063029862475 : Int) = (96696419386097905719489 : Int) * 3564781048892278457260225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G033082E0LogY ^ 2) * q11EdgeS002G033082E0LogH5) = N3.frac (96696419386097905719489) (39212591537815063029862475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39212591537815063029862475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (352913323840335567268762275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39212591537815063029862475 + (96696419386097905719489 : Int) * 9) * (352913323840335567268762275 : Int) = (40082859312289944181337876 : Int) * 9 * 39212591537815063029862475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G033082E0LogY ^ 2) * q11EdgeS002G033082E0LogH5)) = N3.frac (40082859312289944181337876) (352913323840335567268762275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (352913323840335567268762275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (352913323840335567268762275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40082859312289944181337876 : Int) * 352913323840335567268762275 = (40082859312289944181337876 : Int) * 352913323840335567268762275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G033082E0LogY ^ 2) * q11EdgeS002G033082E0LogH5)) = q11EdgeS002G033082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082E0LogY ^ 2) 4 1 q11EdgeS002G033082E0LogH5 q11EdgeS002G033082E0LogH4 q11EdgeS002G033082E0LogH5_exact hBridge32
theorem q11EdgeS002G033082E0LogH3_exact : hsum (q11EdgeS002G033082E0LogY ^ 2) 3 3 = q11EdgeS002G033082E0LogH3 := by
  have hBridge1 : q11EdgeS002G033082E0LogY = N3.frac (-310960478817) (1888062776735) := rfl
  have hInt2 : (1888062776735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888062776735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3564781048892278457260225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310960478817 : Int) * (-310960478817 : Int) * (3564781048892278457260225 : Int) = (96696419386097905719489 : Int) * 1888062776735 * 1888062776735 := rfl
  have hBridge6 : (q11EdgeS002G033082E0LogY * q11EdgeS002G033082E0LogY) = N3.frac (96696419386097905719489) (3564781048892278457260225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082E0LogY ^ 2) = (q11EdgeS002G033082E0LogY * q11EdgeS002G033082E0LogY) := pow_two q11EdgeS002G033082E0LogY
  have hBridge8 : (q11EdgeS002G033082E0LogY ^ 2) = N3.frac (96696419386097905719489) (3564781048892278457260225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082E0LogH3 = N3.frac (142798867949710866955247883442157828190908671941047) (978490122343698038902213310056616112245029262898125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082E0LogH4 = N3.frac (40082859312289944181337876) (352913323840335567268762275) := rfl
  have hInt19 : (3564781048892278457260225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (352913323840335567268762275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (139784303191956862700316187150945158892147037556875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96696419386097905719489 : Int) * (40082859312289944181337876 : Int) * (139784303191956862700316187150945158892147037556875 : Int) = (430652108250572036418813755887524185537376340596 : Int) * 3564781048892278457260225 * 352913323840335567268762275 := rfl
  have hBridge23 : ((q11EdgeS002G033082E0LogY ^ 2) * q11EdgeS002G033082E0LogH4) = N3.frac (430652108250572036418813755887524185537376340596) (139784303191956862700316187150945158892147037556875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (139784303191956862700316187150945158892147037556875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (978490122343698038902213310056616112245029262898125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 139784303191956862700316187150945158892147037556875 + (430652108250572036418813755887524185537376340596 : Int) * 7) * (978490122343698038902213310056616112245029262898125 : Int) = (142798867949710866955247883442157828190908671941047 : Int) * 7 * 139784303191956862700316187150945158892147037556875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G033082E0LogY ^ 2) * q11EdgeS002G033082E0LogH4)) = N3.frac (142798867949710866955247883442157828190908671941047) (978490122343698038902213310056616112245029262898125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (978490122343698038902213310056616112245029262898125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (978490122343698038902213310056616112245029262898125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (142798867949710866955247883442157828190908671941047 : Int) * 978490122343698038902213310056616112245029262898125 = (142798867949710866955247883442157828190908671941047 : Int) * 978490122343698038902213310056616112245029262898125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G033082E0LogY ^ 2) * q11EdgeS002G033082E0LogH4)) = q11EdgeS002G033082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082E0LogY ^ 2) 3 2 q11EdgeS002G033082E0LogH4 q11EdgeS002G033082E0LogH3 q11EdgeS002G033082E0LogH4_exact hBridge32
theorem q11EdgeS002G033082E0LogH2_exact : hsum (q11EdgeS002G033082E0LogY ^ 2) 2 4 = q11EdgeS002G033082E0LogH2 := by
  have hBridge1 : q11EdgeS002G033082E0LogY = N3.frac (-310960478817) (1888062776735) := rfl
  have hInt2 : (1888062776735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888062776735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3564781048892278457260225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310960478817 : Int) * (-310960478817 : Int) * (3564781048892278457260225 : Int) = (96696419386097905719489 : Int) * 1888062776735 * 1888062776735 := rfl
  have hBridge6 : (q11EdgeS002G033082E0LogY * q11EdgeS002G033082E0LogY) = N3.frac (96696419386097905719489) (3564781048892278457260225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082E0LogY ^ 2) = (q11EdgeS002G033082E0LogY * q11EdgeS002G033082E0LogY) := pow_two q11EdgeS002G033082E0LogY
  have hBridge8 : (q11EdgeS002G033082E0LogY ^ 2) = N3.frac (96696419386097905719489) (3564781048892278457260225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082E0LogH2 = N3.frac (711428748154945610398971216346741436585949690380411895773222032298884880608) (3488103044659101768122580434855654612298029514469461999162549063130789578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082E0LogH3 = N3.frac (142798867949710866955247883442157828190908671941047) (978490122343698038902213310056616112245029262898125) := rfl
  have hInt19 : (3564781048892278457260225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (978490122343698038902213310056616112245029262898125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3488103044659101768122580434855654612298029514469461999162549063130789578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96696419386097905719489 : Int) * (142798867949710866955247883442157828190908671941047 : Int) * (3488103044659101768122580434855654612298029514469461999162549063130789578125 : Int) = (13808139223125256774455129375610514126343787486519495940712219672726964983 : Int) * 3564781048892278457260225 * 978490122343698038902213310056616112245029262898125 := rfl
  have hBridge23 : ((q11EdgeS002G033082E0LogY ^ 2) * q11EdgeS002G033082E0LogH3) = N3.frac (13808139223125256774455129375610514126343787486519495940712219672726964983) (3488103044659101768122580434855654612298029514469461999162549063130789578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3488103044659101768122580434855654612298029514469461999162549063130789578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3488103044659101768122580434855654612298029514469461999162549063130789578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3488103044659101768122580434855654612298029514469461999162549063130789578125 + (13808139223125256774455129375610514126343787486519495940712219672726964983 : Int) * 5) * (3488103044659101768122580434855654612298029514469461999162549063130789578125 : Int) = (711428748154945610398971216346741436585949690380411895773222032298884880608 : Int) * 5 * 3488103044659101768122580434855654612298029514469461999162549063130789578125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G033082E0LogY ^ 2) * q11EdgeS002G033082E0LogH3)) = N3.frac (711428748154945610398971216346741436585949690380411895773222032298884880608) (3488103044659101768122580434855654612298029514469461999162549063130789578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3488103044659101768122580434855654612298029514469461999162549063130789578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3488103044659101768122580434855654612298029514469461999162549063130789578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (711428748154945610398971216346741436585949690380411895773222032298884880608 : Int) * 3488103044659101768122580434855654612298029514469461999162549063130789578125 = (711428748154945610398971216346741436585949690380411895773222032298884880608 : Int) * 3488103044659101768122580434855654612298029514469461999162549063130789578125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G033082E0LogY ^ 2) * q11EdgeS002G033082E0LogH3)) = q11EdgeS002G033082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082E0LogY ^ 2) 2 3 q11EdgeS002G033082E0LogH3 q11EdgeS002G033082E0LogH2 q11EdgeS002G033082E0LogH3_exact hBridge32
theorem q11EdgeS002G033082E0LogH1_exact : hsum (q11EdgeS002G033082E0LogY ^ 2) 1 5 = q11EdgeS002G033082E0LogH1 := by
  have hBridge1 : q11EdgeS002G033082E0LogY = N3.frac (-310960478817) (1888062776735) := rfl
  have hInt2 : (1888062776735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888062776735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3564781048892278457260225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310960478817 : Int) * (-310960478817 : Int) * (3564781048892278457260225 : Int) = (96696419386097905719489 : Int) * 1888062776735 * 1888062776735 := rfl
  have hBridge6 : (q11EdgeS002G033082E0LogY * q11EdgeS002G033082E0LogY) = N3.frac (96696419386097905719489) (3564781048892278457260225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082E0LogY ^ 2) = (q11EdgeS002G033082E0LogY * q11EdgeS002G033082E0LogY) := pow_two q11EdgeS002G033082E0LogY
  have hBridge8 : (q11EdgeS002G033082E0LogY ^ 2) = N3.frac (96696419386097905719489) (3564781048892278457260225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082E0LogH1 = N3.frac (12640701467968974549349618162641979259346597183255623896443379776431812738034499246277114601403886061) (37302970890552668421479346919475516377304683049315734890502116684763513657035378656742797013277734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082E0LogH2 = N3.frac (711428748154945610398971216346741436585949690380411895773222032298884880608) (3488103044659101768122580434855654612298029514469461999162549063130789578125) := rfl
  have hInt19 : (3564781048892278457260225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3488103044659101768122580434855654612298029514469461999162549063130789578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12434323630184222807159782306491838792434894349771911630167372228254504552345126218914265671092578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96696419386097905719489 : Int) * (711428748154945610398971216346741436585949690380411895773222032298884880608 : Int) * (12434323630184222807159782306491838792434894349771911630167372228254504552345126218914265671092578125 : Int) = (68792612594917247396611952050046822303900944494570755425335849392436061896457675787616310103769312 : Int) * 3564781048892278457260225 * 3488103044659101768122580434855654612298029514469461999162549063130789578125 := rfl
  have hBridge23 : ((q11EdgeS002G033082E0LogY ^ 2) * q11EdgeS002G033082E0LogH2) = N3.frac (68792612594917247396611952050046822303900944494570755425335849392436061896457675787616310103769312) (12434323630184222807159782306491838792434894349771911630167372228254504552345126218914265671092578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12434323630184222807159782306491838792434894349771911630167372228254504552345126218914265671092578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37302970890552668421479346919475516377304683049315734890502116684763513657035378656742797013277734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12434323630184222807159782306491838792434894349771911630167372228254504552345126218914265671092578125 + (68792612594917247396611952050046822303900944494570755425335849392436061896457675787616310103769312 : Int) * 3) * (37302970890552668421479346919475516377304683049315734890502116684763513657035378656742797013277734375 : Int) = (12640701467968974549349618162641979259346597183255623896443379776431812738034499246277114601403886061 : Int) * 3 * 12434323630184222807159782306491838792434894349771911630167372228254504552345126218914265671092578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G033082E0LogY ^ 2) * q11EdgeS002G033082E0LogH2)) = N3.frac (12640701467968974549349618162641979259346597183255623896443379776431812738034499246277114601403886061) (37302970890552668421479346919475516377304683049315734890502116684763513657035378656742797013277734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37302970890552668421479346919475516377304683049315734890502116684763513657035378656742797013277734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37302970890552668421479346919475516377304683049315734890502116684763513657035378656742797013277734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12640701467968974549349618162641979259346597183255623896443379776431812738034499246277114601403886061 : Int) * 37302970890552668421479346919475516377304683049315734890502116684763513657035378656742797013277734375 = (12640701467968974549349618162641979259346597183255623896443379776431812738034499246277114601403886061 : Int) * 37302970890552668421479346919475516377304683049315734890502116684763513657035378656742797013277734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G033082E0LogY ^ 2) * q11EdgeS002G033082E0LogH2)) = q11EdgeS002G033082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082E0LogY ^ 2) 1 4 q11EdgeS002G033082E0LogH2 q11EdgeS002G033082E0LogH1 q11EdgeS002G033082E0LogH2_exact hBridge32
theorem q11EdgeS002G033082E0LogH0_exact : hsum (q11EdgeS002G033082E0LogY ^ 2) 0 6 = q11EdgeS002G033082E0LogH0 := by
  have hBridge1 : q11EdgeS002G033082E0LogY = N3.frac (-310960478817) (1888062776735) := rfl
  have hInt2 : (1888062776735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888062776735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3564781048892278457260225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310960478817 : Int) * (-310960478817 : Int) * (3564781048892278457260225 : Int) = (96696419386097905719489 : Int) * 1888062776735 * 1888062776735 := rfl
  have hBridge6 : (q11EdgeS002G033082E0LogY * q11EdgeS002G033082E0LogY) = N3.frac (96696419386097905719489) (3564781048892278457260225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082E0LogY ^ 2) = (q11EdgeS002G033082E0LogY * q11EdgeS002G033082E0LogY) := pow_two q11EdgeS002G033082E0LogY
  have hBridge8 : (q11EdgeS002G033082E0LogY ^ 2) = N3.frac (96696419386097905719489) (3564781048892278457260225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082E0LogH0 = N3.frac (44733078089501221119265135556880787845540081539050781071438244576487383980986303237398912987496814605411675208940446861959068) (44325641232674157317387689492769262782828710503462583255085303580718681196361515463716986802364899612066894897787019267578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082E0LogH1 = N3.frac (12640701467968974549349618162641979259346597183255623896443379776431812738034499246277114601403886061) (37302970890552668421479346919475516377304683049315734890502116684763513657035378656742797013277734375) := rfl
  have hInt19 : (3564781048892278457260225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37302970890552668421479346919475516377304683049315734890502116684763513657035378656742797013277734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44325641232674157317387689492769262782828710503462583255085303580718681196361515463716986802364899612066894897787019267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96696419386097905719489 : Int) * (12640701467968974549349618162641979259346597183255623896443379776431812738034499246277114601403886061 : Int) * (44325641232674157317387689492769262782828710503462583255085303580718681196361515463716986802364899612066894897787019267578125 : Int) = (407436856827063801877446064111525062711371035588197816352940995768702784624787773681926185131914993344780311153427594380943 : Int) * 3564781048892278457260225 * 37302970890552668421479346919475516377304683049315734890502116684763513657035378656742797013277734375 := rfl
  have hBridge23 : ((q11EdgeS002G033082E0LogY ^ 2) * q11EdgeS002G033082E0LogH1) = N3.frac (407436856827063801877446064111525062711371035588197816352940995768702784624787773681926185131914993344780311153427594380943) (44325641232674157317387689492769262782828710503462583255085303580718681196361515463716986802364899612066894897787019267578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44325641232674157317387689492769262782828710503462583255085303580718681196361515463716986802364899612066894897787019267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (44325641232674157317387689492769262782828710503462583255085303580718681196361515463716986802364899612066894897787019267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44325641232674157317387689492769262782828710503462583255085303580718681196361515463716986802364899612066894897787019267578125 + (407436856827063801877446064111525062711371035588197816352940995768702784624787773681926185131914993344780311153427594380943 : Int) * 1) * (44325641232674157317387689492769262782828710503462583255085303580718681196361515463716986802364899612066894897787019267578125 : Int) = (44733078089501221119265135556880787845540081539050781071438244576487383980986303237398912987496814605411675208940446861959068 : Int) * 1 * 44325641232674157317387689492769262782828710503462583255085303580718681196361515463716986802364899612066894897787019267578125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G033082E0LogY ^ 2) * q11EdgeS002G033082E0LogH1)) = N3.frac (44733078089501221119265135556880787845540081539050781071438244576487383980986303237398912987496814605411675208940446861959068) (44325641232674157317387689492769262782828710503462583255085303580718681196361515463716986802364899612066894897787019267578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44325641232674157317387689492769262782828710503462583255085303580718681196361515463716986802364899612066894897787019267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44325641232674157317387689492769262782828710503462583255085303580718681196361515463716986802364899612066894897787019267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44733078089501221119265135556880787845540081539050781071438244576487383980986303237398912987496814605411675208940446861959068 : Int) * 44325641232674157317387689492769262782828710503462583255085303580718681196361515463716986802364899612066894897787019267578125 = (44733078089501221119265135556880787845540081539050781071438244576487383980986303237398912987496814605411675208940446861959068 : Int) * 44325641232674157317387689492769262782828710503462583255085303580718681196361515463716986802364899612066894897787019267578125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G033082E0LogY ^ 2) * q11EdgeS002G033082E0LogH1)) = q11EdgeS002G033082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082E0LogY ^ 2) 0 5 q11EdgeS002G033082E0LogH1 q11EdgeS002G033082E0LogH0 q11EdgeS002G033082E0LogH1_exact hBridge32
theorem q11EdgeS002G033082E0LogP0_exact : (q11EdgeS002G033082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G033082E0LogP0 := by
  have hBridge1 : q11EdgeS002G033082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G033082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G033082E0LogP1_exact : (q11EdgeS002G033082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G033082E0LogP1 := by
  have hBridge1 : q11EdgeS002G033082E0LogP1 = N3.frac (96696419386097905719489) (3564781048892278457260225) := rfl
  have hBridge2 : q11EdgeS002G033082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G033082E0LogY = N3.frac (-310960478817) (1888062776735) := rfl
  have hInt4 : (1888062776735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888062776735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3564781048892278457260225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-310960478817 : Int) * (-310960478817 : Int) * (3564781048892278457260225 : Int) = (96696419386097905719489 : Int) * 1888062776735 * 1888062776735 := rfl
  have hBridge8 : (q11EdgeS002G033082E0LogY * q11EdgeS002G033082E0LogY) = N3.frac (96696419386097905719489) (3564781048892278457260225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082E0LogY ^ 2) = (q11EdgeS002G033082E0LogY * q11EdgeS002G033082E0LogY) := pow_two q11EdgeS002G033082E0LogY
  have hBridge10 : (q11EdgeS002G033082E0LogY ^ 2) = N3.frac (96696419386097905719489) (3564781048892278457260225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3564781048892278457260225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3564781048892278457260225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (96696419386097905719489 : Int) * (3564781048892278457260225 : Int) = (96696419386097905719489 : Int) * 1 * 3564781048892278457260225 := rfl
  have hBridge15 : (q11EdgeS002G033082E0LogP0 * (q11EdgeS002G033082E0LogY ^ 2)) = N3.frac (96696419386097905719489) (3564781048892278457260225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3564781048892278457260225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3564781048892278457260225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (96696419386097905719489 : Int) * 3564781048892278457260225 = (96696419386097905719489 : Int) * 3564781048892278457260225 := rfl
  have hBridge19 : (q11EdgeS002G033082E0LogP0 * (q11EdgeS002G033082E0LogY ^ 2)) = q11EdgeS002G033082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082E0LogY ^ 2) 0 q11EdgeS002G033082E0LogP0 q11EdgeS002G033082E0LogP1 q11EdgeS002G033082E0LogP0_exact hBridge19
theorem q11EdgeS002G033082E0LogP2_exact : (q11EdgeS002G033082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G033082E0LogP2 := by
  have hBridge1 : q11EdgeS002G033082E0LogP2 = N3.frac (9350197522092130882020002420757416658754421121) (12707663926541532972756017013722287172013367050625) := rfl
  have hBridge2 : q11EdgeS002G033082E0LogP1 = N3.frac (96696419386097905719489) (3564781048892278457260225) := rfl
  have hBridge3 : q11EdgeS002G033082E0LogY = N3.frac (-310960478817) (1888062776735) := rfl
  have hInt4 : (1888062776735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888062776735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3564781048892278457260225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-310960478817 : Int) * (-310960478817 : Int) * (3564781048892278457260225 : Int) = (96696419386097905719489 : Int) * 1888062776735 * 1888062776735 := rfl
  have hBridge8 : (q11EdgeS002G033082E0LogY * q11EdgeS002G033082E0LogY) = N3.frac (96696419386097905719489) (3564781048892278457260225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082E0LogY ^ 2) = (q11EdgeS002G033082E0LogY * q11EdgeS002G033082E0LogY) := pow_two q11EdgeS002G033082E0LogY
  have hBridge10 : (q11EdgeS002G033082E0LogY ^ 2) = N3.frac (96696419386097905719489) (3564781048892278457260225) := hBridge9.trans hBridge8
  have hInt11 : (3564781048892278457260225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3564781048892278457260225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12707663926541532972756017013722287172013367050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (96696419386097905719489 : Int) * (96696419386097905719489 : Int) * (12707663926541532972756017013722287172013367050625 : Int) = (9350197522092130882020002420757416658754421121 : Int) * 3564781048892278457260225 * 3564781048892278457260225 := rfl
  have hBridge15 : (q11EdgeS002G033082E0LogP1 * (q11EdgeS002G033082E0LogY ^ 2)) = N3.frac (9350197522092130882020002420757416658754421121) (12707663926541532972756017013722287172013367050625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12707663926541532972756017013722287172013367050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12707663926541532972756017013722287172013367050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9350197522092130882020002420757416658754421121 : Int) * 12707663926541532972756017013722287172013367050625 = (9350197522092130882020002420757416658754421121 : Int) * 12707663926541532972756017013722287172013367050625 := rfl
  have hBridge19 : (q11EdgeS002G033082E0LogP1 * (q11EdgeS002G033082E0LogY ^ 2)) = q11EdgeS002G033082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082E0LogY ^ 2) 1 q11EdgeS002G033082E0LogP1 q11EdgeS002G033082E0LogP2 q11EdgeS002G033082E0LogP1_exact hBridge19
theorem q11EdgeS002G033082E0LogP3_exact : (q11EdgeS002G033082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G033082E0LogP3 := by
  have hBridge1 : q11EdgeS002G033082E0LogP3 = N3.frac (904130620939074125713972935964843717515554129684180557696411202927169) (45300039541027295689903642011112397562312071616486519469643494326373890625) := rfl
  have hBridge2 : q11EdgeS002G033082E0LogP2 = N3.frac (9350197522092130882020002420757416658754421121) (12707663926541532972756017013722287172013367050625) := rfl
  have hBridge3 : q11EdgeS002G033082E0LogY = N3.frac (-310960478817) (1888062776735) := rfl
  have hInt4 : (1888062776735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888062776735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3564781048892278457260225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-310960478817 : Int) * (-310960478817 : Int) * (3564781048892278457260225 : Int) = (96696419386097905719489 : Int) * 1888062776735 * 1888062776735 := rfl
  have hBridge8 : (q11EdgeS002G033082E0LogY * q11EdgeS002G033082E0LogY) = N3.frac (96696419386097905719489) (3564781048892278457260225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082E0LogY ^ 2) = (q11EdgeS002G033082E0LogY * q11EdgeS002G033082E0LogY) := pow_two q11EdgeS002G033082E0LogY
  have hBridge10 : (q11EdgeS002G033082E0LogY ^ 2) = N3.frac (96696419386097905719489) (3564781048892278457260225) := hBridge9.trans hBridge8
  have hInt11 : (12707663926541532972756017013722287172013367050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3564781048892278457260225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45300039541027295689903642011112397562312071616486519469643494326373890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9350197522092130882020002420757416658754421121 : Int) * (96696419386097905719489 : Int) * (45300039541027295689903642011112397562312071616486519469643494326373890625 : Int) = (904130620939074125713972935964843717515554129684180557696411202927169 : Int) * 12707663926541532972756017013722287172013367050625 * 3564781048892278457260225 := rfl
  have hBridge15 : (q11EdgeS002G033082E0LogP2 * (q11EdgeS002G033082E0LogY ^ 2)) = N3.frac (904130620939074125713972935964843717515554129684180557696411202927169) (45300039541027295689903642011112397562312071616486519469643494326373890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45300039541027295689903642011112397562312071616486519469643494326373890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45300039541027295689903642011112397562312071616486519469643494326373890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (904130620939074125713972935964843717515554129684180557696411202927169 : Int) * 45300039541027295689903642011112397562312071616486519469643494326373890625 = (904130620939074125713972935964843717515554129684180557696411202927169 : Int) * 45300039541027295689903642011112397562312071616486519469643494326373890625 := rfl
  have hBridge19 : (q11EdgeS002G033082E0LogP2 * (q11EdgeS002G033082E0LogY ^ 2)) = q11EdgeS002G033082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082E0LogY ^ 2) 2 q11EdgeS002G033082E0LogP2 q11EdgeS002G033082E0LogP3 q11EdgeS002G033082E0LogP2_exact hBridge19
theorem q11EdgeS002G033082E0LogP4_exact : (q11EdgeS002G033082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G033082E0LogP4 := by
  have hBridge1 : q11EdgeS002G033082E0LogP4 = N3.frac (87426193702137824373534690077421780816947647850698556735374802655196936852954018463810896641) (161484722469924971521555614370023880421232394152881969222952886081227331848638002843042411312890625) := rfl
  have hBridge2 : q11EdgeS002G033082E0LogP3 = N3.frac (904130620939074125713972935964843717515554129684180557696411202927169) (45300039541027295689903642011112397562312071616486519469643494326373890625) := rfl
  have hBridge3 : q11EdgeS002G033082E0LogY = N3.frac (-310960478817) (1888062776735) := rfl
  have hInt4 : (1888062776735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888062776735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3564781048892278457260225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-310960478817 : Int) * (-310960478817 : Int) * (3564781048892278457260225 : Int) = (96696419386097905719489 : Int) * 1888062776735 * 1888062776735 := rfl
  have hBridge8 : (q11EdgeS002G033082E0LogY * q11EdgeS002G033082E0LogY) = N3.frac (96696419386097905719489) (3564781048892278457260225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082E0LogY ^ 2) = (q11EdgeS002G033082E0LogY * q11EdgeS002G033082E0LogY) := pow_two q11EdgeS002G033082E0LogY
  have hBridge10 : (q11EdgeS002G033082E0LogY ^ 2) = N3.frac (96696419386097905719489) (3564781048892278457260225) := hBridge9.trans hBridge8
  have hInt11 : (45300039541027295689903642011112397562312071616486519469643494326373890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3564781048892278457260225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (161484722469924971521555614370023880421232394152881969222952886081227331848638002843042411312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (904130620939074125713972935964843717515554129684180557696411202927169 : Int) * (96696419386097905719489 : Int) * (161484722469924971521555614370023880421232394152881969222952886081227331848638002843042411312890625 : Int) = (87426193702137824373534690077421780816947647850698556735374802655196936852954018463810896641 : Int) * 45300039541027295689903642011112397562312071616486519469643494326373890625 * 3564781048892278457260225 := rfl
  have hBridge15 : (q11EdgeS002G033082E0LogP3 * (q11EdgeS002G033082E0LogY ^ 2)) = N3.frac (87426193702137824373534690077421780816947647850698556735374802655196936852954018463810896641) (161484722469924971521555614370023880421232394152881969222952886081227331848638002843042411312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (161484722469924971521555614370023880421232394152881969222952886081227331848638002843042411312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (161484722469924971521555614370023880421232394152881969222952886081227331848638002843042411312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (87426193702137824373534690077421780816947647850698556735374802655196936852954018463810896641 : Int) * 161484722469924971521555614370023880421232394152881969222952886081227331848638002843042411312890625 = (87426193702137824373534690077421780816947647850698556735374802655196936852954018463810896641 : Int) * 161484722469924971521555614370023880421232394152881969222952886081227331848638002843042411312890625 := rfl
  have hBridge19 : (q11EdgeS002G033082E0LogP3 * (q11EdgeS002G033082E0LogY ^ 2)) = q11EdgeS002G033082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082E0LogY ^ 2) 3 q11EdgeS002G033082E0LogP3 q11EdgeS002G033082E0LogP4 q11EdgeS002G033082E0LogP3_exact hBridge19
theorem q11EdgeS002G033082E0LogP5_exact : (q11EdgeS002G033082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G033082E0LogP5 := by
  have hBridge1 : q11EdgeS002G033082E0LogP5 = N3.frac (8453799891552150554793515595198641362008670061542392072816385786092340115387839226038223287967567878770475318336449) (575657678346417627498541421984016399776996240304708873442666280269073781770928772256064763667076618338531102568662587890625) := rfl
  have hBridge2 : q11EdgeS002G033082E0LogP4 = N3.frac (87426193702137824373534690077421780816947647850698556735374802655196936852954018463810896641) (161484722469924971521555614370023880421232394152881969222952886081227331848638002843042411312890625) := rfl
  have hBridge3 : q11EdgeS002G033082E0LogY = N3.frac (-310960478817) (1888062776735) := rfl
  have hInt4 : (1888062776735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888062776735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3564781048892278457260225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-310960478817 : Int) * (-310960478817 : Int) * (3564781048892278457260225 : Int) = (96696419386097905719489 : Int) * 1888062776735 * 1888062776735 := rfl
  have hBridge8 : (q11EdgeS002G033082E0LogY * q11EdgeS002G033082E0LogY) = N3.frac (96696419386097905719489) (3564781048892278457260225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082E0LogY ^ 2) = (q11EdgeS002G033082E0LogY * q11EdgeS002G033082E0LogY) := pow_two q11EdgeS002G033082E0LogY
  have hBridge10 : (q11EdgeS002G033082E0LogY ^ 2) = N3.frac (96696419386097905719489) (3564781048892278457260225) := hBridge9.trans hBridge8
  have hInt11 : (161484722469924971521555614370023880421232394152881969222952886081227331848638002843042411312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3564781048892278457260225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (575657678346417627498541421984016399776996240304708873442666280269073781770928772256064763667076618338531102568662587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (87426193702137824373534690077421780816947647850698556735374802655196936852954018463810896641 : Int) * (96696419386097905719489 : Int) * (575657678346417627498541421984016399776996240304708873442666280269073781770928772256064763667076618338531102568662587890625 : Int) = (8453799891552150554793515595198641362008670061542392072816385786092340115387839226038223287967567878770475318336449 : Int) * 161484722469924971521555614370023880421232394152881969222952886081227331848638002843042411312890625 * 3564781048892278457260225 := rfl
  have hBridge15 : (q11EdgeS002G033082E0LogP4 * (q11EdgeS002G033082E0LogY ^ 2)) = N3.frac (8453799891552150554793515595198641362008670061542392072816385786092340115387839226038223287967567878770475318336449) (575657678346417627498541421984016399776996240304708873442666280269073781770928772256064763667076618338531102568662587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (575657678346417627498541421984016399776996240304708873442666280269073781770928772256064763667076618338531102568662587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (575657678346417627498541421984016399776996240304708873442666280269073781770928772256064763667076618338531102568662587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8453799891552150554793515595198641362008670061542392072816385786092340115387839226038223287967567878770475318336449 : Int) * 575657678346417627498541421984016399776996240304708873442666280269073781770928772256064763667076618338531102568662587890625 = (8453799891552150554793515595198641362008670061542392072816385786092340115387839226038223287967567878770475318336449 : Int) * 575657678346417627498541421984016399776996240304708873442666280269073781770928772256064763667076618338531102568662587890625 := rfl
  have hBridge19 : (q11EdgeS002G033082E0LogP4 * (q11EdgeS002G033082E0LogY ^ 2)) = q11EdgeS002G033082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082E0LogY ^ 2) 4 q11EdgeS002G033082E0LogP4 q11EdgeS002G033082E0LogP5 q11EdgeS002G033082E0LogP4_exact hBridge19
theorem q11EdgeS002G033082E0LogP6_exact : (q11EdgeS002G033082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G033082E0LogP6 := by
  have hBridge1 : q11EdgeS002G033082E0LogP6 = N3.frac (817452179719675743897324800099691542780376272695428307643326411949717424248670097254122433999330120326035987386091597268732560353918354561) (2052093582418636482344868460221288057720519597196983954231702960554773970886731296297066649807879526594388162432459960872753543517603981699462890625) := rfl
  have hBridge2 : q11EdgeS002G033082E0LogP5 = N3.frac (8453799891552150554793515595198641362008670061542392072816385786092340115387839226038223287967567878770475318336449) (575657678346417627498541421984016399776996240304708873442666280269073781770928772256064763667076618338531102568662587890625) := rfl
  have hBridge3 : q11EdgeS002G033082E0LogY = N3.frac (-310960478817) (1888062776735) := rfl
  have hInt4 : (1888062776735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888062776735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3564781048892278457260225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-310960478817 : Int) * (-310960478817 : Int) * (3564781048892278457260225 : Int) = (96696419386097905719489 : Int) * 1888062776735 * 1888062776735 := rfl
  have hBridge8 : (q11EdgeS002G033082E0LogY * q11EdgeS002G033082E0LogY) = N3.frac (96696419386097905719489) (3564781048892278457260225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082E0LogY ^ 2) = (q11EdgeS002G033082E0LogY * q11EdgeS002G033082E0LogY) := pow_two q11EdgeS002G033082E0LogY
  have hBridge10 : (q11EdgeS002G033082E0LogY ^ 2) = N3.frac (96696419386097905719489) (3564781048892278457260225) := hBridge9.trans hBridge8
  have hInt11 : (575657678346417627498541421984016399776996240304708873442666280269073781770928772256064763667076618338531102568662587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3564781048892278457260225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2052093582418636482344868460221288057720519597196983954231702960554773970886731296297066649807879526594388162432459960872753543517603981699462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8453799891552150554793515595198641362008670061542392072816385786092340115387839226038223287967567878770475318336449 : Int) * (96696419386097905719489 : Int) * (2052093582418636482344868460221288057720519597196983954231702960554773970886731296297066649807879526594388162432459960872753543517603981699462890625 : Int) = (817452179719675743897324800099691542780376272695428307643326411949717424248670097254122433999330120326035987386091597268732560353918354561 : Int) * 575657678346417627498541421984016399776996240304708873442666280269073781770928772256064763667076618338531102568662587890625 * 3564781048892278457260225 := rfl
  have hBridge15 : (q11EdgeS002G033082E0LogP5 * (q11EdgeS002G033082E0LogY ^ 2)) = N3.frac (817452179719675743897324800099691542780376272695428307643326411949717424248670097254122433999330120326035987386091597268732560353918354561) (2052093582418636482344868460221288057720519597196983954231702960554773970886731296297066649807879526594388162432459960872753543517603981699462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2052093582418636482344868460221288057720519597196983954231702960554773970886731296297066649807879526594388162432459960872753543517603981699462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2052093582418636482344868460221288057720519597196983954231702960554773970886731296297066649807879526594388162432459960872753543517603981699462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (817452179719675743897324800099691542780376272695428307643326411949717424248670097254122433999330120326035987386091597268732560353918354561 : Int) * 2052093582418636482344868460221288057720519597196983954231702960554773970886731296297066649807879526594388162432459960872753543517603981699462890625 = (817452179719675743897324800099691542780376272695428307643326411949717424248670097254122433999330120326035987386091597268732560353918354561 : Int) * 2052093582418636482344868460221288057720519597196983954231702960554773970886731296297066649807879526594388162432459960872753543517603981699462890625 := rfl
  have hBridge19 : (q11EdgeS002G033082E0LogP5 * (q11EdgeS002G033082E0LogY ^ 2)) = q11EdgeS002G033082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082E0LogY ^ 2) 5 q11EdgeS002G033082E0LogP5 q11EdgeS002G033082E0LogP6 q11EdgeS002G033082E0LogP5_exact hBridge19
def q11EdgeS002G033082E0LogPositive : QI := ⟨((960432988605 : Rat) / 549755813888), ((1920865977509 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G033082E0LogPositive_exact : logPos q11EdgeS002G033082E0LogArgument q11EdgeS002G033082E0LogK = q11EdgeS002G033082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G033082E0LogArgument q11EdgeS002G033082E0LogK q11EdgeS002G033082E0LogDown q11EdgeS002G033082E0LogUp q11EdgeS002G033082E0LogY q11EdgeS002G033082E0LogH0 q11EdgeS002G033082E0LogP6 q11EdgeS002G033082E0LogPositive
    q11EdgeS002G033082E0LogDown_exact q11EdgeS002G033082E0LogUp_exact q11EdgeS002G033082E0LogY_exact q11EdgeS002G033082E0LogH0_exact q11EdgeS002G033082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082E0LogDown = N3.frac (788551148959) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G033082E0LogUp = N3.frac (24642223405) (34359738368) := rfl
  have hBridge6 : q11EdgeS002G033082E0LogY = N3.frac (-310960478817) (1888062776735) := rfl
  have hBridge7 : q11EdgeS002G033082E0LogH0 = N3.frac (44733078089501221119265135556880787845540081539050781071438244576487383980986303237398912987496814605411675208940446861959068) (44325641232674157317387689492769262782828710503462583255085303580718681196361515463716986802364899612066894897787019267578125) := rfl
  have hBridge8 : q11EdgeS002G033082E0LogP6 = N3.frac (817452179719675743897324800099691542780376272695428307643326411949717424248670097254122433999330120326035987386091597268732560353918354561) (2052093582418636482344868460221288057720519597196983954231702960554773970886731296297066649807879526594388162432459960872753543517603981699462890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (788551148959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 788551148958 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G033082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1888062776735 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1888062776734 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-310960478817 : Int) * 1 < (0 : Int) * 1888062776735 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 310960478816 rfl
  have hBridge16 : q11EdgeS002G033082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G033082E0LogY) = N3.frac (310960478817) (1888062776735) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-310960478817) (1888062776735))
  have hInt18 : (1888062776735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (44325641232674157317387689492769262782828710503462583255085303580718681196361515463716986802364899612066894897787019267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83689593266322177674143219720223917994406468431047024772772473087902151426489554665318135246260421026258545893285163604982500646044921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-310960478817 : Int) * (44733078089501221119265135556880787845540081539050781071438244576487383980986303237398912987496814605411675208940446861959068 : Int) * (83689593266322177674143219720223917994406468431047024772772473087902151426489554665318135246260421026258545893285163604982500646044921875 : Int) = (-13910219381669551299952879215942061727437337593348453165652276816350470302687236478620323204227329403961093442374209875432736887935062556 : Int) * 1888062776735 * 44325641232674157317387689492769262782828710503462583255085303580718681196361515463716986802364899612066894897787019267578125 := rfl
  have hBridge22 : (q11EdgeS002G033082E0LogY * q11EdgeS002G033082E0LogH0) = N3.frac (-13910219381669551299952879215942061727437337593348453165652276816350470302687236478620323204227329403961093442374209875432736887935062556) (83689593266322177674143219720223917994406468431047024772772473087902151426489554665318135246260421026258545893285163604982500646044921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (83689593266322177674143219720223917994406468431047024772772473087902151426489554665318135246260421026258545893285163604982500646044921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83689593266322177674143219720223917994406468431047024772772473087902151426489554665318135246260421026258545893285163604982500646044921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-13910219381669551299952879215942061727437337593348453165652276816350470302687236478620323204227329403961093442374209875432736887935062556 : Int) * (83689593266322177674143219720223917994406468431047024772772473087902151426489554665318135246260421026258545893285163604982500646044921875 : Int) = (-27820438763339102599905758431884123454874675186696906331304553632700940605374472957240646408454658807922186884748419750865473775870125112 : Int) * 1 * 83689593266322177674143219720223917994406468431047024772772473087902151426489554665318135246260421026258545893285163604982500646044921875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G033082E0LogY * q11EdgeS002G033082E0LogH0)) = N3.frac (-27820438763339102599905758431884123454874675186696906331304553632700940605374472957240646408454658807922186884748419750865473775870125112) (83689593266322177674143219720223917994406468431047024772772473087902151426489554665318135246260421026258545893285163604982500646044921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1888062776735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2052093582418636482344868460221288057720519597196983954231702960554773970886731296297066649807879526594388162432459960872753543517603981699462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3874481507341404374068625148883729022818099185270721247393949245272766719532703941454465682271628873264157792030644565622120509379158033041580029531527099609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (310960478817 : Int) * (817452179719675743897324800099691542780376272695428307643326411949717424248670097254122433999330120326035987386091597268732560353918354561 : Int) * (3874481507341404374068625148883729022818099185270721247393949245272766719532703941454465682271628873264157792030644565622120509379158033041580029531527099609375 : Int) = (254195321215630706158292785524368891476991245228796149751664761914506720772214379917611869003573174473834374789152415332905406390372802516413335834337 : Int) * 1888062776735 * 2052093582418636482344868460221288057720519597196983954231702960554773970886731296297066649807879526594388162432459960872753543517603981699462890625 := rfl
  have hBridge32 : ((-q11EdgeS002G033082E0LogY) * q11EdgeS002G033082E0LogP6) = N3.frac (254195321215630706158292785524368891476991245228796149751664761914506720772214379917611869003573174473834374789152415332905406390372802516413335834337) (3874481507341404374068625148883729022818099185270721247393949245272766719532703941454465682271628873264157792030644565622120509379158033041580029531527099609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1888062776735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1888062776735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3564781048892278457260225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-310960478817 : Int) * (-310960478817 : Int) * (3564781048892278457260225 : Int) = (96696419386097905719489 : Int) * 1888062776735 * 1888062776735 := rfl
  have hBridge37 : (q11EdgeS002G033082E0LogY * q11EdgeS002G033082E0LogY) = N3.frac (96696419386097905719489) (3564781048892278457260225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G033082E0LogY ^ 2) = (q11EdgeS002G033082E0LogY * q11EdgeS002G033082E0LogY) := pow_two q11EdgeS002G033082E0LogY
  have hBridge39 : (q11EdgeS002G033082E0LogY ^ 2) = N3.frac (96696419386097905719489) (3564781048892278457260225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3564781048892278457260225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3564781048892278457260225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3564781048892278457260225 - (96696419386097905719489 : Int) * 1) * (3564781048892278457260225 : Int) = (3468084629506180551540736 : Int) * 1 * 3564781048892278457260225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G033082E0LogY ^ 2)) = N3.frac (3468084629506180551540736) (3564781048892278457260225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3874481507341404374068625148883729022818099185270721247393949245272766719532703941454465682271628873264157792030644565622120509379158033041580029531527099609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3564781048892278457260225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3769384312422803795211297358433168219639741530601433956099341509745362096506957485904556373668681896272542288019204694350218840134773999320390277529600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3468084629506180551540736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (254195321215630706158292785524368891476991245228796149751664761914506720772214379917611869003573174473834374789152415332905406390372802516413335834337 : Int) * 3564781048892278457260225 * (3769384312422803795211297358433168219639741530601433956099341509745362096506957485904556373668681896272542288019204694350218840134773999320390277529600000000000 : Int) = (254195321215630706158292785524368891476991245228796149751664761914506720772214379917611869003573174473834374789152415332905406390372802516413335834337 : Int) * 3874481507341404374068625148883729022818099185270721247393949245272766719532703941454465682271628873264157792030644565622120509379158033041580029531527099609375 * (3468084629506180551540736 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G033082E0LogY) * q11EdgeS002G033082E0LogP6) / ((1 : Rat) - (q11EdgeS002G033082E0LogY ^ 2))) = N3.frac (254195321215630706158292785524368891476991245228796149751664761914506720772214379917611869003573174473834374789152415332905406390372802516413335834337) (3769384312422803795211297358433168219639741530601433956099341509745362096506957485904556373668681896272542288019204694350218840134773999320390277529600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3769384312422803795211297358433168219639741530601433956099341509745362096506957485904556373668681896272542288019204694350218840134773999320390277529600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1884692156211401897605648679216584109819870765300716978049670754872681048253478742952278186834340948136271144009602347175109420067386999660195138764800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (254195321215630706158292785524368891476991245228796149751664761914506720772214379917611869003573174473834374789152415332905406390372802516413335834337 : Int) * (1884692156211401897605648679216584109819870765300716978049670754872681048253478742952278186834340948136271144009602347175109420067386999660195138764800000000000 : Int) = (254195321215630706158292785524368891476991245228796149751664761914506720772214379917611869003573174473834374789152415332905406390372802516413335834337 : Int) * 1 * 3769384312422803795211297358433168219639741530601433956099341509745362096506957485904556373668681896272542288019204694350218840134773999320390277529600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G033082E0LogY) * q11EdgeS002G033082E0LogP6) / ((1 : Rat) - (q11EdgeS002G033082E0LogY ^ 2)))) = N3.frac (254195321215630706158292785524368891476991245228796149751664761914506720772214379917611869003573174473834374789152415332905406390372802516413335834337) (1884692156211401897605648679216584109819870765300716978049670754872681048253478742952278186834340948136271144009602347175109420067386999660195138764800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS002G033082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G033082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G033082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G033082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((24642223405 : Int) * 1099511627776 - (788551148959 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G033082E0LogUp - q11EdgeS002G033082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (788551148959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (788551148959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (788551148959 : Int) = (1 : Int) * 1099511627776 * (788551148959 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G033082E0LogUp - q11EdgeS002G033082E0LogDown) / q11EdgeS002G033082E0LogDown) = N3.frac (1) (788551148959) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (83689593266322177674143219720223917994406468431047024772772473087902151426489554665318135246260421026258545893285163604982500646044921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1884692156211401897605648679216584109819870765300716978049670754872681048253478742952278186834340948136271144009602347175109420067386999660195138764800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4146322743665084174732427094276485041603715683661577351709275660719898306157653234495012011035550085899796516821125163785240724148251399252429305282560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-27820438763339102599905758431884123454874675186696906331304553632700940605374472957240646408454658807922186884748419750865473775870125112 : Int) * 1884692156211401897605648679216584109819870765300716978049670754872681048253478742952278186834340948136271144009602347175109420067386999660195138764800000000000 - (254195321215630706158292785524368891476991245228796149751664761914506720772214379917611869003573174473834374789152415332905406390372802516413335834337 : Int) * 83689593266322177674143219720223917994406468431047024772772473087902151426489554665318135246260421026258545893285163604982500646044921875) * (4146322743665084174732427094276485041603715683661577351709275660719898306157653234495012011035550085899796516821125163785240724148251399252429305282560000000000 : Int) = (-1378337658577147927798949782051147476690409817053881114244687018736592615010701604255462495321661807562555672318072527073622446619269919007164261383252262900719 : Int) * 83689593266322177674143219720223917994406468431047024772772473087902151426489554665318135246260421026258545893285163604982500646044921875 * 1884692156211401897605648679216584109819870765300716978049670754872681048253478742952278186834340948136271144009602347175109420067386999660195138764800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G033082E0LogY * q11EdgeS002G033082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G033082E0LogY) * q11EdgeS002G033082E0LogP6) / ((1 : Rat) - (q11EdgeS002G033082E0LogY ^ 2))))) = N3.frac (-1378337658577147927798949782051147476690409817053881114244687018736592615010701604255462495321661807562555672318072527073622446619269919007164261383252262900719) (4146322743665084174732427094276485041603715683661577351709275660719898306157653234495012011035550085899796516821125163785240724148251399252429305282560000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G033082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4146322743665084174732427094276485041603715683661577351709275660719898306157653234495012011035550085899796516821125163785240724148251399252429305282560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (202457165218021688219356791712718996172056429866287956626429475621088784480354161840576758351345219038076001797906502137951207233801337854122524672000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1378337658577147927798949782051147476690409817053881114244687018736592615010701604255462495321661807562555672318072527073622446619269919007164261383252262900719 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 4146322743665084174732427094276485041603715683661577351709275660719898306157653234495012011035550085899796516821125163785240724148251399252429305282560000000000) * (202457165218021688219356791712718996172056429866287956626429475621088784480354161840576758351345219038076001797906502137951207233801337854122524672000000000000000000000 : Int) = (353696196279879974007282583365652769114897789697529112401225764581381816816475196801732930348647486943132178545652898264010843716197237286353881959783136140027599386797 : Int) * 4146322743665084174732427094276485041603715683661577351709275660719898306157653234495012011035550085899796516821125163785240724148251399252429305282560000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G033082E0LogY * q11EdgeS002G033082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G033082E0LogY) * q11EdgeS002G033082E0LogP6) / ((1 : Rat) - (q11EdgeS002G033082E0LogY ^ 2))))) + ((q11EdgeS002G033082E0LogK : Rat) * L2.lo)) = N3.frac (353696196279879974007282583365652769114897789697529112401225764581381816816475196801732930348647486943132178545652898264010843716197237286353881959783136140027599386797) (202457165218021688219356791712718996172056429866287956626429475621088784480354161840576758351345219038076001797906502137951207233801337854122524672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (83689593266322177674143219720223917994406468431047024772772473087902151426489554665318135246260421026258545893285163604982500646044921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1884692156211401897605648679216584109819870765300716978049670754872681048253478742952278186834340948136271144009602347175109420067386999660195138764800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (20731613718325420873662135471382425208018578418307886758546378303599491530788266172475060055177750429498982584105625818926203620741256996262146526412800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-27820438763339102599905758431884123454874675186696906331304553632700940605374472957240646408454658807922186884748419750865473775870125112 : Int) * 1884692156211401897605648679216584109819870765300716978049670754872681048253478742952278186834340948136271144009602347175109420067386999660195138764800000000000 + (254195321215630706158292785524368891476991245228796149751664761914506720772214379917611869003573174473834374789152415332905406390372802516413335834337 : Int) * 83689593266322177674143219720223917994406468431047024772772473087902151426489554665318135246260421026258545893285163604982500646044921875) * (20731613718325420873662135471382425208018578418307886758546378303599491530788266172475060055177750429498982584105625818926203620741256996262146526412800000000000 : Int) = (-6891688287293442572250873374773296101915933472775598176189919799146338312934360164288596118420847919734168523166006390006759095772430654447619651555167926148181 : Int) * 83689593266322177674143219720223917994406468431047024772772473087902151426489554665318135246260421026258545893285163604982500646044921875 * 1884692156211401897605648679216584109819870765300716978049670754872681048253478742952278186834340948136271144009602347175109420067386999660195138764800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G033082E0LogY * q11EdgeS002G033082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082E0LogY) * q11EdgeS002G033082E0LogP6) / ((1 : Rat) - (q11EdgeS002G033082E0LogY ^ 2))))) = N3.frac (-6891688287293442572250873374773296101915933472775598176189919799146338312934360164288596118420847919734168523166006390006759095772430654447619651555167926148181) (20731613718325420873662135471382425208018578418307886758546378303599491530788266172475060055177750429498982584105625818926203620741256996262146526412800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (20731613718325420873662135471382425208018578418307886758546378303599491530788266172475060055177750429498982584105625818926203620741256996262146526412800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (788551148959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (20731613718325420873662135471382425208018578418307886758546378303599491530788266172475060055177750429498982584105625818926203620741256996262146526412800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6891688287293442572250873374773296101915933472775598176189919799146338312934360164288596118420847919734168523166006390006759095772430654447619651555167926148181 : Int) * 788551148959 + (1 : Int) * 20731613718325420873662135471382425208018578418307886758546378303599491530788266172475060055177750429498982584105625818926203620741256996262146526412800000000000) * (20731613718325420873662135471382425208018578418307886758546378303599491530788266172475060055177750429498982584105625818926203620741256996262146526412800000000000 : Int) = (-6891688287267151806273683298700340016995722894666672978084890064568077496245970322103466983947840697512023176269039352797000018565726431147811701935967926148181 : Int) * 20731613718325420873662135471382425208018578418307886758546378303599491530788266172475060055177750429498982584105625818926203620741256996262146526412800000000000 * 788551148959 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G033082E0LogY * q11EdgeS002G033082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082E0LogY) * q11EdgeS002G033082E0LogP6) / ((1 : Rat) - (q11EdgeS002G033082E0LogY ^ 2))))) + ((q11EdgeS002G033082E0LogUp - q11EdgeS002G033082E0LogDown) / q11EdgeS002G033082E0LogDown)) = N3.frac (-6891688287267151806273683298700340016995722894666672978084890064568077496245970322103466983947840697512023176269039352797000018565726431147811701935967926148181) (20731613718325420873662135471382425208018578418307886758546378303599491530788266172475060055177750429498982584105625818926203620741256996262146526412800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G033082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (20731613718325420873662135471382425208018578418307886758546378303599491530788266172475060055177750429498982584105625818926203620741256996262146526412800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (202457165218021688219356791712718996172056429866287956626429475621088784480354161840576758351345219038076001797906502137951207233801337854122524672000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6891688287267151806273683298700340016995722894666672978084890064568077496245970322103466983947840697512023176269039352797000018565726431147811701935967926148181 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 20731613718325420873662135471382425208018578418307886758546378303599491530788266172475060055177750429498982584105625818926203620741256996262146526412800000000000) * (202457165218021688219356791712718996172056429866287956626429475621088784480354161840576758351345219038076001797906502137951207233801337854122524672000000000000000000000 : Int) = (353696196334748995811806611224152511586355920527772079869610537670930735166896845572090781591350935564403471177360481602483589441616573627611579380120217774248306804563 : Int) * 20731613718325420873662135471382425208018578418307886758546378303599491530788266172475060055177750429498982584105625818926203620741256996262146526412800000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G033082E0LogY * q11EdgeS002G033082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082E0LogY) * q11EdgeS002G033082E0LogP6) / ((1 : Rat) - (q11EdgeS002G033082E0LogY ^ 2))))) + ((q11EdgeS002G033082E0LogUp - q11EdgeS002G033082E0LogDown) / q11EdgeS002G033082E0LogDown)) + ((q11EdgeS002G033082E0LogK : Rat) * L2.hi)) = N3.frac (353696196334748995811806611224152511586355920527772079869610537670930735166896845572090781591350935564403471177360481602483589441616573627611579380120217774248306804563) (202457165218021688219356791712718996172056429866287956626429475621088784480354161840576758351345219038076001797906502137951207233801337854122524672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (202457165218021688219356791712718996172056429866287956626429475621088784480354161840576758351345219038076001797906502137951207233801337854122524672000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1920865977210 : Int) * 202457165218021688219356791712718996172056429866287956626429475621088784480354161840576758351345219038076001797906502137951207233801337854122524672000000000000000000000 ≤ (353696196279879974007282583365652769114897789697529112401225764581381816816475196801732930348647486943132178545652898264010843716197237286353881959783136140027599386797 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188773054203114363880892610155744071823711620939658830494708946224314759413356224693066883219612584870492337526087462456137565228650004424102260155959271342788912873472 rfl
  have hInt115 : (353696196279879974007282583365652769114897789697529112401225764581381816816475196801732930348647486943132178545652898264010843716197237286353881959783136140027599386797 : Int) * 1099511627776 < ((1920865977210 : Int)+1) * 202457165218021688219356791712718996172056429866287956626429475621088784480354161840576758351345219038076001797906502137951207233801337854122524672000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13684111014907324338464181556974924348344808926629126131720529396774025066997937147509875131732634167583664271819039681813642005151333430020264516040728657211087126527 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G033082E0LogY * q11EdgeS002G033082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G033082E0LogY) * q11EdgeS002G033082E0LogP6) / ((1 : Rat) - (q11EdgeS002G033082E0LogY ^ 2))))) + ((q11EdgeS002G033082E0LogK : Rat) * L2.lo))) = N3.frac (1920865977210) 1099511627776 := root129_rdn_cert (1920865977210 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (202457165218021688219356791712718996172056429866287956626429475621088784480354161840576758351345219038076001797906502137951207233801337854122524672000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1920865977509 : Int)-1) * 202457165218021688219356791712718996172056429866287956626429475621088784480354161840576758351345219038076001797906502137951207233801337854122524672000000000000000000000 < (353696196334748995811806611224152511586355920527772079869610537670930735166896845572090781591350935564403471177360481602483589441616573627611579380120217774248306804563 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 185665298001702026115591921835213861941711011526203433001057040192080799713725834087726130941519211512283628677294843714638250317734441620090622155363509496921234341887 rfl
  have hInt119 : (353696196334748995811806611224152511586355920527772079869610537670930735166896845572090781591350935564403471177360481602483589441616573627611579380120217774248306804563 : Int) * 1099511627776 ≤ (1920865977509 : Int) * 202457165218021688219356791712718996172056429866287956626429475621088784480354161840576758351345219038076001797906502137951207233801337854122524672000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16791867216319662103764869877505134230345418340084523625372435429007984766628327752850627409826007525792373120611658423312956916066896234031902516636490503078765658112 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G033082E0LogY * q11EdgeS002G033082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082E0LogY) * q11EdgeS002G033082E0LogP6) / ((1 : Rat) - (q11EdgeS002G033082E0LogY ^ 2))))) + ((q11EdgeS002G033082E0LogUp - q11EdgeS002G033082E0LogDown) / q11EdgeS002G033082E0LogDown)) + ((q11EdgeS002G033082E0LogK : Rat) * L2.hi))) = N3.frac (1920865977509) 1099511627776 := root129_rup_cert (1920865977509 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G033082E0LogPositive.lo = N3.frac (960432988605) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G033082E0LogPositive.hi = N3.frac (1920865977509) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1920865977210 : Int) * 549755813888 = (960432988605 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G033082E0LogY * q11EdgeS002G033082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G033082E0LogY) * q11EdgeS002G033082E0LogP6) / ((1 : Rat) - (q11EdgeS002G033082E0LogY ^ 2))))) + ((q11EdgeS002G033082E0LogK : Rat) * L2.lo))) = q11EdgeS002G033082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1920865977509 : Int) * 1099511627776 = (1920865977509 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G033082E0LogY * q11EdgeS002G033082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G033082E0LogY) * q11EdgeS002G033082E0LogP6) / ((1 : Rat) - (q11EdgeS002G033082E0LogY ^ 2))))) + ((q11EdgeS002G033082E0LogUp - q11EdgeS002G033082E0LogDown) / q11EdgeS002G033082E0LogDown)) + ((q11EdgeS002G033082E0LogK : Rat) * L2.hi))) = q11EdgeS002G033082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G033082E0LogValue : QI := ⟨((960432988605 : Rat) / 549755813888), ((1920865977509 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G033082E0LogValue_exact : logI q11EdgeS002G033082E0LogArgument = q11EdgeS002G033082E0LogValue := by
  refine q11LogI082_exact q11EdgeS002G033082E0LogArgument q11EdgeS002G033082E0LogK q11EdgeS002G033082E0LogPositive q11EdgeS002G033082E0LogValue q11EdgeS002G033082E0LogK_exact q11EdgeS002G033082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082E0LogArgument = N3.frac (2119195139672838494121831777471301) (369360900156925575545416900000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (369360900156925575545416900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 369360900156925575545416899999999 rfl
  have hInt7 : (0 : Int) * 369360900156925575545416900000000 < (2119195139672838494121831777471301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2119195139672838494121831777471300 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G033082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G033082E0LogPositive.lo = N3.frac (960432988605) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G033082E0LogPositive.hi = N3.frac (1920865977509) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G033082E0LogValue.lo = N3.frac (960432988605) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G033082E0LogValue.hi = N3.frac (1920865977509) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (960432988605 : Int) * 549755813888 = (960432988605 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G033082E0LogPositive.lo = q11EdgeS002G033082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1920865977509 : Int) * 1099511627776 = (1920865977509 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G033082E0LogPositive.hi = q11EdgeS002G033082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G033082E0AtanMagnitude : Rat := ((45876616752774401 : Rat) / 3811977832031250)
def q11EdgeS002G033082E0AtanReduced : Rat := ((3811977832031250 : Rat) / 45876616752774401)
def q11EdgeS002G033082E0AtanRatio : Rat := ((3811977832031250 : Rat) / 45876616752774401)
def q11EdgeS002G033082E0AtanDown : Rat := ((91360572069 : Rat) / 1099511627776)
def q11EdgeS002G033082E0AtanUp : Rat := ((45680286035 : Rat) / 549755813888)
def q11EdgeS002G033082E0AtanIndex : Nat := 0
theorem q11EdgeS002G033082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G033082E0AtanArgument = q11EdgeS002G033082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS002G033082E0AtanArgument = N3.frac (45876616752774401) (3811977832031250) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3811977832031250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3811977832031249 rfl
  have hInt5 : (0 : Int) * 3811977832031250 ≤ (45876616752774401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45876616752774401 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G033082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G033082E0AtanMagnitude = N3.frac (45876616752774401) (3811977832031250) := rfl
  have hInt8 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (45876616752774401 : Int) * 3811977832031250 = (45876616752774401 : Int) * 3811977832031250 := rfl
  have hBridge11 : q11EdgeS002G033082E0AtanArgument = q11EdgeS002G033082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G033082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS002G033082E0AtanMagnitude = q11EdgeS002G033082E0AtanReduced := by
  have hBridge1 : q11EdgeS002G033082E0AtanMagnitude = N3.frac (45876616752774401) (3811977832031250) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3811977832031250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3811977832031249 rfl
  have hInt5 : (1 : Int) * 3811977832031250 < (45876616752774401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42064638920743150 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G033082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3811977832031250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (45876616752774401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (45876616752774401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3811977832031250 * (45876616752774401 : Int) = (3811977832031250 : Int) * 1 * (45876616752774401 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G033082E0AtanMagnitude) = N3.frac (3811977832031250) (45876616752774401) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G033082E0AtanReduced = N3.frac (3811977832031250) (45876616752774401) := rfl
  have hInt14 : (45876616752774401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (45876616752774401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3811977832031250 : Int) * 45876616752774401 = (3811977832031250 : Int) * 45876616752774401 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G033082E0AtanMagnitude) = q11EdgeS002G033082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G033082E0AtanIndex_exact : atIdx q11EdgeS002G033082E0AtanReduced = q11EdgeS002G033082E0AtanIndex := by
  have hBridge1 : q11EdgeS002G033082E0AtanReduced = N3.frac (3811977832031250) (45876616752774401) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (45876616752774401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45876616752774400 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3811977832031250 : Int) * 8 < (1 : Int) * 45876616752774401 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15380794096524400 rfl
  have hBridge13 : q11EdgeS002G033082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G033082E0AtanIndex]
theorem q11EdgeS002G033082E0AtanRatio_exact : (q11EdgeS002G033082E0AtanReduced - (q11EdgeS002G033082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS002G033082E0AtanReduced * ((q11EdgeS002G033082E0AtanIndex : Rat) / 4)) = q11EdgeS002G033082E0AtanRatio := by
  have hBridge1 : q11EdgeS002G033082E0AtanReduced = N3.frac (3811977832031250) (45876616752774401) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G033082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G033082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G033082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G033082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (45876616752774401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (45876616752774401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3811977832031250 : Int) * 1 - (0 : Int) * 45876616752774401) * (45876616752774401 : Int) = (3811977832031250 : Int) * 45876616752774401 * 1 := rfl
  have hBridge16 : (q11EdgeS002G033082E0AtanReduced - ((q11EdgeS002G033082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (3811977832031250) (45876616752774401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (45876616752774401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3811977832031250 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 45876616752774401 * 1 := rfl
  have hBridge22 : (q11EdgeS002G033082E0AtanReduced * ((q11EdgeS002G033082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G033082E0AtanReduced * ((q11EdgeS002G033082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (45876616752774401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45876616752774401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3811977832031250 : Int) * 1 * (45876616752774401 : Int) = (3811977832031250 : Int) * 45876616752774401 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G033082E0AtanReduced - ((q11EdgeS002G033082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G033082E0AtanReduced * ((q11EdgeS002G033082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3811977832031250) (45876616752774401) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G033082E0AtanRatio = N3.frac (3811977832031250) (45876616752774401) := rfl
  have hInt35 : (45876616752774401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (45876616752774401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3811977832031250 : Int) * 45876616752774401 = (3811977832031250 : Int) * 45876616752774401 := rfl
  have hBridge38 : ((q11EdgeS002G033082E0AtanReduced - ((q11EdgeS002G033082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G033082E0AtanReduced * ((q11EdgeS002G033082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G033082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G033082E0AtanDown_exact : rdn q11EdgeS002G033082E0AtanRatio = q11EdgeS002G033082E0AtanDown := by
  have hBridge1 : q11EdgeS002G033082E0AtanRatio = N3.frac (3811977832031250) (45876616752774401) := rfl
  have hInt2 : 0 < (45876616752774401 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (91360572069 : Int) * 45876616752774401 ≤ (3811977832031250 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18968781741194331 rfl
  have hInt4 : (3811977832031250 : Int) * 1099511627776 < ((91360572069 : Int)+1) * 45876616752774401 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26907835011580069 rfl
  have hBridge5 : (rdn q11EdgeS002G033082E0AtanRatio) = N3.frac (91360572069) 1099511627776 := root129_rdn_cert (91360572069 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G033082E0AtanDown = N3.frac (91360572069) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (91360572069 : Int) * 1099511627776 = (91360572069 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G033082E0AtanRatio) = q11EdgeS002G033082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G033082E0AtanUp_exact : rup q11EdgeS002G033082E0AtanRatio = q11EdgeS002G033082E0AtanUp := by
  have hBridge1 : q11EdgeS002G033082E0AtanRatio = N3.frac (3811977832031250) (45876616752774401) := rfl
  have hInt2 : 0 < (45876616752774401 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((91360572070 : Int)-1) * 45876616752774401 < (3811977832031250 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18968781741194330 rfl
  have hInt4 : (3811977832031250 : Int) * 1099511627776 ≤ (91360572070 : Int) * 45876616752774401 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26907835011580070 rfl
  have hBridge5 : (rup q11EdgeS002G033082E0AtanRatio) = N3.frac (91360572070) 1099511627776 := root129_rup_cert (91360572070 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G033082E0AtanUp = N3.frac (45680286035) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (91360572070 : Int) * 549755813888 = (45680286035 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G033082E0AtanRatio) = q11EdgeS002G033082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G033082E0AtanH0 : Rat := ((991887636394572317354021761227772635645119240785070982761964861622580610309337098637447851791482458880702792228851198984757 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G033082E0AtanH1 : Rat := ((818965061292125052703257006892869603628047487709893337182833234255306144530130592027700779130282569 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G033082E0AtanH2 : Rat := ((135379872827397845230191112543174514875522379470677462249732624636951679877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G033082E0AtanH3 : Rat := ((15990674943618965659676813195554470357362404711575 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G033082E0AtanH4 : Rat := ((13223063228601946435301087 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G033082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G033082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G033082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G033082E0AtanP1 : Rat := ((8346754128774942940761 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G033082E0AtanP2 : Rat := ((69668304486221556764123208984251306755259121 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G033082E0AtanP3 : Rat := ((581504208115119658799917019294087412438841237309179096130307931081 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G033082E0AtanP4 : Rat := ((4853672649984878692403786296068190382801270320742166952416527668995524995740391853692641 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G033082E0AtanP5 : Rat := ((40512412230983304720271063245610236751462478520334200773150276450775908978915014664294764571583111273564639801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G033082E0AtanP6 : Rat := ((338147144055592396044604489382867351724932170718894594814970443013524682155655572174716126603695509560947767077487922454610645828561 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G033082E0AtanH6_exact : hsum (-q11EdgeS002G033082E0AtanDown ^ 2) 6 0 = q11EdgeS002G033082E0AtanH6 := by
  have hBridge1 : q11EdgeS002G033082E0AtanDown = N3.frac (91360572069) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91360572069 : Int) * (91360572069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8346754128774942940761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082E0AtanDown * q11EdgeS002G033082E0AtanDown) = N3.frac (8346754128774942940761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082E0AtanDown ^ 2) = (q11EdgeS002G033082E0AtanDown * q11EdgeS002G033082E0AtanDown) := pow_two q11EdgeS002G033082E0AtanDown
  have hBridge8 : (q11EdgeS002G033082E0AtanDown ^ 2) = N3.frac (8346754128774942940761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082E0AtanDown ^ 2)) = N3.frac (-8346754128774942940761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8346754128774942940761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G033082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G033082E0AtanH5_exact : hsum (-q11EdgeS002G033082E0AtanDown ^ 2) 5 1 = q11EdgeS002G033082E0AtanH5 := by
  have hBridge1 : q11EdgeS002G033082E0AtanDown = N3.frac (91360572069) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91360572069 : Int) * (91360572069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8346754128774942940761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082E0AtanDown * q11EdgeS002G033082E0AtanDown) = N3.frac (8346754128774942940761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082E0AtanDown ^ 2) = (q11EdgeS002G033082E0AtanDown * q11EdgeS002G033082E0AtanDown) := pow_two q11EdgeS002G033082E0AtanDown
  have hBridge8 : (q11EdgeS002G033082E0AtanDown ^ 2) = N3.frac (8346754128774942940761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082E0AtanDown ^ 2)) = N3.frac (-8346754128774942940761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8346754128774942940761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8346754128774942940761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G033082E0AtanDown ^ 2)) * q11EdgeS002G033082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G033082E0AtanDown ^ 2)) * q11EdgeS002G033082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G033082E0AtanDown ^ 2)) * q11EdgeS002G033082E0AtanH6)) = q11EdgeS002G033082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082E0AtanDown ^ 2) 5 0 q11EdgeS002G033082E0AtanH6 q11EdgeS002G033082E0AtanH5 q11EdgeS002G033082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_495ac2093863af96 : q11EdgeS002G033082E0AtanH4 = N3.frac (13223063228601946435301087) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G033082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082E0AtanH4_exact : hsum (-q11EdgeS002G033082E0AtanDown ^ 2) 4 2 = q11EdgeS002G033082E0AtanH4 := by
  have hBridge1 : q11EdgeS002G033082E0AtanDown = N3.frac (91360572069) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91360572069 : Int) * (91360572069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8346754128774942940761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082E0AtanDown * q11EdgeS002G033082E0AtanDown) = N3.frac (8346754128774942940761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082E0AtanDown ^ 2) = (q11EdgeS002G033082E0AtanDown * q11EdgeS002G033082E0AtanDown) := pow_two q11EdgeS002G033082E0AtanDown
  have hBridge8 : (q11EdgeS002G033082E0AtanDown ^ 2) = N3.frac (8346754128774942940761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082E0AtanDown ^ 2)) = N3.frac (-8346754128774942940761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8346754128774942940761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082E0AtanH4 = N3.frac (13223063228601946435301087) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_495ac2093863af96
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8346754128774942940761 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8346754128774942940761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G033082E0AtanDown ^ 2)) * q11EdgeS002G033082E0AtanH5) = N3.frac (-8346754128774942940761) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8346754128774942940761 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13223063228601946435301087 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G033082E0AtanDown ^ 2)) * q11EdgeS002G033082E0AtanH5)) = N3.frac (13223063228601946435301087) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13223063228601946435301087 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13223063228601946435301087 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G033082E0AtanDown ^ 2)) * q11EdgeS002G033082E0AtanH5)) = q11EdgeS002G033082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082E0AtanDown ^ 2) 4 1 q11EdgeS002G033082E0AtanH5 q11EdgeS002G033082E0AtanH4 q11EdgeS002G033082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_754046854d256a6b : q11EdgeS002G033082E0AtanH3 = N3.frac (15990674943618965659676813195554470357362404711575) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G033082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082E0AtanH3_exact : hsum (-q11EdgeS002G033082E0AtanDown ^ 2) 3 3 = q11EdgeS002G033082E0AtanH3 := by
  have hBridge1 : q11EdgeS002G033082E0AtanDown = N3.frac (91360572069) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91360572069 : Int) * (91360572069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8346754128774942940761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082E0AtanDown * q11EdgeS002G033082E0AtanDown) = N3.frac (8346754128774942940761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082E0AtanDown ^ 2) = (q11EdgeS002G033082E0AtanDown * q11EdgeS002G033082E0AtanDown) := pow_two q11EdgeS002G033082E0AtanDown
  have hBridge8 : (q11EdgeS002G033082E0AtanDown ^ 2) = N3.frac (8346754128774942940761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082E0AtanDown ^ 2)) = N3.frac (-8346754128774942940761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8346754128774942940761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082E0AtanH3 = N3.frac (15990674943618965659676813195554470357362404711575) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_754046854d256a6b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082E0AtanH4 = N3.frac (13223063228601946435301087) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_495ac2093863af96
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8346754128774942940761 : Int) * (13223063228601946435301087 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-12263295288709491509102852046377551264693323023 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082E0AtanDown ^ 2)) * q11EdgeS002G033082E0AtanH4) = N3.frac (-12263295288709491509102852046377551264693323023) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-12263295288709491509102852046377551264693323023 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15990674943618965659676813195554470357362404711575 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G033082E0AtanDown ^ 2)) * q11EdgeS002G033082E0AtanH4)) = N3.frac (15990674943618965659676813195554470357362404711575) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15990674943618965659676813195554470357362404711575 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15990674943618965659676813195554470357362404711575 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G033082E0AtanDown ^ 2)) * q11EdgeS002G033082E0AtanH4)) = q11EdgeS002G033082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082E0AtanDown ^ 2) 3 2 q11EdgeS002G033082E0AtanH4 q11EdgeS002G033082E0AtanH3 q11EdgeS002G033082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_209fccf130e2bd26 : q11EdgeS002G033082E0AtanH2 = N3.frac (135379872827397845230191112543174514875522379470677462249732624636951679877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G033082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082E0AtanH2_exact : hsum (-q11EdgeS002G033082E0AtanDown ^ 2) 2 4 = q11EdgeS002G033082E0AtanH2 := by
  have hBridge1 : q11EdgeS002G033082E0AtanDown = N3.frac (91360572069) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91360572069 : Int) * (91360572069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8346754128774942940761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082E0AtanDown * q11EdgeS002G033082E0AtanDown) = N3.frac (8346754128774942940761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082E0AtanDown ^ 2) = (q11EdgeS002G033082E0AtanDown * q11EdgeS002G033082E0AtanDown) := pow_two q11EdgeS002G033082E0AtanDown
  have hBridge8 : (q11EdgeS002G033082E0AtanDown ^ 2) = N3.frac (8346754128774942940761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082E0AtanDown ^ 2)) = N3.frac (-8346754128774942940761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8346754128774942940761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082E0AtanH2 = N3.frac (135379872827397845230191112543174514875522379470677462249732624636951679877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_209fccf130e2bd26
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082E0AtanH3 = N3.frac (15990674943618965659676813195554470357362404711575) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_754046854d256a6b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-8346754128774942940761 : Int) * (15990674943618965659676813195554470357362404711575 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-133470232107549629544559002806042168638776117749039505126210572516008575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082E0AtanDown ^ 2)) * q11EdgeS002G033082E0AtanH3) = N3.frac (-133470232107549629544559002806042168638776117749039505126210572516008575) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-133470232107549629544559002806042168638776117749039505126210572516008575 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135379872827397845230191112543174514875522379470677462249732624636951679877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G033082E0AtanDown ^ 2)) * q11EdgeS002G033082E0AtanH3)) = N3.frac (135379872827397845230191112543174514875522379470677462249732624636951679877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135379872827397845230191112543174514875522379470677462249732624636951679877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135379872827397845230191112543174514875522379470677462249732624636951679877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G033082E0AtanDown ^ 2)) * q11EdgeS002G033082E0AtanH3)) = q11EdgeS002G033082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082E0AtanDown ^ 2) 2 3 q11EdgeS002G033082E0AtanH3 q11EdgeS002G033082E0AtanH2 q11EdgeS002G033082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b0b131c84a0299e3 : q11EdgeS002G033082E0AtanH1 = N3.frac (818965061292125052703257006892869603628047487709893337182833234255306144530130592027700779130282569) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G033082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082E0AtanH1_exact : hsum (-q11EdgeS002G033082E0AtanDown ^ 2) 1 5 = q11EdgeS002G033082E0AtanH1 := by
  have hBridge1 : q11EdgeS002G033082E0AtanDown = N3.frac (91360572069) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91360572069 : Int) * (91360572069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8346754128774942940761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082E0AtanDown * q11EdgeS002G033082E0AtanDown) = N3.frac (8346754128774942940761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082E0AtanDown ^ 2) = (q11EdgeS002G033082E0AtanDown * q11EdgeS002G033082E0AtanDown) := pow_two q11EdgeS002G033082E0AtanDown
  have hBridge8 : (q11EdgeS002G033082E0AtanDown ^ 2) = N3.frac (8346754128774942940761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082E0AtanDown ^ 2)) = N3.frac (-8346754128774942940761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8346754128774942940761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082E0AtanH1 = N3.frac (818965061292125052703257006892869603628047487709893337182833234255306144530130592027700779130282569) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b0b131c84a0299e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082E0AtanH2 = N3.frac (135379872827397845230191112543174514875522379470677462249732624636951679877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_209fccf130e2bd26
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-8346754128774942940761 : Int) * (135379872827397845230191112543174514875522379470677462249732624636951679877 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1129982512475109672942116660802653497997917799139326415592594918749483298472006577046541446766397 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082E0AtanDown ^ 2)) * q11EdgeS002G033082E0AtanH2) = N3.frac (-1129982512475109672942116660802653497997917799139326415592594918749483298472006577046541446766397) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1129982512475109672942116660802653497997917799139326415592594918749483298472006577046541446766397 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (818965061292125052703257006892869603628047487709893337182833234255306144530130592027700779130282569 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G033082E0AtanDown ^ 2)) * q11EdgeS002G033082E0AtanH2)) = N3.frac (818965061292125052703257006892869603628047487709893337182833234255306144530130592027700779130282569) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (818965061292125052703257006892869603628047487709893337182833234255306144530130592027700779130282569 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (818965061292125052703257006892869603628047487709893337182833234255306144530130592027700779130282569 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G033082E0AtanDown ^ 2)) * q11EdgeS002G033082E0AtanH2)) = q11EdgeS002G033082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082E0AtanDown ^ 2) 1 4 q11EdgeS002G033082E0AtanH2 q11EdgeS002G033082E0AtanH1 q11EdgeS002G033082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7c0f950375bc3c58 : q11EdgeS002G033082E0AtanH0 = N3.frac (991887636394572317354021761227772635645119240785070982761964861622580610309337098637447851791482458880702792228851198984757) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G033082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082E0AtanH0_exact : hsum (-q11EdgeS002G033082E0AtanDown ^ 2) 0 6 = q11EdgeS002G033082E0AtanH0 := by
  have hBridge1 : q11EdgeS002G033082E0AtanDown = N3.frac (91360572069) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91360572069 : Int) * (91360572069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8346754128774942940761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G033082E0AtanDown * q11EdgeS002G033082E0AtanDown) = N3.frac (8346754128774942940761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082E0AtanDown ^ 2) = (q11EdgeS002G033082E0AtanDown * q11EdgeS002G033082E0AtanDown) := pow_two q11EdgeS002G033082E0AtanDown
  have hBridge8 : (q11EdgeS002G033082E0AtanDown ^ 2) = N3.frac (8346754128774942940761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082E0AtanDown ^ 2)) = N3.frac (-8346754128774942940761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8346754128774942940761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082E0AtanH0 = N3.frac (991887636394572317354021761227772635645119240785070982761964861622580610309337098637447851791482458880702792228851198984757) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7c0f950375bc3c58
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082E0AtanH1 = N3.frac (818965061292125052703257006892869603628047487709893337182833234255306144530130592027700779130282569) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b0b131c84a0299e3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-8346754128774942940761 : Int) * (818965061292125052703257006892869603628047487709893337182833234255306144530130592027700779130282569 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2278566668887489663507119993386935971817489454180069677838990645568724167146761294965609221370606222119928980656585965003 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082E0AtanDown ^ 2)) * q11EdgeS002G033082E0AtanH1) = N3.frac (-2278566668887489663507119993386935971817489454180069677838990645568724167146761294965609221370606222119928980656585965003) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2278566668887489663507119993386935971817489454180069677838990645568724167146761294965609221370606222119928980656585965003 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991887636394572317354021761227772635645119240785070982761964861622580610309337098637447851791482458880702792228851198984757 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G033082E0AtanDown ^ 2)) * q11EdgeS002G033082E0AtanH1)) = N3.frac (991887636394572317354021761227772635645119240785070982761964861622580610309337098637447851791482458880702792228851198984757) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991887636394572317354021761227772635645119240785070982761964861622580610309337098637447851791482458880702792228851198984757 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991887636394572317354021761227772635645119240785070982761964861622580610309337098637447851791482458880702792228851198984757 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G033082E0AtanDown ^ 2)) * q11EdgeS002G033082E0AtanH1)) = q11EdgeS002G033082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082E0AtanDown ^ 2) 0 5 q11EdgeS002G033082E0AtanH1 q11EdgeS002G033082E0AtanH0 q11EdgeS002G033082E0AtanH1_exact hBridge33
theorem q11EdgeS002G033082E0AtanP0_exact : (q11EdgeS002G033082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G033082E0AtanP0 := by
  have hBridge1 : q11EdgeS002G033082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G033082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_17118ac43c38a1fb : q11EdgeS002G033082E0AtanP1 = N3.frac (8346754128774942940761) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G033082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082E0AtanP1_exact : (q11EdgeS002G033082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G033082E0AtanP1 := by
  have hBridge1 : q11EdgeS002G033082E0AtanP1 = N3.frac (8346754128774942940761) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_17118ac43c38a1fb
  have hBridge2 : q11EdgeS002G033082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G033082E0AtanDown = N3.frac (91360572069) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91360572069 : Int) * (91360572069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8346754128774942940761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082E0AtanDown * q11EdgeS002G033082E0AtanDown) = N3.frac (8346754128774942940761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082E0AtanDown ^ 2) = (q11EdgeS002G033082E0AtanDown * q11EdgeS002G033082E0AtanDown) := pow_two q11EdgeS002G033082E0AtanDown
  have hBridge10 : (q11EdgeS002G033082E0AtanDown ^ 2) = N3.frac (8346754128774942940761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8346754128774942940761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8346754128774942940761 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082E0AtanP0 * (q11EdgeS002G033082E0AtanDown ^ 2)) = N3.frac (8346754128774942940761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8346754128774942940761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8346754128774942940761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082E0AtanP0 * (q11EdgeS002G033082E0AtanDown ^ 2)) = q11EdgeS002G033082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082E0AtanDown ^ 2) 0 q11EdgeS002G033082E0AtanP0 q11EdgeS002G033082E0AtanP1 q11EdgeS002G033082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_22541fd53cac516d : q11EdgeS002G033082E0AtanP2 = N3.frac (69668304486221556764123208984251306755259121) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G033082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082E0AtanP2_exact : (q11EdgeS002G033082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G033082E0AtanP2 := by
  have hBridge1 : q11EdgeS002G033082E0AtanP2 = N3.frac (69668304486221556764123208984251306755259121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_22541fd53cac516d
  have hBridge2 : q11EdgeS002G033082E0AtanP1 = N3.frac (8346754128774942940761) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_17118ac43c38a1fb
  have hBridge3 : q11EdgeS002G033082E0AtanDown = N3.frac (91360572069) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91360572069 : Int) * (91360572069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8346754128774942940761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082E0AtanDown * q11EdgeS002G033082E0AtanDown) = N3.frac (8346754128774942940761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082E0AtanDown ^ 2) = (q11EdgeS002G033082E0AtanDown * q11EdgeS002G033082E0AtanDown) := pow_two q11EdgeS002G033082E0AtanDown
  have hBridge10 : (q11EdgeS002G033082E0AtanDown ^ 2) = N3.frac (8346754128774942940761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8346754128774942940761 : Int) * (8346754128774942940761 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (69668304486221556764123208984251306755259121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082E0AtanP1 * (q11EdgeS002G033082E0AtanDown ^ 2)) = N3.frac (69668304486221556764123208984251306755259121) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (69668304486221556764123208984251306755259121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (69668304486221556764123208984251306755259121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082E0AtanP1 * (q11EdgeS002G033082E0AtanDown ^ 2)) = q11EdgeS002G033082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082E0AtanDown ^ 2) 1 q11EdgeS002G033082E0AtanP1 q11EdgeS002G033082E0AtanP2 q11EdgeS002G033082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_853aa1f99f07d3e6 : q11EdgeS002G033082E0AtanP3 = N3.frac (581504208115119658799917019294087412438841237309179096130307931081) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G033082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082E0AtanP3_exact : (q11EdgeS002G033082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G033082E0AtanP3 := by
  have hBridge1 : q11EdgeS002G033082E0AtanP3 = N3.frac (581504208115119658799917019294087412438841237309179096130307931081) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_853aa1f99f07d3e6
  have hBridge2 : q11EdgeS002G033082E0AtanP2 = N3.frac (69668304486221556764123208984251306755259121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_22541fd53cac516d
  have hBridge3 : q11EdgeS002G033082E0AtanDown = N3.frac (91360572069) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91360572069 : Int) * (91360572069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8346754128774942940761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082E0AtanDown * q11EdgeS002G033082E0AtanDown) = N3.frac (8346754128774942940761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082E0AtanDown ^ 2) = (q11EdgeS002G033082E0AtanDown * q11EdgeS002G033082E0AtanDown) := pow_two q11EdgeS002G033082E0AtanDown
  have hBridge10 : (q11EdgeS002G033082E0AtanDown ^ 2) = N3.frac (8346754128774942940761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (69668304486221556764123208984251306755259121 : Int) * (8346754128774942940761 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (581504208115119658799917019294087412438841237309179096130307931081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082E0AtanP2 * (q11EdgeS002G033082E0AtanDown ^ 2)) = N3.frac (581504208115119658799917019294087412438841237309179096130307931081) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (581504208115119658799917019294087412438841237309179096130307931081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (581504208115119658799917019294087412438841237309179096130307931081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082E0AtanP2 * (q11EdgeS002G033082E0AtanDown ^ 2)) = q11EdgeS002G033082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082E0AtanDown ^ 2) 2 q11EdgeS002G033082E0AtanP2 q11EdgeS002G033082E0AtanP3 q11EdgeS002G033082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ff19ea6494923771 : q11EdgeS002G033082E0AtanP4 = N3.frac (4853672649984878692403786296068190382801270320742166952416527668995524995740391853692641) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G033082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082E0AtanP4_exact : (q11EdgeS002G033082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G033082E0AtanP4 := by
  have hBridge1 : q11EdgeS002G033082E0AtanP4 = N3.frac (4853672649984878692403786296068190382801270320742166952416527668995524995740391853692641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ff19ea6494923771
  have hBridge2 : q11EdgeS002G033082E0AtanP3 = N3.frac (581504208115119658799917019294087412438841237309179096130307931081) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_853aa1f99f07d3e6
  have hBridge3 : q11EdgeS002G033082E0AtanDown = N3.frac (91360572069) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91360572069 : Int) * (91360572069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8346754128774942940761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082E0AtanDown * q11EdgeS002G033082E0AtanDown) = N3.frac (8346754128774942940761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082E0AtanDown ^ 2) = (q11EdgeS002G033082E0AtanDown * q11EdgeS002G033082E0AtanDown) := pow_two q11EdgeS002G033082E0AtanDown
  have hBridge10 : (q11EdgeS002G033082E0AtanDown ^ 2) = N3.frac (8346754128774942940761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (581504208115119658799917019294087412438841237309179096130307931081 : Int) * (8346754128774942940761 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4853672649984878692403786296068190382801270320742166952416527668995524995740391853692641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082E0AtanP3 * (q11EdgeS002G033082E0AtanDown ^ 2)) = N3.frac (4853672649984878692403786296068190382801270320742166952416527668995524995740391853692641) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4853672649984878692403786296068190382801270320742166952416527668995524995740391853692641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4853672649984878692403786296068190382801270320742166952416527668995524995740391853692641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082E0AtanP3 * (q11EdgeS002G033082E0AtanDown ^ 2)) = q11EdgeS002G033082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082E0AtanDown ^ 2) 3 q11EdgeS002G033082E0AtanP3 q11EdgeS002G033082E0AtanP4 q11EdgeS002G033082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_572c9994a289cc84 : q11EdgeS002G033082E0AtanP5 = N3.frac (40512412230983304720271063245610236751462478520334200773150276450775908978915014664294764571583111273564639801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G033082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082E0AtanP5_exact : (q11EdgeS002G033082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G033082E0AtanP5 := by
  have hBridge1 : q11EdgeS002G033082E0AtanP5 = N3.frac (40512412230983304720271063245610236751462478520334200773150276450775908978915014664294764571583111273564639801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_572c9994a289cc84
  have hBridge2 : q11EdgeS002G033082E0AtanP4 = N3.frac (4853672649984878692403786296068190382801270320742166952416527668995524995740391853692641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ff19ea6494923771
  have hBridge3 : q11EdgeS002G033082E0AtanDown = N3.frac (91360572069) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91360572069 : Int) * (91360572069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8346754128774942940761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082E0AtanDown * q11EdgeS002G033082E0AtanDown) = N3.frac (8346754128774942940761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082E0AtanDown ^ 2) = (q11EdgeS002G033082E0AtanDown * q11EdgeS002G033082E0AtanDown) := pow_two q11EdgeS002G033082E0AtanDown
  have hBridge10 : (q11EdgeS002G033082E0AtanDown ^ 2) = N3.frac (8346754128774942940761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4853672649984878692403786296068190382801270320742166952416527668995524995740391853692641 : Int) * (8346754128774942940761 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (40512412230983304720271063245610236751462478520334200773150276450775908978915014664294764571583111273564639801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082E0AtanP4 * (q11EdgeS002G033082E0AtanDown ^ 2)) = N3.frac (40512412230983304720271063245610236751462478520334200773150276450775908978915014664294764571583111273564639801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40512412230983304720271063245610236751462478520334200773150276450775908978915014664294764571583111273564639801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (40512412230983304720271063245610236751462478520334200773150276450775908978915014664294764571583111273564639801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082E0AtanP4 * (q11EdgeS002G033082E0AtanDown ^ 2)) = q11EdgeS002G033082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082E0AtanDown ^ 2) 4 q11EdgeS002G033082E0AtanP4 q11EdgeS002G033082E0AtanP5 q11EdgeS002G033082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_97c2495a2f0816d3 : q11EdgeS002G033082E0AtanP6 = N3.frac (338147144055592396044604489382867351724932170718894594814970443013524682155655572174716126603695509560947767077487922454610645828561) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G033082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082E0AtanP6_exact : (q11EdgeS002G033082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G033082E0AtanP6 := by
  have hBridge1 : q11EdgeS002G033082E0AtanP6 = N3.frac (338147144055592396044604489382867351724932170718894594814970443013524682155655572174716126603695509560947767077487922454610645828561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_97c2495a2f0816d3
  have hBridge2 : q11EdgeS002G033082E0AtanP5 = N3.frac (40512412230983304720271063245610236751462478520334200773150276450775908978915014664294764571583111273564639801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_572c9994a289cc84
  have hBridge3 : q11EdgeS002G033082E0AtanDown = N3.frac (91360572069) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91360572069 : Int) * (91360572069 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8346754128774942940761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G033082E0AtanDown * q11EdgeS002G033082E0AtanDown) = N3.frac (8346754128774942940761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082E0AtanDown ^ 2) = (q11EdgeS002G033082E0AtanDown * q11EdgeS002G033082E0AtanDown) := pow_two q11EdgeS002G033082E0AtanDown
  have hBridge10 : (q11EdgeS002G033082E0AtanDown ^ 2) = N3.frac (8346754128774942940761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40512412230983304720271063245610236751462478520334200773150276450775908978915014664294764571583111273564639801 : Int) * (8346754128774942940761 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (338147144055592396044604489382867351724932170718894594814970443013524682155655572174716126603695509560947767077487922454610645828561 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082E0AtanP5 * (q11EdgeS002G033082E0AtanDown ^ 2)) = N3.frac (338147144055592396044604489382867351724932170718894594814970443013524682155655572174716126603695509560947767077487922454610645828561) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (338147144055592396044604489382867351724932170718894594814970443013524682155655572174716126603695509560947767077487922454610645828561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (338147144055592396044604489382867351724932170718894594814970443013524682155655572174716126603695509560947767077487922454610645828561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082E0AtanP5 * (q11EdgeS002G033082E0AtanDown ^ 2)) = q11EdgeS002G033082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082E0AtanDown ^ 2) 5 q11EdgeS002G033082E0AtanP5 q11EdgeS002G033082E0AtanP6 q11EdgeS002G033082E0AtanP5_exact hBridge19
def q11EdgeS002G033082E0AtanSeries : QI := ⟨((109552158880375521924490824737863468938034442719125609735348208390236824509165562438548206360830543746651008364405902743332677912115063273055948980924055387703 : Rat) / (385 * 2 ^ 520)), ((109552158881579224951264312628100139066798886022721610196007012063279184392381089198304174579089689240906070385447689225522647242303049704096548606053398512073 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS002G033082E0AtanShifted : QI := ⟨((109552158880375521924490824737863468938034442719125609735348208390236824509165562438548206360830543746651008364405902743332677912115063273055948980924055387703 : Rat) / (385 * 2 ^ 520)), ((109552158881579224951264312628100139066798886022721610196007012063279184392381089198304174579089689240906070385447689225522647242303049704096548606053398512073 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS002G033082E0AtanPositive : QI := ⟨((37502548956826555785013741866843421520806483693955317086554726494410424758512576790288880743760341604108716876670294284634199773503097077941355951611483616427796100050860571 : Rat) / (7343292236328125 * 2 ^ 520)), ((37502548956849514598364054207353072361173505689932944677349874106971274736764180829275507436194259402044641896414756040221884729670361763703786706055206730327782414866957797 : Rat) / (7343292236328125 * 2 ^ 520))⟩
def q11EdgeS002G033082E0AtanValue : QI := ⟨((1635957646817 : Rat) / 1099511627776), ((1635957646819 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1ec5d600fa9b3d2d : q11EdgeS002G033082E0AtanSeries.lo = N3.frac (109552158880375521924490824737863468938034442719125609735348208390236824509165562438548206360830543746651008364405902743332677912115063273055948980924055387703) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0cf110d089db482f : q11EdgeS002G033082E0AtanSeries.hi = N3.frac (109552158881579224951264312628100139066798886022721610196007012063279184392381089198304174579089689240906070385447689225522647242303049704096548606053398512073) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082E0AtanSeries_exact : atser q11EdgeS002G033082E0AtanRatio = q11EdgeS002G033082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G033082E0AtanRatio q11EdgeS002G033082E0AtanDown q11EdgeS002G033082E0AtanUp q11EdgeS002G033082E0AtanH0 q11EdgeS002G033082E0AtanP6 q11EdgeS002G033082E0AtanSeries
    q11EdgeS002G033082E0AtanDown_exact q11EdgeS002G033082E0AtanUp_exact q11EdgeS002G033082E0AtanH0_exact q11EdgeS002G033082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082E0AtanDown = N3.frac (91360572069) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G033082E0AtanUp = N3.frac (45680286035) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G033082E0AtanH0 = N3.frac (991887636394572317354021761227772635645119240785070982761964861622580610309337098637447851791482458880702792228851198984757) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7c0f950375bc3c58
  have hBridge7 : q11EdgeS002G033082E0AtanP6 = N3.frac (338147144055592396044604489382867351724932170718894594814970443013524682155655572174716126603695509560947767077487922454610645828561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_97c2495a2f0816d3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (91360572069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91360572069 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G033082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (91360572069 : Int) * (991887636394572317354021761227772635645119240785070982761964861622580610309337098637447851791482458880702792228851198984757 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (90619421889176391520054444503644231803201994705843041659905147412315388125928196383681916165824963944919776522793493105923951530952233 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G033082E0AtanDown * q11EdgeS002G033082E0AtanH0) = N3.frac (90619421889176391520054444503644231803201994705843041659905147412315388125928196383681916165824963944919776522793493105923951530952233) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (91360572069 : Int) * (338147144055592396044604489382867351724932170718894594814970443013524682155655572174716126603695509560947767077487922454610645828561 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (30893316524417474041321478990864398021132837047100181169607660879041979265792089177609583744193451802974647022027460846891539289554881459062709 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G033082E0AtanDown * q11EdgeS002G033082E0AtanP6) = N3.frac (30893316524417474041321478990864398021132837047100181169607660879041979265792089177609583744193451802974647022027460846891539289554881459062709) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (30893316524417474041321478990864398021132837047100181169607660879041979265792089177609583744193451802974647022027460846891539289554881459062709 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2376408963416728772409344537758799847779449003623090859200589298387844558907083782893044903399496292536511309386727757453195329965760112235593 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G033082E0AtanDown * q11EdgeS002G033082E0AtanP6) / (13 : Rat)) = N3.frac (2376408963416728772409344537758799847779449003623090859200589298387844558907083782893044903399496292536511309386727757453195329965760112235593) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((90619421889176391520054444503644231803201994705843041659905147412315388125928196383681916165824963944919776522793493105923951530952233 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (2376408963416728772409344537758799847779449003623090859200589298387844558907083782893044903399496292536511309386727757453195329965760112235593 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (109552158880375521924490824737863468938034442719125609735348208390236824509165562438548206360830543746651008364405902743332677912115063273055948980924055387703 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G033082E0AtanDown * q11EdgeS002G033082E0AtanH0) - ((q11EdgeS002G033082E0AtanDown * q11EdgeS002G033082E0AtanP6) / (13 : Rat))) = N3.frac (109552158880375521924490824737863468938034442719125609735348208390236824509165562438548206360830543746651008364405902743332677912115063273055948980924055387703) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((90619421889176391520054444503644231803201994705843041659905147412315388125928196383681916165824963944919776522793493105923951530952233 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (2376408963416728772409344537758799847779449003623090859200589298387844558907083782893044903399496292536511309386727757453195329965760112235593 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (109552158880377351759392655619018224133328516995008399911080998170198408962925321078858564815343371391226625976551155857040905692488302233460022616210476794313 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G033082E0AtanDown * q11EdgeS002G033082E0AtanH0) + ((q11EdgeS002G033082E0AtanDown * q11EdgeS002G033082E0AtanP6) / (13 : Rat))) = N3.frac (109552158880377351759392655619018224133328516995008399911080998170198408962925321078858564815343371391226625976551155857040905692488302233460022616210476794313) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((45680286035 : Int) * 1099511627776 - (91360572069 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G033082E0AtanUp - q11EdgeS002G033082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((109552158880377351759392655619018224133328516995008399911080998170198408962925321078858564815343371391226625976551155857040905692488302233460022616210476794313 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 520 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (109552158881579224951264312628100139066798886022721610196007012063279184392381089198304174579089689240906070385447689225522647242303049704096548606053398512073 : Int) * ((385 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G033082E0AtanDown * q11EdgeS002G033082E0AtanH0) + ((q11EdgeS002G033082E0AtanDown * q11EdgeS002G033082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G033082E0AtanUp - q11EdgeS002G033082E0AtanDown)) = N3.frac (109552158881579224951264312628100139066798886022721610196007012063279184392381089198304174579089689240906070385447689225522647242303049704096548606053398512073) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G033082E0AtanSeries.lo = N3.frac (109552158880375521924490824737863468938034442719125609735348208390236824509165562438548206360830543746651008364405902743332677912115063273055948980924055387703) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ec5d600fa9b3d2d
  have hBridge52 : q11EdgeS002G033082E0AtanSeries.hi = N3.frac (109552158881579224951264312628100139066798886022721610196007012063279184392381089198304174579089689240906070385447689225522647242303049704096548606053398512073) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0cf110d089db482f
  have hInt53 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (109552158880375521924490824737863468938034442719125609735348208390236824509165562438548206360830543746651008364405902743332677912115063273055948980924055387703 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (109552158880375521924490824737863468938034442719125609735348208390236824509165562438548206360830543746651008364405902743332677912115063273055948980924055387703 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G033082E0AtanDown * q11EdgeS002G033082E0AtanH0) - ((q11EdgeS002G033082E0AtanDown * q11EdgeS002G033082E0AtanP6) / (13 : Rat))) = q11EdgeS002G033082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (109552158881579224951264312628100139066798886022721610196007012063279184392381089198304174579089689240906070385447689225522647242303049704096548606053398512073 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (109552158881579224951264312628100139066798886022721610196007012063279184392381089198304174579089689240906070385447689225522647242303049704096548606053398512073 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G033082E0AtanDown * q11EdgeS002G033082E0AtanH0) + ((q11EdgeS002G033082E0AtanDown * q11EdgeS002G033082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G033082E0AtanUp - q11EdgeS002G033082E0AtanDown)) = q11EdgeS002G033082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f751842f86702548 : q11EdgeS002G033082E0AtanShifted.lo = N3.frac (109552158880375521924490824737863468938034442719125609735348208390236824509165562438548206360830543746651008364405902743332677912115063273055948980924055387703) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_12ef81581dc8ba49 : q11EdgeS002G033082E0AtanShifted.hi = N3.frac (109552158881579224951264312628100139066798886022721610196007012063279184392381089198304174579089689240906070385447689225522647242303049704096548606053398512073) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082E0AtanShifted_exact : atanS q11EdgeS002G033082E0AtanReduced = q11EdgeS002G033082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G033082E0AtanReduced q11EdgeS002G033082E0AtanRatio q11EdgeS002G033082E0AtanIndex q11EdgeS002G033082E0AtanSeries q11EdgeS002G033082E0AtanShifted
    q11EdgeS002G033082E0AtanIndex_exact q11EdgeS002G033082E0AtanRatio_exact q11EdgeS002G033082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082E0AtanSeries.lo = N3.frac (109552158880375521924490824737863468938034442719125609735348208390236824509165562438548206360830543746651008364405902743332677912115063273055948980924055387703) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ec5d600fa9b3d2d
  have hBridge5 : q11EdgeS002G033082E0AtanSeries.hi = N3.frac (109552158881579224951264312628100139066798886022721610196007012063279184392381089198304174579089689240906070385447689225522647242303049704096548606053398512073) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0cf110d089db482f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt8 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt9 : ((0 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (109552158880375521924490824737863468938034442719125609735348208390236824509165562438548206360830543746651008364405902743332677912115063273055948980924055387703 : Int) * 1) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (109552158880375521924490824737863468938034442719125609735348208390236824509165562438548206360830543746651008364405902743332677912115063273055948980924055387703 : Int) * 1 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G033082E0AtanSeries.lo) = N3.frac (109552158880375521924490824737863468938034442719125609735348208390236824509165562438548206360830543746651008364405902743332677912115063273055948980924055387703) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : ((0 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (109552158881579224951264312628100139066798886022721610196007012063279184392381089198304174579089689240906070385447689225522647242303049704096548606053398512073 : Int) * 1) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (109552158881579224951264312628100139066798886022721610196007012063279184392381089198304174579089689240906070385447689225522647242303049704096548606053398512073 : Int) * 1 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G033082E0AtanSeries.hi) = N3.frac (109552158881579224951264312628100139066798886022721610196007012063279184392381089198304174579089689240906070385447689225522647242303049704096548606053398512073) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G033082E0AtanShifted.lo = N3.frac (109552158880375521924490824737863468938034442719125609735348208390236824509165562438548206360830543746651008364405902743332677912115063273055948980924055387703) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f751842f86702548
  have hBridge17 : q11EdgeS002G033082E0AtanShifted.hi = N3.frac (109552158881579224951264312628100139066798886022721610196007012063279184392381089198304174579089689240906070385447689225522647242303049704096548606053398512073) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12ef81581dc8ba49
  have hInt18 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : (109552158880375521924490824737863468938034442719125609735348208390236824509165562438548206360830543746651008364405902743332677912115063273055948980924055387703 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (109552158880375521924490824737863468938034442719125609735348208390236824509165562438548206360830543746651008364405902743332677912115063273055948980924055387703 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G033082E0AtanSeries.lo) = q11EdgeS002G033082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (109552158881579224951264312628100139066798886022721610196007012063279184392381089198304174579089689240906070385447689225522647242303049704096548606053398512073 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (109552158881579224951264312628100139066798886022721610196007012063279184392381089198304174579089689240906070385447689225522647242303049704096548606053398512073 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G033082E0AtanSeries.hi) = q11EdgeS002G033082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G033082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_57b5e36be986259b : q11EdgeS002G033082E0AtanPositive.lo = N3.frac (37502548956826555785013741866843421520806483693955317086554726494410424758512576790288880743760341604108716876670294284634199773503097077941355951611483616427796100050860571) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ec5c7fc97b653cfe : q11EdgeS002G033082E0AtanPositive.hi = N3.frac (37502548956849514598364054207353072361173505689932944677349874106971274736764180829275507436194259402044641896414756040221884729670361763703786706055206730327782414866957797) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G033082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082E0AtanPositive_exact : atanP q11EdgeS002G033082E0AtanMagnitude = q11EdgeS002G033082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G033082E0AtanMagnitude q11EdgeS002G033082E0AtanReduced q11EdgeS002G033082E0AtanShifted q11EdgeS002G033082E0AtanPositive
    q11EdgeS002G033082E0AtanReduced_exact q11EdgeS002G033082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082E0AtanMagnitude = N3.frac (45876616752774401) (3811977832031250) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3811977832031250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3811977832031249 rfl
  have hInt7 : (1 : Int) * 3811977832031250 < (45876616752774401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42064638920743150 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G033082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G033082E0AtanShifted.lo = N3.frac (109552158880375521924490824737863468938034442719125609735348208390236824509165562438548206360830543746651008364405902743332677912115063273055948980924055387703) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f751842f86702548
  have hBridge24 : q11EdgeS002G033082E0AtanShifted.hi = N3.frac (109552158881579224951264312628100139066798886022721610196007012063279184392381089198304174579089689240906070385447689225522647242303049704096548606053398512073) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12ef81581dc8ba49
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((385 * 2 ^ 520 : Nat) : Int) - (109552158881579224951264312628100139066798886022721610196007012063279184392381089198304174579089689240906070385447689225522647242303049704096548606053398512073 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (37502548956826555785013741866843421520806483693955317086554726494410424758512576790288880743760341604108716876670294284634199773503097077941355951611483616427796100050860571 : Int) * 100000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G033082E0AtanShifted.hi) = N3.frac (37502548956826555785013741866843421520806483693955317086554726494410424758512576790288880743760341604108716876670294284634199773503097077941355951611483616427796100050860571) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt42 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt43 : ((314159265358979323847 : Int) * ((385 * 2 ^ 520 : Nat) : Int) - (109552158880375521924490824737863468938034442719125609735348208390236824509165562438548206360830543746651008364405902743332677912115063273055948980924055387703 : Int) * 200000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (37502548956849514598364054207353072361173505689932944677349874106971274736764180829275507436194259402044641896414756040221884729670361763703786706055206730327782414866957797 : Int) * 200000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G033082E0AtanShifted.lo) = N3.frac (37502548956849514598364054207353072361173505689932944677349874106971274736764180829275507436194259402044641896414756040221884729670361763703786706055206730327782414866957797) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G033082E0AtanPositive.lo = N3.frac (37502548956826555785013741866843421520806483693955317086554726494410424758512576790288880743760341604108716876670294284634199773503097077941355951611483616427796100050860571) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_57b5e36be986259b
  have hBridge46 : q11EdgeS002G033082E0AtanPositive.hi = N3.frac (37502548956849514598364054207353072361173505689932944677349874106971274736764180829275507436194259402044641896414756040221884729670361763703786706055206730327782414866957797) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec5c7fc97b653cfe
  have hInt47 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (37502548956826555785013741866843421520806483693955317086554726494410424758512576790288880743760341604108716876670294284634199773503097077941355951611483616427796100050860571 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (37502548956826555785013741866843421520806483693955317086554726494410424758512576790288880743760341604108716876670294284634199773503097077941355951611483616427796100050860571 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G033082E0AtanShifted.hi) = q11EdgeS002G033082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt52 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt53 : (37502548956849514598364054207353072361173505689932944677349874106971274736764180829275507436194259402044641896414756040221884729670361763703786706055206730327782414866957797 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (37502548956849514598364054207353072361173505689932944677349874106971274736764180829275507436194259402044641896414756040221884729670361763703786706055206730327782414866957797 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G033082E0AtanShifted.lo) = q11EdgeS002G033082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G033082E0AtanValue_exact : atanI q11EdgeS002G033082E0AtanArgument = q11EdgeS002G033082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G033082E0AtanArgument q11EdgeS002G033082E0AtanMagnitude q11EdgeS002G033082E0AtanPositive q11EdgeS002G033082E0AtanValue
    q11EdgeS002G033082E0AtanMagnitude_exact q11EdgeS002G033082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082E0AtanArgument = N3.frac (45876616752774401) (3811977832031250) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3811977832031250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3811977832031249 rfl
  have hInt7 : (0 : Int) * 3811977832031250 ≤ (45876616752774401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45876616752774401 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G033082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G033082E0AtanPositive.lo = N3.frac (37502548956826555785013741866843421520806483693955317086554726494410424758512576790288880743760341604108716876670294284634199773503097077941355951611483616427796100050860571) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_57b5e36be986259b
  have hBridge10 : q11EdgeS002G033082E0AtanPositive.hi = N3.frac (37502548956849514598364054207353072361173505689932944677349874106971274736764180829275507436194259402044641896414756040221884729670361763703786706055206730327782414866957797) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec5c7fc97b653cfe
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1635957646817 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) ≤ (37502548956826555785013741866843421520806483693955317086554726494410424758512576790288880743760341604108716876670294284634199773503097077941355951611483616427796100050860571 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18358373924408235099513993418615623702822319455700975218679410142060128293978441847506939447184221866835587897925120597013301479266709725618967340376625939146262809826820096 rfl
  have hInt13 : (37502548956826555785013741866843421520806483693955317086554726494410424758512576790288880743760341604108716876670294284634199773503097077941355951611483616427796100050860571 : Int) * 1099511627776 < ((1635957646817 : Int)+1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6846733756392057299587567246956889769245824298830623660341933392280101938337552225094240263725240143226239569857091949757671396136607800891662322061569260853737190173179903 rfl
  have hBridge14 : (rdn q11EdgeS002G033082E0AtanPositive.lo) = N3.frac (1635957646817) 1099511627776 := root129_rdn_cert (1635957646817 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt16 : ((1635957646819 : Int)-1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) < (37502548956849514598364054207353072361173505689932944677349874106971274736764180829275507436194259402044641896414756040221884729670361763703786706055206730327782414866957797 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18396748482215224332199013682393794297712012535071361988638410045275253450864527868173621057781131264291844877337057705178733371954762644010084027947835406716909856564969471 rfl
  have hInt17 : (37502548956849514598364054207353072361173505689932944677349874106971274736764180829275507436194259402044641896414756040221884729670361763703786706055206730327782414866957797 : Int) * 1099511627776 ≤ (1635957646819 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6808359198585068066902546983178719174356131219460236890382933489064976781451466204427558653128330745769982590445154841592239503448554882500545634490359793283090143435030528 rfl
  have hBridge18 : (rup q11EdgeS002G033082E0AtanPositive.hi) = N3.frac (1635957646819) 1099511627776 := root129_rup_cert (1635957646819 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G033082E0AtanValue.lo = N3.frac (1635957646817) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G033082E0AtanValue.hi = N3.frac (1635957646819) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1635957646817 : Int) * 1099511627776 = (1635957646817 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G033082E0AtanPositive.lo) = q11EdgeS002G033082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1635957646819 : Int) * 1099511627776 = (1635957646819 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G033082E0AtanPositive.hi) = q11EdgeS002G033082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G033082E0 : EV := ⟨⟨((-234509003 : Rat) / 34359738368), ((-3752143869 : Rat) / 549755813888)⟩, ⟨((960432988605 : Rat) / 1099511627776), ((1920865977509 : Rat) / 2199023255552)⟩, ⟨((1635957646817 : Rat) / 1099511627776), ((1635957646819 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G033082E0AtU_exact : edge q11EdgeS002G033082E0U q11EdgeS002G033082Y = q11EdgeS002G033082E0 := by
  refine q11Edge082_exact q11EdgeS002G033082E0U q11EdgeS002G033082Y q11EdgeS002G033082E0LogArgument q11EdgeS002G033082E0AtanArgument q11EdgeS002G033082E0LogValue q11EdgeS002G033082E0AtanValue q11EdgeS002G033082E0
    q11EdgeS002G033082E0LogArgument_exact q11EdgeS002G033082E0AtanArgument_exact q11EdgeS002G033082E0LogValue_exact q11EdgeS002G033082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082E0U = N3.frac (45876616752774401) (19218764272370000) := rfl
  have hBridge5 : q11EdgeS002G033082Y = N3.frac (3049582265625) (15375011417896) := rfl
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
  have hInt17 : 0 < (19218764272370000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19218764272369999 rfl
  have hInt18 : (0 : Int) * 19218764272370000 ≤ (45876616752774401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45876616752774401 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G033082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15375011417896 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15375011417895 rfl
  have hInt22 : (0 : Int) * 15375011417896 ≤ (3049582265625 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3049582265625 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G033082E0LogValue.lo = N3.frac (960432988605) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G033082E0LogValue.hi = N3.frac (1920865977509) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (960432988605 : Int) * (1099511627776 : Int) = (960432988605 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082E0LogValue.lo) = N3.frac (960432988605) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1920865977509 : Int) * (2199023255552 : Int) = (1920865977509 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082E0LogValue.hi) = N3.frac (1920865977509) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G033082E0AtanValue.lo = N3.frac (1635957646817) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G033082E0AtanValue.hi = N3.frac (1635957646819) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((960432988605 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-139078639171 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082E0LogValue.lo) - (1 : Rat)) = N3.frac (-139078639171) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (21131254788956770921349120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (45876616752774401 : Int) * (-139078639171 : Int) * (21131254788956770921349120000 : Int) = (-6380457427745364629844661571 : Int) * 19218764272370000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G033082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082E0LogValue.lo) - (1 : Rat))) = N3.frac (-6380457427745364629844661571) (21131254788956770921349120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1300384910089647441313792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3049582265625 : Int) * (1635957646817 : Int) * (1300384910089647441313792 : Int) = (383768263618979263828125 : Int) * 15375011417896 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G033082Y * q11EdgeS002G033082E0AtanValue.lo) = N3.frac (383768263618979263828125) (1300384910089647441313792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (21131254788956770921349120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1300384910089647441313792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (21131254788956770921349120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-6380457427745364629844661571 : Int) * 1300384910089647441313792 + (383768263618979263828125 : Int) * 21131254788956770921349120000) * (21131254788956770921349120000 : Int) = (-144223143936951592637630321 : Int) * 21131254788956770921349120000 * 1300384910089647441313792 := rfl
  have hBridge57 : ((q11EdgeS002G033082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082E0AtanValue.lo)) = N3.frac (-144223143936951592637630321) (21131254788956770921349120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1920865977509 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-278157278043 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082E0LogValue.hi) - (1 : Rat)) = N3.frac (-278157278043) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (42262509577913541842698240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (45876616752774401 : Int) * (-278157278043 : Int) * (42262509577913541842698240000 : Int) = (-12760914841773620850609777243 : Int) * 19218764272370000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G033082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082E0LogValue.hi) - (1 : Rat))) = N3.frac (-12760914841773620850609777243) (42262509577913541842698240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (16905003831165416737079296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (3049582265625 : Int) * (1635957646819 : Int) * (16905003831165416737079296 : Int) = (4988987427052829594296875 : Int) * 15375011417896 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G033082Y * q11EdgeS002G033082E0AtanValue.hi) = N3.frac (4988987427052829594296875) (16905003831165416737079296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (42262509577913541842698240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (16905003831165416737079296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (42262509577913541842698240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-12760914841773620850609777243 : Int) * 16905003831165416737079296 + (4988987427052829594296875 : Int) * 42262509577913541842698240000) * (42262509577913541842698240000 : Int) = (-288446274141546864867589743 : Int) * 42262509577913541842698240000 * 16905003831165416737079296 := rfl
  have hBridge77 : ((q11EdgeS002G033082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082E0AtanValue.hi)) = N3.frac (-288446274141546864867589743) (42262509577913541842698240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (21131254788956770921349120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-7504288096 : Int) * 21131254788956770921349120000 ≤ (-144223143936951592637630321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13221297547362581922032123904 rfl
  have hInt80 : (-144223143936951592637630321 : Int) * 1099511627776 < ((-7504288096 : Int)+1) * 21131254788956770921349120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7909957241594188999316996095 rfl
  have hBridge81 : (rdn ((q11EdgeS002G033082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082E0AtanValue.lo))) = N3.frac (-7504288096) 1099511627776 := root129_rdn_cert (-7504288096 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (42262509577913541842698240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-7504287738 : Int)-1) * 42262509577913541842698240000 < (-288446274141546864867589743 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37612126831070764077187858431 rfl
  have hInt84 : (-288446274141546864867589743 : Int) * 1099511627776 ≤ (-7504287738 : Int) * 42262509577913541842698240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4650382746842777765510381568 rfl
  have hBridge85 : (rup ((q11EdgeS002G033082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082E0AtanValue.hi))) = N3.frac (-7504287738) 1099511627776 := root129_rup_cert (-7504287738 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G033082E0.g.lo = N3.frac (-234509003) (34359738368) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-7504288096 : Int) * 34359738368 = (-234509003 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G033082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082E0AtanValue.lo))) = q11EdgeS002G033082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G033082E0.g.hi = N3.frac (-3752143869) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-7504287738 : Int) * 549755813888 = (-3752143869 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G033082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082E0AtanValue.hi))) = q11EdgeS002G033082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G033082E0.l.lo = N3.frac (960432988605) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (960432988605 : Int) * 1099511627776 = (960432988605 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082E0LogValue.lo) = q11EdgeS002G033082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G033082E0.l.hi = N3.frac (1920865977509) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1920865977509 : Int) * 2199023255552 = (1920865977509 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082E0LogValue.hi) = q11EdgeS002G033082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G033082E0.a.lo = N3.frac (1635957646817) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1635957646817 : Int) * 1099511627776 = (1635957646817 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G033082E0AtanValue.lo = q11EdgeS002G033082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G033082E0.a.hi = N3.frac (1635957646819) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1635957646819 : Int) * 1099511627776 = (1635957646819 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G033082E0AtanValue.hi = q11EdgeS002G033082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G033082E0_exact : edge (q11EdgeS002G033082X) q11EdgeS002G033082Y = q11EdgeS002G033082E0 := by
  rw [q11EdgeS002G033082E0U_exact]
  exact q11EdgeS002G033082E0AtU_exact

end Li2Lean.P0.Q11Data
end
