/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G029.Coordinates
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
def q11EdgeS002G029082E2U : Rat := ((7639879690800051161 : Rat) / 19669665174960445000)
def q11EdgeS002G029082E2LogArgument : Rat := ((72544773779939507685925347040217447921 : Rat) / 386895728095051713413007314598025000000)
def q11EdgeS002G029082E2AtanArgument : Rat := ((7639879690800051161 : Rat) / 3765237321875000000)
theorem q11EdgeS002G029082E2U_exact : q11EdgeS002G029082X - 2 = q11EdgeS002G029082E2U := by
  have hBridge1 : q11EdgeS002G029082X = N3.frac (46979210040720941161) (19669665174960445000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46979210040720941161 : Int) * 1 - (2 : Int) * 19669665174960445000) * (19669665174960445000 : Int) = (7639879690800051161 : Int) * 19669665174960445000 * 1 := rfl
  have hBridge7 : (q11EdgeS002G029082X - (2 : Rat)) = N3.frac (7639879690800051161) (19669665174960445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G029082E2U = N3.frac (7639879690800051161) (19669665174960445000) := rfl
  have hInt9 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7639879690800051161 : Int) * 19669665174960445000 = (7639879690800051161 : Int) * 19669665174960445000 := rfl
  have hBridge12 : (q11EdgeS002G029082X - (2 : Rat)) = q11EdgeS002G029082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G029082E2LogArgument_exact : q11EdgeS002G029082E2U ^ 2 + q11EdgeS002G029082Y ^ 2 = q11EdgeS002G029082E2LogArgument := by
  have hBridge1 : q11EdgeS002G029082E2U = N3.frac (7639879690800051161) (19669665174960445000) := rfl
  have hInt2 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7639879690800051161 : Int) * (7639879690800051161 : Int) * (386895728095051713413007314598025000000 : Int) = (58367761689899085332409722040217447921 : Int) * 19669665174960445000 * 19669665174960445000 := rfl
  have hBridge6 : (q11EdgeS002G029082E2U * q11EdgeS002G029082E2U) = N3.frac (58367761689899085332409722040217447921) (386895728095051713413007314598025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082E2U ^ 2) = (q11EdgeS002G029082E2U * q11EdgeS002G029082E2U) := pow_two q11EdgeS002G029082E2U
  have hBridge8 : (q11EdgeS002G029082E2U ^ 2) = N3.frac (58367761689899085332409722040217447921) (386895728095051713413007314598025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082Y = N3.frac (753047464375000) (3933933034992089) := rfl
  have hInt10 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15475829123802068536520292583921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (753047464375000 : Int) * (753047464375000 : Int) * (15475829123802068536520292583921 : Int) = (567080483601616894140625000000 : Int) * 3933933034992089 * 3933933034992089 := rfl
  have hBridge14 : (q11EdgeS002G029082Y * q11EdgeS002G029082Y) = N3.frac (567080483601616894140625000000) (15475829123802068536520292583921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G029082Y ^ 2) = (q11EdgeS002G029082Y * q11EdgeS002G029082Y) := pow_two q11EdgeS002G029082Y
  have hBridge16 : (q11EdgeS002G029082Y ^ 2) = N3.frac (567080483601616894140625000000) (15475829123802068536520292583921) := hBridge15.trans hBridge14
  have hInt17 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15475829123802068536520292583921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((58367761689899085332409722040217447921 : Int) * 15475829123802068536520292583921 + (567080483601616894140625000000 : Int) * 386895728095051713413007314598025000000) * (386895728095051713413007314598025000000 : Int) = (72544773779939507685925347040217447921 : Int) * 386895728095051713413007314598025000000 * 15475829123802068536520292583921 := rfl
  have hBridge21 : ((q11EdgeS002G029082E2U ^ 2) + (q11EdgeS002G029082Y ^ 2)) = N3.frac (72544773779939507685925347040217447921) (386895728095051713413007314598025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G029082E2LogArgument = N3.frac (72544773779939507685925347040217447921) (386895728095051713413007314598025000000) := rfl
  have hInt23 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72544773779939507685925347040217447921 : Int) * 386895728095051713413007314598025000000 = (72544773779939507685925347040217447921 : Int) * 386895728095051713413007314598025000000 := rfl
  have hBridge26 : ((q11EdgeS002G029082E2U ^ 2) + (q11EdgeS002G029082Y ^ 2)) = q11EdgeS002G029082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G029082E2AtanArgument_exact : q11EdgeS002G029082E2U / q11EdgeS002G029082Y = q11EdgeS002G029082E2AtanArgument := by
  have hBridge1 : q11EdgeS002G029082E2U = N3.frac (7639879690800051161) (19669665174960445000) := rfl
  have hBridge2 : q11EdgeS002G029082Y = N3.frac (753047464375000) (3933933034992089) := rfl
  have hInt3 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (753047464375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7639879690800051161 : Int) * 3933933034992089 * (3765237321875000000 : Int) = (7639879690800051161 : Int) * 19669665174960445000 * (753047464375000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G029082E2U / q11EdgeS002G029082Y) = N3.frac (7639879690800051161) (3765237321875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G029082E2AtanArgument = N3.frac (7639879690800051161) (3765237321875000000) := rfl
  have hInt10 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7639879690800051161 : Int) * 3765237321875000000 = (7639879690800051161 : Int) * 3765237321875000000 := rfl
  have hBridge13 : (q11EdgeS002G029082E2U / q11EdgeS002G029082Y) = q11EdgeS002G029082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G029082E2LogK : Int := -2
def q11EdgeS002G029082E2LogDown : Rat := ((824654463859 : Rat) / 1099511627776)
def q11EdgeS002G029082E2LogUp : Rat := ((206163615965 : Rat) / 274877906944)
def q11EdgeS002G029082E2LogY : Rat := ((-274857163917 : Rat) / 1924166091635)
theorem q11EdgeS002G029082E2LogK_exact : logRed q11EdgeS002G029082E2LogArgument = q11EdgeS002G029082E2LogK := by
  have hBridge1 : q11EdgeS002G029082E2LogArgument = N3.frac (72544773779939507685925347040217447921) (386895728095051713413007314598025000000) := rfl
  have hInt2 : (386895728095051713413007314598025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11810804703180198279030495008343449519 : Int) * 72544773779939507685925347040217447921 + (2214581586542494192457129428212658475 : Int) * 386895728095051713413007314598025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G029082E2LogArgument.num = (72544773779939507685925347040217447921 : Int) ∧ q11EdgeS002G029082E2LogArgument.den = (386895728095051713413007314598025000000 : Nat) := N3.canonical hInt2 (-11810804703180198279030495008343449519) (2214581586542494192457129428212658475) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 125 ≤ 72544773779939507685925347040217447921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (72544773779939507685925347040217447921 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 72544773779939507685925347040217447921 = 125 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 386895728095051713413007314598025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (386895728095051713413007314598025000000 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 386895728095051713413007314598025000000 = 128 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48361966011881464176625914324753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (72544773779939507685925347040217447921 : Int) * 8 * (48361966011881464176625914324753125000 : Int) = (72544773779939507685925347040217447921 : Int) * 386895728095051713413007314598025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G029082E2LogArgument / pow2z (-3 : Int)) = N3.frac (72544773779939507685925347040217447921) (48361966011881464176625914324753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt41 : 0 < (48361966011881464176625914324753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48361966011881464176625914324753124999 rfl
  have hInt42 : (4 : Int) * 48361966011881464176625914324753125000 < (72544773779939507685925347040217447921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24186457292292666351272383821639843762 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G029082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (125 : Int) - 128 = -3 := rfl
  have he : (Nat.log2 q11EdgeS002G029082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G029082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 72544773779939507685925347040217447921 : Int) - (Nat.log2 386895728095051713413007314598025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS002G029082E2LogArgument (-3) he hBridge43
theorem q11EdgeS002G029082E2LogDown_exact : rdn (q11EdgeS002G029082E2LogArgument / pow2z q11EdgeS002G029082E2LogK) = q11EdgeS002G029082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS002G029082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G029082E2LogK]
  have hBridge9 : pow2z q11EdgeS002G029082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G029082E2LogArgument = N3.frac (72544773779939507685925347040217447921) (386895728095051713413007314598025000000) := rfl
  have hInt11 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (96723932023762928353251828649506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (72544773779939507685925347040217447921 : Int) * 4 * (96723932023762928353251828649506250000 : Int) = (72544773779939507685925347040217447921 : Int) * 386895728095051713413007314598025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS002G029082E2LogArgument / pow2z q11EdgeS002G029082E2LogK) = N3.frac (72544773779939507685925347040217447921) (96723932023762928353251828649506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (96723932023762928353251828649506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (824654463859 : Int) * 96723932023762928353251828649506250000 ≤ (72544773779939507685925347040217447921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32393981693124774837277281795598303696 rfl
  have hInt19 : (72544773779939507685925347040217447921 : Int) * 1099511627776 < ((824654463859 : Int)+1) * 96723932023762928353251828649506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64329950330638153515974546853907946303 rfl
  have hBridge20 : (rdn (q11EdgeS002G029082E2LogArgument / pow2z q11EdgeS002G029082E2LogK)) = N3.frac (824654463859) 1099511627776 := root129_rdn_cert (824654463859 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS002G029082E2LogDown = N3.frac (824654463859) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (824654463859 : Int) * 1099511627776 = (824654463859 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS002G029082E2LogArgument / pow2z q11EdgeS002G029082E2LogK)) = q11EdgeS002G029082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS002G029082E2LogUp_exact : rup (q11EdgeS002G029082E2LogArgument / pow2z q11EdgeS002G029082E2LogK) = q11EdgeS002G029082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS002G029082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G029082E2LogK]
  have hBridge16 : pow2z q11EdgeS002G029082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS002G029082E2LogArgument = N3.frac (72544773779939507685925347040217447921) (386895728095051713413007314598025000000) := rfl
  have hInt18 : (386895728095051713413007314598025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (96723932023762928353251828649506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (72544773779939507685925347040217447921 : Int) * 4 * (96723932023762928353251828649506250000 : Int) = (72544773779939507685925347040217447921 : Int) * 386895728095051713413007314598025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G029082E2LogArgument / pow2z q11EdgeS002G029082E2LogK) = N3.frac (72544773779939507685925347040217447921) (96723932023762928353251828649506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (96723932023762928353251828649506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((824654463860 : Int)-1) * 96723932023762928353251828649506250000 < (72544773779939507685925347040217447921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32393981693124774837277281795598303695 rfl
  have hInt26 : (72544773779939507685925347040217447921 : Int) * 1099511627776 ≤ (824654463860 : Int) * 96723932023762928353251828649506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64329950330638153515974546853907946304 rfl
  have hBridge27 : (rup (q11EdgeS002G029082E2LogArgument / pow2z q11EdgeS002G029082E2LogK)) = N3.frac (824654463860) 1099511627776 := root129_rup_cert (824654463860 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS002G029082E2LogUp = N3.frac (206163615965) (274877906944) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (824654463860 : Int) * 274877906944 = (206163615965 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS002G029082E2LogArgument / pow2z q11EdgeS002G029082E2LogK)) = q11EdgeS002G029082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS002G029082E2LogY_exact : logCoordinate q11EdgeS002G029082E2LogDown = q11EdgeS002G029082E2LogY := by
  have hBridge1 : q11EdgeS002G029082E2LogDown = N3.frac (824654463859) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((824654463859 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-274857163917 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G029082E2LogDown - (1 : Rat)) = N3.frac (-274857163917) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((824654463859 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1924166091635 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G029082E2LogDown + (1 : Rat)) = N3.frac (1924166091635) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1924166091635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1924166091635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-274857163917 : Int) * 1099511627776 * (1924166091635 : Int) = (-274857163917 : Int) * 1099511627776 * (1924166091635 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G029082E2LogDown - (1 : Rat)) / (q11EdgeS002G029082E2LogDown + (1 : Rat))) = N3.frac (-274857163917) (1924166091635) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G029082E2LogDown = ((q11EdgeS002G029082E2LogDown - (1 : Rat)) / (q11EdgeS002G029082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G029082E2LogDown = N3.frac (-274857163917) (1924166091635) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G029082E2LogY = N3.frac (-274857163917) (1924166091635) := rfl
  have hInt23 : (1924166091635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1924166091635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-274857163917 : Int) * 1924166091635 = (-274857163917 : Int) * 1924166091635 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G029082E2LogDown = q11EdgeS002G029082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G029082E2LogH0 : Rat := ((7705460176986719410060177581845015485169028389406308646674523075429859858219382156583446723274428416494891068980585726786724 : Rat) / 7652762862465402556882572197054573874723282092049948297723044373600025380823241910341402121437028314501502349711153701171875)
def q11EdgeS002G029082E2LogH1 : Rat := ((2092645272848000634214374605116897848789175372927344343346809040264624374624568108935317639614142923 : Rat) / 6200895271987737918861039173090688151623859674353835988043626758240777508895498064136692764637890625)
def q11EdgeS002G029082E2LogH2 : Rat := ((113308560922880387813697596931670336523879708625363131153782482781769914144 : Rat) / 558274803858405794435753394101436699056204244086118665485066953605468421875)
def q11EdgeS002G029082E2LogH3 : Rat := ((153219634290321424865564434428759639604302516913447 : Rat) / 1055506600579612787713856575798388566636438251348125)
def q11EdgeS002G029082E2LogH4 : Rat := ((41406484775185492847751476 : Rat) / 366539099671593210480349275)
def q11EdgeS002G029082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G029082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G029082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G029082E2LogP1 : Rat := ((75546460556496606782889 : Rat) / 3702415148197911216973225)
def q11EdgeS002G029082E2LogP2 : Rat := ((5707267702614297598606978406749379362383186321 : Rat) / 13707877929605360879400734750628422943330366900625)
def q11EdgeS002G029082E2LogP3 : Rat := ((431163874380918039467689195057094361972242715726275778738936881661369 : Rat) / 50752254896218708585068490372857881732382204007828969589551541236860765625)
def q11EdgeS002G029082E2LogP4 : Rat := ((32572904629304282492268897644958603645926270322248549527452368933408999537663046160601515041 : Rat) / 187905917332961755117001187063354186412844232556176848122534144189114469966530244367778568625390625)
def q11EdgeS002G029082E2LogP5 : Rat := ((2460767654788261704401382665723222546863584091670128567259115238298017476311685724722728531021863444401610354933449 : Rat) / 695705714769582050625688381550415806793025644731813481611185852145456852802112900940127465585184392227409304519195791015625)
def q11EdgeS002G029082E2LogP6 : Rat := ((185902286571164071291846095129424935887027837535642169502801964192347281922131125027371730018730009743433416142707121119592053537586954161 : Rat) / 2575791377050755878530726879487593248419039780569964821062073528351610358036098976414812786796119876082351217192103957546721059420178542461181640625)
theorem q11EdgeS002G029082E2LogH6_exact : hsum (q11EdgeS002G029082E2LogY ^ 2) 6 0 = q11EdgeS002G029082E2LogH6 := by
  have hBridge1 : q11EdgeS002G029082E2LogY = N3.frac (-274857163917) (1924166091635) := rfl
  have hInt2 : (1924166091635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924166091635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3702415148197911216973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274857163917 : Int) * (-274857163917 : Int) * (3702415148197911216973225 : Int) = (75546460556496606782889 : Int) * 1924166091635 * 1924166091635 := rfl
  have hBridge6 : (q11EdgeS002G029082E2LogY * q11EdgeS002G029082E2LogY) = N3.frac (75546460556496606782889) (3702415148197911216973225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082E2LogY ^ 2) = (q11EdgeS002G029082E2LogY * q11EdgeS002G029082E2LogY) := pow_two q11EdgeS002G029082E2LogY
  have hBridge8 : (q11EdgeS002G029082E2LogY ^ 2) = N3.frac (75546460556496606782889) (3702415148197911216973225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G029082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G029082E2LogH5_exact : hsum (q11EdgeS002G029082E2LogY ^ 2) 5 1 = q11EdgeS002G029082E2LogH5 := by
  have hBridge1 : q11EdgeS002G029082E2LogY = N3.frac (-274857163917) (1924166091635) := rfl
  have hInt2 : (1924166091635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924166091635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3702415148197911216973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274857163917 : Int) * (-274857163917 : Int) * (3702415148197911216973225 : Int) = (75546460556496606782889 : Int) * 1924166091635 * 1924166091635 := rfl
  have hBridge6 : (q11EdgeS002G029082E2LogY * q11EdgeS002G029082E2LogY) = N3.frac (75546460556496606782889) (3702415148197911216973225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082E2LogY ^ 2) = (q11EdgeS002G029082E2LogY * q11EdgeS002G029082E2LogY) := pow_two q11EdgeS002G029082E2LogY
  have hBridge8 : (q11EdgeS002G029082E2LogY ^ 2) = N3.frac (75546460556496606782889) (3702415148197911216973225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3702415148197911216973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75546460556496606782889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3702415148197911216973225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G029082E2LogY ^ 2) * q11EdgeS002G029082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G029082E2LogY ^ 2) * q11EdgeS002G029082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G029082E2LogY ^ 2) * q11EdgeS002G029082E2LogH6)) = q11EdgeS002G029082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082E2LogY ^ 2) 5 0 q11EdgeS002G029082E2LogH6 q11EdgeS002G029082E2LogH5 q11EdgeS002G029082E2LogH6_exact hBridge32
theorem q11EdgeS002G029082E2LogH4_exact : hsum (q11EdgeS002G029082E2LogY ^ 2) 4 2 = q11EdgeS002G029082E2LogH4 := by
  have hBridge1 : q11EdgeS002G029082E2LogY = N3.frac (-274857163917) (1924166091635) := rfl
  have hInt2 : (1924166091635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924166091635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3702415148197911216973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274857163917 : Int) * (-274857163917 : Int) * (3702415148197911216973225 : Int) = (75546460556496606782889 : Int) * 1924166091635 * 1924166091635 := rfl
  have hBridge6 : (q11EdgeS002G029082E2LogY * q11EdgeS002G029082E2LogY) = N3.frac (75546460556496606782889) (3702415148197911216973225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082E2LogY ^ 2) = (q11EdgeS002G029082E2LogY * q11EdgeS002G029082E2LogY) := pow_two q11EdgeS002G029082E2LogY
  have hBridge8 : (q11EdgeS002G029082E2LogY ^ 2) = N3.frac (75546460556496606782889) (3702415148197911216973225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082E2LogH4 = N3.frac (41406484775185492847751476) (366539099671593210480349275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3702415148197911216973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40726566630177023386705475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75546460556496606782889 : Int) * (1 : Int) * (40726566630177023386705475 : Int) = (75546460556496606782889 : Int) * 3702415148197911216973225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G029082E2LogY ^ 2) * q11EdgeS002G029082E2LogH5) = N3.frac (75546460556496606782889) (40726566630177023386705475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40726566630177023386705475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (366539099671593210480349275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40726566630177023386705475 + (75546460556496606782889 : Int) * 9) * (366539099671593210480349275 : Int) = (41406484775185492847751476 : Int) * 9 * 40726566630177023386705475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G029082E2LogY ^ 2) * q11EdgeS002G029082E2LogH5)) = N3.frac (41406484775185492847751476) (366539099671593210480349275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (366539099671593210480349275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (366539099671593210480349275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41406484775185492847751476 : Int) * 366539099671593210480349275 = (41406484775185492847751476 : Int) * 366539099671593210480349275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G029082E2LogY ^ 2) * q11EdgeS002G029082E2LogH5)) = q11EdgeS002G029082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082E2LogY ^ 2) 4 1 q11EdgeS002G029082E2LogH5 q11EdgeS002G029082E2LogH4 q11EdgeS002G029082E2LogH5_exact hBridge32
theorem q11EdgeS002G029082E2LogH3_exact : hsum (q11EdgeS002G029082E2LogY ^ 2) 3 3 = q11EdgeS002G029082E2LogH3 := by
  have hBridge1 : q11EdgeS002G029082E2LogY = N3.frac (-274857163917) (1924166091635) := rfl
  have hInt2 : (1924166091635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924166091635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3702415148197911216973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274857163917 : Int) * (-274857163917 : Int) * (3702415148197911216973225 : Int) = (75546460556496606782889 : Int) * 1924166091635 * 1924166091635 := rfl
  have hBridge6 : (q11EdgeS002G029082E2LogY * q11EdgeS002G029082E2LogY) = N3.frac (75546460556496606782889) (3702415148197911216973225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082E2LogY ^ 2) = (q11EdgeS002G029082E2LogY * q11EdgeS002G029082E2LogY) := pow_two q11EdgeS002G029082E2LogY
  have hBridge8 : (q11EdgeS002G029082E2LogY ^ 2) = N3.frac (75546460556496606782889) (3702415148197911216973225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082E2LogH3 = N3.frac (153219634290321424865564434428759639604302516913447) (1055506600579612787713856575798388566636438251348125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082E2LogH4 = N3.frac (41406484775185492847751476) (366539099671593210480349275) := rfl
  have hInt19 : (3702415148197911216973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (366539099671593210480349275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (150786657225658969673408082256912652376634035906875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75546460556496606782889 : Int) * (41406484775185492847751476 : Int) * (150786657225658969673408082256912652376634035906875 : Int) = (347568152094636456022336024549569603952640143796 : Int) * 3702415148197911216973225 * 366539099671593210480349275 := rfl
  have hBridge23 : ((q11EdgeS002G029082E2LogY ^ 2) * q11EdgeS002G029082E2LogH4) = N3.frac (347568152094636456022336024549569603952640143796) (150786657225658969673408082256912652376634035906875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (150786657225658969673408082256912652376634035906875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1055506600579612787713856575798388566636438251348125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 150786657225658969673408082256912652376634035906875 + (347568152094636456022336024549569603952640143796 : Int) * 7) * (1055506600579612787713856575798388566636438251348125 : Int) = (153219634290321424865564434428759639604302516913447 : Int) * 7 * 150786657225658969673408082256912652376634035906875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G029082E2LogY ^ 2) * q11EdgeS002G029082E2LogH4)) = N3.frac (153219634290321424865564434428759639604302516913447) (1055506600579612787713856575798388566636438251348125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1055506600579612787713856575798388566636438251348125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1055506600579612787713856575798388566636438251348125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (153219634290321424865564434428759639604302516913447 : Int) * 1055506600579612787713856575798388566636438251348125 = (153219634290321424865564434428759639604302516913447 : Int) * 1055506600579612787713856575798388566636438251348125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G029082E2LogY ^ 2) * q11EdgeS002G029082E2LogH4)) = q11EdgeS002G029082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082E2LogY ^ 2) 3 2 q11EdgeS002G029082E2LogH4 q11EdgeS002G029082E2LogH3 q11EdgeS002G029082E2LogH4_exact hBridge32
theorem q11EdgeS002G029082E2LogH2_exact : hsum (q11EdgeS002G029082E2LogY ^ 2) 2 4 = q11EdgeS002G029082E2LogH2 := by
  have hBridge1 : q11EdgeS002G029082E2LogY = N3.frac (-274857163917) (1924166091635) := rfl
  have hInt2 : (1924166091635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924166091635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3702415148197911216973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274857163917 : Int) * (-274857163917 : Int) * (3702415148197911216973225 : Int) = (75546460556496606782889 : Int) * 1924166091635 * 1924166091635 := rfl
  have hBridge6 : (q11EdgeS002G029082E2LogY * q11EdgeS002G029082E2LogY) = N3.frac (75546460556496606782889) (3702415148197911216973225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082E2LogY ^ 2) = (q11EdgeS002G029082E2LogY * q11EdgeS002G029082E2LogY) := pow_two q11EdgeS002G029082E2LogY
  have hBridge8 : (q11EdgeS002G029082E2LogY ^ 2) = N3.frac (75546460556496606782889) (3702415148197911216973225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082E2LogH2 = N3.frac (113308560922880387813697596931670336523879708625363131153782482781769914144) (558274803858405794435753394101436699056204244086118665485066953605468421875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082E2LogH3 = N3.frac (153219634290321424865564434428759639604302516913447) (1055506600579612787713856575798388566636438251348125) := rfl
  have hInt19 : (3702415148197911216973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1055506600579612787713856575798388566636438251348125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (558274803858405794435753394101436699056204244086118665485066953605468421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75546460556496606782889 : Int) * (153219634290321424865564434428759639604302516913447 : Int) * (558274803858405794435753394101436699056204244086118665485066953605468421875 : Int) = (1653600151199228926546918111382996712638859808139398056769092060676229769 : Int) * 3702415148197911216973225 * 1055506600579612787713856575798388566636438251348125 := rfl
  have hBridge23 : ((q11EdgeS002G029082E2LogY ^ 2) * q11EdgeS002G029082E2LogH3) = N3.frac (1653600151199228926546918111382996712638859808139398056769092060676229769) (558274803858405794435753394101436699056204244086118665485066953605468421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (558274803858405794435753394101436699056204244086118665485066953605468421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (558274803858405794435753394101436699056204244086118665485066953605468421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 558274803858405794435753394101436699056204244086118665485066953605468421875 + (1653600151199228926546918111382996712638859808139398056769092060676229769 : Int) * 5) * (558274803858405794435753394101436699056204244086118665485066953605468421875 : Int) = (113308560922880387813697596931670336523879708625363131153782482781769914144 : Int) * 5 * 558274803858405794435753394101436699056204244086118665485066953605468421875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G029082E2LogY ^ 2) * q11EdgeS002G029082E2LogH3)) = N3.frac (113308560922880387813697596931670336523879708625363131153782482781769914144) (558274803858405794435753394101436699056204244086118665485066953605468421875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (558274803858405794435753394101436699056204244086118665485066953605468421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (558274803858405794435753394101436699056204244086118665485066953605468421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (113308560922880387813697596931670336523879708625363131153782482781769914144 : Int) * 558274803858405794435753394101436699056204244086118665485066953605468421875 = (113308560922880387813697596931670336523879708625363131153782482781769914144 : Int) * 558274803858405794435753394101436699056204244086118665485066953605468421875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G029082E2LogY ^ 2) * q11EdgeS002G029082E2LogH3)) = q11EdgeS002G029082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082E2LogY ^ 2) 2 3 q11EdgeS002G029082E2LogH3 q11EdgeS002G029082E2LogH2 q11EdgeS002G029082E2LogH3_exact hBridge32
theorem q11EdgeS002G029082E2LogH1_exact : hsum (q11EdgeS002G029082E2LogY ^ 2) 1 5 = q11EdgeS002G029082E2LogH1 := by
  have hBridge1 : q11EdgeS002G029082E2LogY = N3.frac (-274857163917) (1924166091635) := rfl
  have hInt2 : (1924166091635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924166091635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3702415148197911216973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274857163917 : Int) * (-274857163917 : Int) * (3702415148197911216973225 : Int) = (75546460556496606782889 : Int) * 1924166091635 * 1924166091635 := rfl
  have hBridge6 : (q11EdgeS002G029082E2LogY * q11EdgeS002G029082E2LogY) = N3.frac (75546460556496606782889) (3702415148197911216973225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082E2LogY ^ 2) = (q11EdgeS002G029082E2LogY * q11EdgeS002G029082E2LogY) := pow_two q11EdgeS002G029082E2LogY
  have hBridge8 : (q11EdgeS002G029082E2LogY ^ 2) = N3.frac (75546460556496606782889) (3702415148197911216973225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082E2LogH1 = N3.frac (2092645272848000634214374605116897848789175372927344343346809040264624374624568108935317639614142923) (6200895271987737918861039173090688151623859674353835988043626758240777508895498064136692764637890625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082E2LogH2 = N3.frac (113308560922880387813697596931670336523879708625363131153782482781769914144) (558274803858405794435753394101436699056204244086118665485066953605468421875) := rfl
  have hInt19 : (3702415148197911216973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (558274803858405794435753394101436699056204244086118665485066953605468421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2066965090662579306287013057696896050541286558117945329347875586080259169631832688045564254879296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75546460556496606782889 : Int) * (113308560922880387813697596931670336523879708625363131153782482781769914144 : Int) * (2066965090662579306287013057696896050541286558117945329347875586080259169631832688045564254879296875 : Int) = (8560060728473775975787182473333932749296271603133004666311151394788401664245140296584461578282016 : Int) * 3702415148197911216973225 * 558274803858405794435753394101436699056204244086118665485066953605468421875 := rfl
  have hBridge23 : ((q11EdgeS002G029082E2LogY ^ 2) * q11EdgeS002G029082E2LogH2) = N3.frac (8560060728473775975787182473333932749296271603133004666311151394788401664245140296584461578282016) (2066965090662579306287013057696896050541286558117945329347875586080259169631832688045564254879296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2066965090662579306287013057696896050541286558117945329347875586080259169631832688045564254879296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6200895271987737918861039173090688151623859674353835988043626758240777508895498064136692764637890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2066965090662579306287013057696896050541286558117945329347875586080259169631832688045564254879296875 + (8560060728473775975787182473333932749296271603133004666311151394788401664245140296584461578282016 : Int) * 3) * (6200895271987737918861039173090688151623859674353835988043626758240777508895498064136692764637890625 : Int) = (2092645272848000634214374605116897848789175372927344343346809040264624374624568108935317639614142923 : Int) * 3 * 2066965090662579306287013057696896050541286558117945329347875586080259169631832688045564254879296875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G029082E2LogY ^ 2) * q11EdgeS002G029082E2LogH2)) = N3.frac (2092645272848000634214374605116897848789175372927344343346809040264624374624568108935317639614142923) (6200895271987737918861039173090688151623859674353835988043626758240777508895498064136692764637890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6200895271987737918861039173090688151623859674353835988043626758240777508895498064136692764637890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6200895271987737918861039173090688151623859674353835988043626758240777508895498064136692764637890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2092645272848000634214374605116897848789175372927344343346809040264624374624568108935317639614142923 : Int) * 6200895271987737918861039173090688151623859674353835988043626758240777508895498064136692764637890625 = (2092645272848000634214374605116897848789175372927344343346809040264624374624568108935317639614142923 : Int) * 6200895271987737918861039173090688151623859674353835988043626758240777508895498064136692764637890625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G029082E2LogY ^ 2) * q11EdgeS002G029082E2LogH2)) = q11EdgeS002G029082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082E2LogY ^ 2) 1 4 q11EdgeS002G029082E2LogH2 q11EdgeS002G029082E2LogH1 q11EdgeS002G029082E2LogH2_exact hBridge32
theorem q11EdgeS002G029082E2LogH0_exact : hsum (q11EdgeS002G029082E2LogY ^ 2) 0 6 = q11EdgeS002G029082E2LogH0 := by
  have hBridge1 : q11EdgeS002G029082E2LogY = N3.frac (-274857163917) (1924166091635) := rfl
  have hInt2 : (1924166091635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924166091635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3702415148197911216973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274857163917 : Int) * (-274857163917 : Int) * (3702415148197911216973225 : Int) = (75546460556496606782889 : Int) * 1924166091635 * 1924166091635 := rfl
  have hBridge6 : (q11EdgeS002G029082E2LogY * q11EdgeS002G029082E2LogY) = N3.frac (75546460556496606782889) (3702415148197911216973225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082E2LogY ^ 2) = (q11EdgeS002G029082E2LogY * q11EdgeS002G029082E2LogY) := pow_two q11EdgeS002G029082E2LogY
  have hBridge8 : (q11EdgeS002G029082E2LogY ^ 2) = N3.frac (75546460556496606782889) (3702415148197911216973225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082E2LogH0 = N3.frac (7705460176986719410060177581845015485169028389406308646674523075429859858219382156583446723274428416494891068980585726786724) (7652762862465402556882572197054573874723282092049948297723044373600025380823241910341402121437028314501502349711153701171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082E2LogH1 = N3.frac (2092645272848000634214374605116897848789175372927344343346809040264624374624568108935317639614142923) (6200895271987737918861039173090688151623859674353835988043626758240777508895498064136692764637890625) := rfl
  have hInt19 : (3702415148197911216973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6200895271987737918861039173090688151623859674353835988043626758240777508895498064136692764637890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7652762862465402556882572197054573874723282092049948297723044373600025380823241910341402121437028314501502349711153701171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75546460556496606782889 : Int) * (2092645272848000634214374605116897848789175372927344343346809040264624374624568108935317639614142923 : Int) * (7652762862465402556882572197054573874723282092049948297723044373600025380823241910341402121437028314501502349711153701171875 : Int) = (52697314521316853177605384790441610445746297356360348951478701829834477396140246242044601837400101993388719269432025614849 : Int) * 3702415148197911216973225 * 6200895271987737918861039173090688151623859674353835988043626758240777508895498064136692764637890625 := rfl
  have hBridge23 : ((q11EdgeS002G029082E2LogY ^ 2) * q11EdgeS002G029082E2LogH1) = N3.frac (52697314521316853177605384790441610445746297356360348951478701829834477396140246242044601837400101993388719269432025614849) (7652762862465402556882572197054573874723282092049948297723044373600025380823241910341402121437028314501502349711153701171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7652762862465402556882572197054573874723282092049948297723044373600025380823241910341402121437028314501502349711153701171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7652762862465402556882572197054573874723282092049948297723044373600025380823241910341402121437028314501502349711153701171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7652762862465402556882572197054573874723282092049948297723044373600025380823241910341402121437028314501502349711153701171875 + (52697314521316853177605384790441610445746297356360348951478701829834477396140246242044601837400101993388719269432025614849 : Int) * 1) * (7652762862465402556882572197054573874723282092049948297723044373600025380823241910341402121437028314501502349711153701171875 : Int) = (7705460176986719410060177581845015485169028389406308646674523075429859858219382156583446723274428416494891068980585726786724 : Int) * 1 * 7652762862465402556882572197054573874723282092049948297723044373600025380823241910341402121437028314501502349711153701171875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G029082E2LogY ^ 2) * q11EdgeS002G029082E2LogH1)) = N3.frac (7705460176986719410060177581845015485169028389406308646674523075429859858219382156583446723274428416494891068980585726786724) (7652762862465402556882572197054573874723282092049948297723044373600025380823241910341402121437028314501502349711153701171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7652762862465402556882572197054573874723282092049948297723044373600025380823241910341402121437028314501502349711153701171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7652762862465402556882572197054573874723282092049948297723044373600025380823241910341402121437028314501502349711153701171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7705460176986719410060177581845015485169028389406308646674523075429859858219382156583446723274428416494891068980585726786724 : Int) * 7652762862465402556882572197054573874723282092049948297723044373600025380823241910341402121437028314501502349711153701171875 = (7705460176986719410060177581845015485169028389406308646674523075429859858219382156583446723274428416494891068980585726786724 : Int) * 7652762862465402556882572197054573874723282092049948297723044373600025380823241910341402121437028314501502349711153701171875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G029082E2LogY ^ 2) * q11EdgeS002G029082E2LogH1)) = q11EdgeS002G029082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082E2LogY ^ 2) 0 5 q11EdgeS002G029082E2LogH1 q11EdgeS002G029082E2LogH0 q11EdgeS002G029082E2LogH1_exact hBridge32
theorem q11EdgeS002G029082E2LogP0_exact : (q11EdgeS002G029082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G029082E2LogP0 := by
  have hBridge1 : q11EdgeS002G029082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G029082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G029082E2LogP1_exact : (q11EdgeS002G029082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G029082E2LogP1 := by
  have hBridge1 : q11EdgeS002G029082E2LogP1 = N3.frac (75546460556496606782889) (3702415148197911216973225) := rfl
  have hBridge2 : q11EdgeS002G029082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G029082E2LogY = N3.frac (-274857163917) (1924166091635) := rfl
  have hInt4 : (1924166091635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924166091635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3702415148197911216973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274857163917 : Int) * (-274857163917 : Int) * (3702415148197911216973225 : Int) = (75546460556496606782889 : Int) * 1924166091635 * 1924166091635 := rfl
  have hBridge8 : (q11EdgeS002G029082E2LogY * q11EdgeS002G029082E2LogY) = N3.frac (75546460556496606782889) (3702415148197911216973225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082E2LogY ^ 2) = (q11EdgeS002G029082E2LogY * q11EdgeS002G029082E2LogY) := pow_two q11EdgeS002G029082E2LogY
  have hBridge10 : (q11EdgeS002G029082E2LogY ^ 2) = N3.frac (75546460556496606782889) (3702415148197911216973225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3702415148197911216973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3702415148197911216973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (75546460556496606782889 : Int) * (3702415148197911216973225 : Int) = (75546460556496606782889 : Int) * 1 * 3702415148197911216973225 := rfl
  have hBridge15 : (q11EdgeS002G029082E2LogP0 * (q11EdgeS002G029082E2LogY ^ 2)) = N3.frac (75546460556496606782889) (3702415148197911216973225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3702415148197911216973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3702415148197911216973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75546460556496606782889 : Int) * 3702415148197911216973225 = (75546460556496606782889 : Int) * 3702415148197911216973225 := rfl
  have hBridge19 : (q11EdgeS002G029082E2LogP0 * (q11EdgeS002G029082E2LogY ^ 2)) = q11EdgeS002G029082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082E2LogY ^ 2) 0 q11EdgeS002G029082E2LogP0 q11EdgeS002G029082E2LogP1 q11EdgeS002G029082E2LogP0_exact hBridge19
theorem q11EdgeS002G029082E2LogP2_exact : (q11EdgeS002G029082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G029082E2LogP2 := by
  have hBridge1 : q11EdgeS002G029082E2LogP2 = N3.frac (5707267702614297598606978406749379362383186321) (13707877929605360879400734750628422943330366900625) := rfl
  have hBridge2 : q11EdgeS002G029082E2LogP1 = N3.frac (75546460556496606782889) (3702415148197911216973225) := rfl
  have hBridge3 : q11EdgeS002G029082E2LogY = N3.frac (-274857163917) (1924166091635) := rfl
  have hInt4 : (1924166091635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924166091635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3702415148197911216973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274857163917 : Int) * (-274857163917 : Int) * (3702415148197911216973225 : Int) = (75546460556496606782889 : Int) * 1924166091635 * 1924166091635 := rfl
  have hBridge8 : (q11EdgeS002G029082E2LogY * q11EdgeS002G029082E2LogY) = N3.frac (75546460556496606782889) (3702415148197911216973225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082E2LogY ^ 2) = (q11EdgeS002G029082E2LogY * q11EdgeS002G029082E2LogY) := pow_two q11EdgeS002G029082E2LogY
  have hBridge10 : (q11EdgeS002G029082E2LogY ^ 2) = N3.frac (75546460556496606782889) (3702415148197911216973225) := hBridge9.trans hBridge8
  have hInt11 : (3702415148197911216973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3702415148197911216973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13707877929605360879400734750628422943330366900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75546460556496606782889 : Int) * (75546460556496606782889 : Int) * (13707877929605360879400734750628422943330366900625 : Int) = (5707267702614297598606978406749379362383186321 : Int) * 3702415148197911216973225 * 3702415148197911216973225 := rfl
  have hBridge15 : (q11EdgeS002G029082E2LogP1 * (q11EdgeS002G029082E2LogY ^ 2)) = N3.frac (5707267702614297598606978406749379362383186321) (13707877929605360879400734750628422943330366900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13707877929605360879400734750628422943330366900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13707877929605360879400734750628422943330366900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5707267702614297598606978406749379362383186321 : Int) * 13707877929605360879400734750628422943330366900625 = (5707267702614297598606978406749379362383186321 : Int) * 13707877929605360879400734750628422943330366900625 := rfl
  have hBridge19 : (q11EdgeS002G029082E2LogP1 * (q11EdgeS002G029082E2LogY ^ 2)) = q11EdgeS002G029082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082E2LogY ^ 2) 1 q11EdgeS002G029082E2LogP1 q11EdgeS002G029082E2LogP2 q11EdgeS002G029082E2LogP1_exact hBridge19
theorem q11EdgeS002G029082E2LogP3_exact : (q11EdgeS002G029082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G029082E2LogP3 := by
  have hBridge1 : q11EdgeS002G029082E2LogP3 = N3.frac (431163874380918039467689195057094361972242715726275778738936881661369) (50752254896218708585068490372857881732382204007828969589551541236860765625) := rfl
  have hBridge2 : q11EdgeS002G029082E2LogP2 = N3.frac (5707267702614297598606978406749379362383186321) (13707877929605360879400734750628422943330366900625) := rfl
  have hBridge3 : q11EdgeS002G029082E2LogY = N3.frac (-274857163917) (1924166091635) := rfl
  have hInt4 : (1924166091635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924166091635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3702415148197911216973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274857163917 : Int) * (-274857163917 : Int) * (3702415148197911216973225 : Int) = (75546460556496606782889 : Int) * 1924166091635 * 1924166091635 := rfl
  have hBridge8 : (q11EdgeS002G029082E2LogY * q11EdgeS002G029082E2LogY) = N3.frac (75546460556496606782889) (3702415148197911216973225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082E2LogY ^ 2) = (q11EdgeS002G029082E2LogY * q11EdgeS002G029082E2LogY) := pow_two q11EdgeS002G029082E2LogY
  have hBridge10 : (q11EdgeS002G029082E2LogY ^ 2) = N3.frac (75546460556496606782889) (3702415148197911216973225) := hBridge9.trans hBridge8
  have hInt11 : (13707877929605360879400734750628422943330366900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3702415148197911216973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50752254896218708585068490372857881732382204007828969589551541236860765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5707267702614297598606978406749379362383186321 : Int) * (75546460556496606782889 : Int) * (50752254896218708585068490372857881732382204007828969589551541236860765625 : Int) = (431163874380918039467689195057094361972242715726275778738936881661369 : Int) * 13707877929605360879400734750628422943330366900625 * 3702415148197911216973225 := rfl
  have hBridge15 : (q11EdgeS002G029082E2LogP2 * (q11EdgeS002G029082E2LogY ^ 2)) = N3.frac (431163874380918039467689195057094361972242715726275778738936881661369) (50752254896218708585068490372857881732382204007828969589551541236860765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50752254896218708585068490372857881732382204007828969589551541236860765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50752254896218708585068490372857881732382204007828969589551541236860765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (431163874380918039467689195057094361972242715726275778738936881661369 : Int) * 50752254896218708585068490372857881732382204007828969589551541236860765625 = (431163874380918039467689195057094361972242715726275778738936881661369 : Int) * 50752254896218708585068490372857881732382204007828969589551541236860765625 := rfl
  have hBridge19 : (q11EdgeS002G029082E2LogP2 * (q11EdgeS002G029082E2LogY ^ 2)) = q11EdgeS002G029082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082E2LogY ^ 2) 2 q11EdgeS002G029082E2LogP2 q11EdgeS002G029082E2LogP3 q11EdgeS002G029082E2LogP2_exact hBridge19
theorem q11EdgeS002G029082E2LogP4_exact : (q11EdgeS002G029082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G029082E2LogP4 := by
  have hBridge1 : q11EdgeS002G029082E2LogP4 = N3.frac (32572904629304282492268897644958603645926270322248549527452368933408999537663046160601515041) (187905917332961755117001187063354186412844232556176848122534144189114469966530244367778568625390625) := rfl
  have hBridge2 : q11EdgeS002G029082E2LogP3 = N3.frac (431163874380918039467689195057094361972242715726275778738936881661369) (50752254896218708585068490372857881732382204007828969589551541236860765625) := rfl
  have hBridge3 : q11EdgeS002G029082E2LogY = N3.frac (-274857163917) (1924166091635) := rfl
  have hInt4 : (1924166091635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924166091635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3702415148197911216973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274857163917 : Int) * (-274857163917 : Int) * (3702415148197911216973225 : Int) = (75546460556496606782889 : Int) * 1924166091635 * 1924166091635 := rfl
  have hBridge8 : (q11EdgeS002G029082E2LogY * q11EdgeS002G029082E2LogY) = N3.frac (75546460556496606782889) (3702415148197911216973225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082E2LogY ^ 2) = (q11EdgeS002G029082E2LogY * q11EdgeS002G029082E2LogY) := pow_two q11EdgeS002G029082E2LogY
  have hBridge10 : (q11EdgeS002G029082E2LogY ^ 2) = N3.frac (75546460556496606782889) (3702415148197911216973225) := hBridge9.trans hBridge8
  have hInt11 : (50752254896218708585068490372857881732382204007828969589551541236860765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3702415148197911216973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (187905917332961755117001187063354186412844232556176848122534144189114469966530244367778568625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (431163874380918039467689195057094361972242715726275778738936881661369 : Int) * (75546460556496606782889 : Int) * (187905917332961755117001187063354186412844232556176848122534144189114469966530244367778568625390625 : Int) = (32572904629304282492268897644958603645926270322248549527452368933408999537663046160601515041 : Int) * 50752254896218708585068490372857881732382204007828969589551541236860765625 * 3702415148197911216973225 := rfl
  have hBridge15 : (q11EdgeS002G029082E2LogP3 * (q11EdgeS002G029082E2LogY ^ 2)) = N3.frac (32572904629304282492268897644958603645926270322248549527452368933408999537663046160601515041) (187905917332961755117001187063354186412844232556176848122534144189114469966530244367778568625390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (187905917332961755117001187063354186412844232556176848122534144189114469966530244367778568625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (187905917332961755117001187063354186412844232556176848122534144189114469966530244367778568625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32572904629304282492268897644958603645926270322248549527452368933408999537663046160601515041 : Int) * 187905917332961755117001187063354186412844232556176848122534144189114469966530244367778568625390625 = (32572904629304282492268897644958603645926270322248549527452368933408999537663046160601515041 : Int) * 187905917332961755117001187063354186412844232556176848122534144189114469966530244367778568625390625 := rfl
  have hBridge19 : (q11EdgeS002G029082E2LogP3 * (q11EdgeS002G029082E2LogY ^ 2)) = q11EdgeS002G029082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082E2LogY ^ 2) 3 q11EdgeS002G029082E2LogP3 q11EdgeS002G029082E2LogP4 q11EdgeS002G029082E2LogP3_exact hBridge19
theorem q11EdgeS002G029082E2LogP5_exact : (q11EdgeS002G029082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G029082E2LogP5 := by
  have hBridge1 : q11EdgeS002G029082E2LogP5 = N3.frac (2460767654788261704401382665723222546863584091670128567259115238298017476311685724722728531021863444401610354933449) (695705714769582050625688381550415806793025644731813481611185852145456852802112900940127465585184392227409304519195791015625) := rfl
  have hBridge2 : q11EdgeS002G029082E2LogP4 = N3.frac (32572904629304282492268897644958603645926270322248549527452368933408999537663046160601515041) (187905917332961755117001187063354186412844232556176848122534144189114469966530244367778568625390625) := rfl
  have hBridge3 : q11EdgeS002G029082E2LogY = N3.frac (-274857163917) (1924166091635) := rfl
  have hInt4 : (1924166091635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924166091635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3702415148197911216973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274857163917 : Int) * (-274857163917 : Int) * (3702415148197911216973225 : Int) = (75546460556496606782889 : Int) * 1924166091635 * 1924166091635 := rfl
  have hBridge8 : (q11EdgeS002G029082E2LogY * q11EdgeS002G029082E2LogY) = N3.frac (75546460556496606782889) (3702415148197911216973225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082E2LogY ^ 2) = (q11EdgeS002G029082E2LogY * q11EdgeS002G029082E2LogY) := pow_two q11EdgeS002G029082E2LogY
  have hBridge10 : (q11EdgeS002G029082E2LogY ^ 2) = N3.frac (75546460556496606782889) (3702415148197911216973225) := hBridge9.trans hBridge8
  have hInt11 : (187905917332961755117001187063354186412844232556176848122534144189114469966530244367778568625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3702415148197911216973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (695705714769582050625688381550415806793025644731813481611185852145456852802112900940127465585184392227409304519195791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32572904629304282492268897644958603645926270322248549527452368933408999537663046160601515041 : Int) * (75546460556496606782889 : Int) * (695705714769582050625688381550415806793025644731813481611185852145456852802112900940127465585184392227409304519195791015625 : Int) = (2460767654788261704401382665723222546863584091670128567259115238298017476311685724722728531021863444401610354933449 : Int) * 187905917332961755117001187063354186412844232556176848122534144189114469966530244367778568625390625 * 3702415148197911216973225 := rfl
  have hBridge15 : (q11EdgeS002G029082E2LogP4 * (q11EdgeS002G029082E2LogY ^ 2)) = N3.frac (2460767654788261704401382665723222546863584091670128567259115238298017476311685724722728531021863444401610354933449) (695705714769582050625688381550415806793025644731813481611185852145456852802112900940127465585184392227409304519195791015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (695705714769582050625688381550415806793025644731813481611185852145456852802112900940127465585184392227409304519195791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (695705714769582050625688381550415806793025644731813481611185852145456852802112900940127465585184392227409304519195791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2460767654788261704401382665723222546863584091670128567259115238298017476311685724722728531021863444401610354933449 : Int) * 695705714769582050625688381550415806793025644731813481611185852145456852802112900940127465585184392227409304519195791015625 = (2460767654788261704401382665723222546863584091670128567259115238298017476311685724722728531021863444401610354933449 : Int) * 695705714769582050625688381550415806793025644731813481611185852145456852802112900940127465585184392227409304519195791015625 := rfl
  have hBridge19 : (q11EdgeS002G029082E2LogP4 * (q11EdgeS002G029082E2LogY ^ 2)) = q11EdgeS002G029082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082E2LogY ^ 2) 4 q11EdgeS002G029082E2LogP4 q11EdgeS002G029082E2LogP5 q11EdgeS002G029082E2LogP4_exact hBridge19
theorem q11EdgeS002G029082E2LogP6_exact : (q11EdgeS002G029082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G029082E2LogP6 := by
  have hBridge1 : q11EdgeS002G029082E2LogP6 = N3.frac (185902286571164071291846095129424935887027837535642169502801964192347281922131125027371730018730009743433416142707121119592053537586954161) (2575791377050755878530726879487593248419039780569964821062073528351610358036098976414812786796119876082351217192103957546721059420178542461181640625) := rfl
  have hBridge2 : q11EdgeS002G029082E2LogP5 = N3.frac (2460767654788261704401382665723222546863584091670128567259115238298017476311685724722728531021863444401610354933449) (695705714769582050625688381550415806793025644731813481611185852145456852802112900940127465585184392227409304519195791015625) := rfl
  have hBridge3 : q11EdgeS002G029082E2LogY = N3.frac (-274857163917) (1924166091635) := rfl
  have hInt4 : (1924166091635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924166091635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3702415148197911216973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274857163917 : Int) * (-274857163917 : Int) * (3702415148197911216973225 : Int) = (75546460556496606782889 : Int) * 1924166091635 * 1924166091635 := rfl
  have hBridge8 : (q11EdgeS002G029082E2LogY * q11EdgeS002G029082E2LogY) = N3.frac (75546460556496606782889) (3702415148197911216973225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082E2LogY ^ 2) = (q11EdgeS002G029082E2LogY * q11EdgeS002G029082E2LogY) := pow_two q11EdgeS002G029082E2LogY
  have hBridge10 : (q11EdgeS002G029082E2LogY ^ 2) = N3.frac (75546460556496606782889) (3702415148197911216973225) := hBridge9.trans hBridge8
  have hInt11 : (695705714769582050625688381550415806793025644731813481611185852145456852802112900940127465585184392227409304519195791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3702415148197911216973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2575791377050755878530726879487593248419039780569964821062073528351610358036098976414812786796119876082351217192103957546721059420178542461181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2460767654788261704401382665723222546863584091670128567259115238298017476311685724722728531021863444401610354933449 : Int) * (75546460556496606782889 : Int) * (2575791377050755878530726879487593248419039780569964821062073528351610358036098976414812786796119876082351217192103957546721059420178542461181640625 : Int) = (185902286571164071291846095129424935887027837535642169502801964192347281922131125027371730018730009743433416142707121119592053537586954161 : Int) * 695705714769582050625688381550415806793025644731813481611185852145456852802112900940127465585184392227409304519195791015625 * 3702415148197911216973225 := rfl
  have hBridge15 : (q11EdgeS002G029082E2LogP5 * (q11EdgeS002G029082E2LogY ^ 2)) = N3.frac (185902286571164071291846095129424935887027837535642169502801964192347281922131125027371730018730009743433416142707121119592053537586954161) (2575791377050755878530726879487593248419039780569964821062073528351610358036098976414812786796119876082351217192103957546721059420178542461181640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2575791377050755878530726879487593248419039780569964821062073528351610358036098976414812786796119876082351217192103957546721059420178542461181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2575791377050755878530726879487593248419039780569964821062073528351610358036098976414812786796119876082351217192103957546721059420178542461181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (185902286571164071291846095129424935887027837535642169502801964192347281922131125027371730018730009743433416142707121119592053537586954161 : Int) * 2575791377050755878530726879487593248419039780569964821062073528351610358036098976414812786796119876082351217192103957546721059420178542461181640625 = (185902286571164071291846095129424935887027837535642169502801964192347281922131125027371730018730009743433416142707121119592053537586954161 : Int) * 2575791377050755878530726879487593248419039780569964821062073528351610358036098976414812786796119876082351217192103957546721059420178542461181640625 := rfl
  have hBridge19 : (q11EdgeS002G029082E2LogP5 * (q11EdgeS002G029082E2LogY ^ 2)) = q11EdgeS002G029082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082E2LogY ^ 2) 5 q11EdgeS002G029082E2LogP5 q11EdgeS002G029082E2LogP6 q11EdgeS002G029082E2LogP5_exact hBridge19
def q11EdgeS002G029082E2LogPositive : QI := ⟨((-1840528896335 : Rat) / 1099511627776), ((-1840528896287 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G029082E2LogPositive_exact : logPos q11EdgeS002G029082E2LogArgument q11EdgeS002G029082E2LogK = q11EdgeS002G029082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G029082E2LogArgument q11EdgeS002G029082E2LogK q11EdgeS002G029082E2LogDown q11EdgeS002G029082E2LogUp q11EdgeS002G029082E2LogY q11EdgeS002G029082E2LogH0 q11EdgeS002G029082E2LogP6 q11EdgeS002G029082E2LogPositive
    q11EdgeS002G029082E2LogDown_exact q11EdgeS002G029082E2LogUp_exact q11EdgeS002G029082E2LogY_exact q11EdgeS002G029082E2LogH0_exact q11EdgeS002G029082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082E2LogDown = N3.frac (824654463859) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G029082E2LogUp = N3.frac (206163615965) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G029082E2LogY = N3.frac (-274857163917) (1924166091635) := rfl
  have hBridge7 : q11EdgeS002G029082E2LogH0 = N3.frac (7705460176986719410060177581845015485169028389406308646674523075429859858219382156583446723274428416494891068980585726786724) (7652762862465402556882572197054573874723282092049948297723044373600025380823241910341402121437028314501502349711153701171875) := rfl
  have hBridge8 : q11EdgeS002G029082E2LogP6 = N3.frac (185902286571164071291846095129424935887027837535642169502801964192347281922131125027371730018730009743433416142707121119592053537586954161) (2575791377050755878530726879487593248419039780569964821062073528351610358036098976414812786796119876082351217192103957546721059420178542461181640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (824654463859 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 824654463858 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G029082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1924166091635 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1924166091634 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-274857163917 : Int) * 1 < (0 : Int) * 1924166091635 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274857163916 rfl
  have hBridge16 : q11EdgeS002G029082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G029082E2LogY) = N3.frac (274857163917) (1924166091635) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-274857163917) (1924166091635))
  have hInt18 : (1924166091635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7652762862465402556882572197054573874723282092049948297723044373600025380823241910341402121437028314501502349711153701171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14725186807279528678283674714052214471326675820199335321233571662023637611755459865391746808531384421683187369579479588350651438134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-274857163917 : Int) * (7705460176986719410060177581845015485169028389406308646674523075429859858219382156583446723274428416494891068980585726786724 : Int) * (14725186807279528678283674714052214471326675820199335321233571662023637611755459865391746808531384421683187369579479588350651438134765625 : Int) = (-2117900930921954568022995768447304104496506918478676282012913825891223946286943101158521376707876110247019021139856205198089176167437908 : Int) * 1924166091635 * 7652762862465402556882572197054573874723282092049948297723044373600025380823241910341402121437028314501502349711153701171875 := rfl
  have hBridge22 : (q11EdgeS002G029082E2LogY * q11EdgeS002G029082E2LogH0) = N3.frac (-2117900930921954568022995768447304104496506918478676282012913825891223946286943101158521376707876110247019021139856205198089176167437908) (14725186807279528678283674714052214471326675820199335321233571662023637611755459865391746808531384421683187369579479588350651438134765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14725186807279528678283674714052214471326675820199335321233571662023637611755459865391746808531384421683187369579479588350651438134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14725186807279528678283674714052214471326675820199335321233571662023637611755459865391746808531384421683187369579479588350651438134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2117900930921954568022995768447304104496506918478676282012913825891223946286943101158521376707876110247019021139856205198089176167437908 : Int) * (14725186807279528678283674714052214471326675820199335321233571662023637611755459865391746808531384421683187369579479588350651438134765625 : Int) = (-4235801861843909136045991536894608208993013836957352564025827651782447892573886202317042753415752220494038042279712410396178352334875816 : Int) * 1 * 14725186807279528678283674714052214471326675820199335321233571662023637611755459865391746808531384421683187369579479588350651438134765625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G029082E2LogY * q11EdgeS002G029082E2LogH0)) = N3.frac (-4235801861843909136045991536894608208993013836957352564025827651782447892573886202317042753415752220494038042279712410396178352334875816) (14725186807279528678283674714052214471326675820199335321233571662023637611755459865391746808531384421683187369579479588350651438134765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1924166091635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2575791377050755878530726879487593248419039780569964821062073528351610358036098976414812786796119876082351217192103957546721059420178542461181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4956250426846887571814969545959281952283077417298897222412452150777312466680703581690114364489712515544318256985915690975290223814071545301422771145223388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (274857163917 : Int) * (185902286571164071291846095129424935887027837535642169502801964192347281922131125027371730018730009743433416142707121119592053537586954161 : Int) * (4956250426846887571814969545959281952283077417298897222412452150777312466680703581690114364489712515544318256985915690975290223814071545301422771145223388671875 : Int) = (51096575252635551028564016114524724933048026135476045112889137862805561384260605461615932709449943768217885575111325053690885619351177180470742208637 : Int) * 1924166091635 * 2575791377050755878530726879487593248419039780569964821062073528351610358036098976414812786796119876082351217192103957546721059420178542461181640625 := rfl
  have hBridge32 : ((-q11EdgeS002G029082E2LogY) * q11EdgeS002G029082E2LogP6) = N3.frac (51096575252635551028564016114524724933048026135476045112889137862805561384260605461615932709449943768217885575111325053690885619351177180470742208637) (4956250426846887571814969545959281952283077417298897222412452150777312466680703581690114364489712515544318256985915690975290223814071545301422771145223388671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1924166091635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1924166091635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3702415148197911216973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-274857163917 : Int) * (-274857163917 : Int) * (3702415148197911216973225 : Int) = (75546460556496606782889 : Int) * 1924166091635 * 1924166091635 := rfl
  have hBridge37 : (q11EdgeS002G029082E2LogY * q11EdgeS002G029082E2LogY) = N3.frac (75546460556496606782889) (3702415148197911216973225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G029082E2LogY ^ 2) = (q11EdgeS002G029082E2LogY * q11EdgeS002G029082E2LogY) := pow_two q11EdgeS002G029082E2LogY
  have hBridge39 : (q11EdgeS002G029082E2LogY ^ 2) = N3.frac (75546460556496606782889) (3702415148197911216973225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3702415148197911216973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3702415148197911216973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3702415148197911216973225 - (75546460556496606782889 : Int) * 1) * (3702415148197911216973225 : Int) = (3626868687641414610190336 : Int) * 1 * 3702415148197911216973225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G029082E2LogY ^ 2)) = N3.frac (3626868687641414610190336) (3702415148197911216973225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4956250426846887571814969545959281952283077417298897222412452150777312466680703581690114364489712515544318256985915690975290223814071545301422771145223388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3702415148197911216973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4855119904635688743214239448000468236877585823201564511110831657309617734737963355678450207408786327374042021565848875658715144760333872160176707993600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3626868687641414610190336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (51096575252635551028564016114524724933048026135476045112889137862805561384260605461615932709449943768217885575111325053690885619351177180470742208637 : Int) * 3702415148197911216973225 * (4855119904635688743214239448000468236877585823201564511110831657309617734737963355678450207408786327374042021565848875658715144760333872160176707993600000000000 : Int) = (51096575252635551028564016114524724933048026135476045112889137862805561384260605461615932709449943768217885575111325053690885619351177180470742208637 : Int) * 4956250426846887571814969545959281952283077417298897222412452150777312466680703581690114364489712515544318256985915690975290223814071545301422771145223388671875 * (3626868687641414610190336 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G029082E2LogY) * q11EdgeS002G029082E2LogP6) / ((1 : Rat) - (q11EdgeS002G029082E2LogY ^ 2))) = N3.frac (51096575252635551028564016114524724933048026135476045112889137862805561384260605461615932709449943768217885575111325053690885619351177180470742208637) (4855119904635688743214239448000468236877585823201564511110831657309617734737963355678450207408786327374042021565848875658715144760333872160176707993600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4855119904635688743214239448000468236877585823201564511110831657309617734737963355678450207408786327374042021565848875658715144760333872160176707993600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2427559952317844371607119724000234118438792911600782255555415828654808867368981677839225103704393163687021010782924437829357572380166936080088353996800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (51096575252635551028564016114524724933048026135476045112889137862805561384260605461615932709449943768217885575111325053690885619351177180470742208637 : Int) * (2427559952317844371607119724000234118438792911600782255555415828654808867368981677839225103704393163687021010782924437829357572380166936080088353996800000000000 : Int) = (51096575252635551028564016114524724933048026135476045112889137862805561384260605461615932709449943768217885575111325053690885619351177180470742208637 : Int) * 1 * 4855119904635688743214239448000468236877585823201564511110831657309617734737963355678450207408786327374042021565848875658715144760333872160176707993600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G029082E2LogY) * q11EdgeS002G029082E2LogP6) / ((1 : Rat) - (q11EdgeS002G029082E2LogY ^ 2)))) = N3.frac (51096575252635551028564016114524724933048026135476045112889137862805561384260605461615932709449943768217885575111325053690885619351177180470742208637) (2427559952317844371607119724000234118438792911600782255555415828654808867368981677839225103704393163687021010782924437829357572380166936080088353996800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS002G029082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS002G029082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS002G029082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS002G029082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((206163615965 : Int) * 1099511627776 - (824654463859 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G029082E2LogUp - q11EdgeS002G029082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (824654463859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (824654463859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (824654463859 : Int) = (1 : Int) * 1099511627776 * (824654463859 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G029082E2LogUp - q11EdgeS002G029082E2LogDown) / q11EdgeS002G029082E2LogDown) = N3.frac (1) (824654463859) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (14725186807279528678283674714052214471326675820199335321233571662023637611755459865391746808531384421683187369579479588350651438134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2427559952317844371607119724000234118438792911600782255555415828654808867368981677839225103704393163687021010782924437829357572380166936080088353996800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5340631895099257617535663392800515060565344405521720962221914823040579508211759691246295228149664960111446223722433763224586659236367259376194378792960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4235801861843909136045991536894608208993013836957352564025827651782447892573886202317042753415752220494038042279712410396178352334875816 : Int) * 2427559952317844371607119724000234118438792911600782255555415828654808867368981677839225103704393163687021010782924437829357572380166936080088353996800000000000 - (51096575252635551028564016114524724933048026135476045112889137862805561384260605461615932709449943768217885575111325053690885619351177180470742208637 : Int) * 14725186807279528678283674714052214471326675820199335321233571662023637611755459865391746808531384421683187369579479588350651438134765625) * (5340631895099257617535663392800515060565344405521720962221914823040579508211759691246295228149664960111446223722433763224586659236367259376194378792960000000000 : Int) = (-1536269714089900398281452226220676697986846321618582655488840812515030196158876460332902764568391481890815253651082255213760015317358994340818345375843901190419 : Int) * 14725186807279528678283674714052214471326675820199335321233571662023637611755459865391746808531384421683187369579479588350651438134765625 * 2427559952317844371607119724000234118438792911600782255555415828654808867368981677839225103704393163687021010782924437829357572380166936080088353996800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G029082E2LogY * q11EdgeS002G029082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G029082E2LogY) * q11EdgeS002G029082E2LogP6) / ((1 : Rat) - (q11EdgeS002G029082E2LogY ^ 2))))) = N3.frac (-1536269714089900398281452226220676697986846321618582655488840812515030196158876460332902764568391481890815253651082255213760015317358994340818345375843901190419) (5340631895099257617535663392800515060565344405521720962221914823040579508211759691246295228149664960111446223722433763224586659236367259376194378792960000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G029082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5340631895099257617535663392800515060565344405521720962221914823040579508211759691246295228149664960111446223722433763224586659236367259376194378792960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (260773041752893438356233564101587649441667207300865281358491934718778296299402328674135509186995359380441710142696961094950520470525745086728241152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1536269714089900398281452226220676697986846321618582655488840812515030196158876460332902764568391481890815253651082255213760015317358994340818345375843901190419 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 5340631895099257617535663392800515060565344405521720962221914823040579508211759691246295228149664960111446223722433763224586659236367259376194378792960000000000) * (260773041752893438356233564101587649441667207300865281358491934718778296299402328674135509186995359380441710142696961094950520470525745086728241152000000000000000000000 : Int) = (-436521366947413888263484694114487129580410246129246037559865479683544784583017999149136294658667925152725596896780427424659744381913060818614204895488457182084549273447 : Int) * 5340631895099257617535663392800515060565344405521720962221914823040579508211759691246295228149664960111446223722433763224586659236367259376194378792960000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G029082E2LogY * q11EdgeS002G029082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G029082E2LogY) * q11EdgeS002G029082E2LogP6) / ((1 : Rat) - (q11EdgeS002G029082E2LogY ^ 2))))) + ((q11EdgeS002G029082E2LogK : Rat) * L2.hi)) = N3.frac (-436521366947413888263484694114487129580410246129246037559865479683544784583017999149136294658667925152725596896780427424659744381913060818614204895488457182084549273447) (260773041752893438356233564101587649441667207300865281358491934718778296299402328674135509186995359380441710142696961094950520470525745086728241152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (14725186807279528678283674714052214471326675820199335321233571662023637611755459865391746808531384421683187369579479588350651438134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2427559952317844371607119724000234118438792911600782255555415828654808867368981677839225103704393163687021010782924437829357572380166936080088353996800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (26703159475496288087678316964002575302826722027608604811109574115202897541058798456231476140748324800557231118612168816122933296181836296880971893964800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4235801861843909136045991536894608208993013836957352564025827651782447892573886202317042753415752220494038042279712410396178352334875816 : Int) * 2427559952317844371607119724000234118438792911600782255555415828654808867368981677839225103704393163687021010782924437829357572380166936080088353996800000000000 + (51096575252635551028564016114524724933048026135476045112889137862805561384260605461615932709449943768217885575111325053690885619351177180470742208637 : Int) * 14725186807279528678283674714052214471326675820199335321233571662023637611755459865391746808531384421683187369579479588350651438134765625) * (26703159475496288087678316964002575302826722027608604811109574115202897541058798456231476140748324800557231118612168816122933296181836296880971893964800000000000 : Int) = (-7681348569325377335849279008474975135414687659565856702463731070091589947812659951210780502686406889846177505354617793416350925405595488078365828908863177362081 : Int) * 14725186807279528678283674714052214471326675820199335321233571662023637611755459865391746808531384421683187369579479588350651438134765625 * 2427559952317844371607119724000234118438792911600782255555415828654808867368981677839225103704393163687021010782924437829357572380166936080088353996800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G029082E2LogY * q11EdgeS002G029082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082E2LogY) * q11EdgeS002G029082E2LogP6) / ((1 : Rat) - (q11EdgeS002G029082E2LogY ^ 2))))) = N3.frac (-7681348569325377335849279008474975135414687659565856702463731070091589947812659951210780502686406889846177505354617793416350925405595488078365828908863177362081) (26703159475496288087678316964002575302826722027608604811109574115202897541058798456231476140748324800557231118612168816122933296181836296880971893964800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (26703159475496288087678316964002575302826722027608604811109574115202897541058798456231476140748324800557231118612168816122933296181836296880971893964800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (824654463859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (26703159475496288087678316964002575302826722027608604811109574115202897541058798456231476140748324800557231118612168816122933296181836296880971893964800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7681348569325377335849279008474975135414687659565856702463731070091589947812659951210780502686406889846177505354617793416350925405595488078365828908863177362081 : Int) * 824654463859 + (1 : Int) * 26703159475496288087678316964002575302826722027608604811109574115202897541058798456231476140748324800557231118612168816122933296181836296880971893964800000000000) * (26703159475496288087678316964002575302826722027608604811109574115202897541058798456231476140748324800557231118612168816122933296181836296880971893964800000000000 : Int) = (-7681348569292996307617723818508371621401218776217004989245094207931904395343840040185400537107502255083448714375682413947354250792006705738738725881663177362081 : Int) * 26703159475496288087678316964002575302826722027608604811109574115202897541058798456231476140748324800557231118612168816122933296181836296880971893964800000000000 * 824654463859 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G029082E2LogY * q11EdgeS002G029082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082E2LogY) * q11EdgeS002G029082E2LogP6) / ((1 : Rat) - (q11EdgeS002G029082E2LogY ^ 2))))) + ((q11EdgeS002G029082E2LogUp - q11EdgeS002G029082E2LogDown) / q11EdgeS002G029082E2LogDown)) = N3.frac (-7681348569292996307617723818508371621401218776217004989245094207931904395343840040185400537107502255083448714375682413947354250792006705738738725881663177362081) (26703159475496288087678316964002575302826722027608604811109574115202897541058798456231476140748324800557231118612168816122933296181836296880971893964800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G029082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (26703159475496288087678316964002575302826722027608604811109574115202897541058798456231476140748324800557231118612168816122933296181836296880971893964800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (260773041752893438356233564101587649441667207300865281358491934718778296299402328674135509186995359380441710142696961094950520470525745086728241152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7681348569292996307617723818508371621401218776217004989245094207931904395343840040185400537107502255083448714375682413947354250792006705738738725881663177362081 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 26703159475496288087678316964002575302826722027608604811109574115202897541058798456231476140748324800557231118612168816122933296181836296880971893964800000000000) * (260773041752893438356233564101587649441667207300865281358491934718778296299402328674135509186995359380441710142696961094950520470525745086728241152000000000000000000000 : Int) = (-436521366936119887444705947712670679925055075564754695384037713094692599084260563507441772385068581878476666172549709536744116569100437736606403454180644670524237322393 : Int) * 26703159475496288087678316964002575302826722027608604811109574115202897541058798456231476140748324800557231118612168816122933296181836296880971893964800000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G029082E2LogY * q11EdgeS002G029082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082E2LogY) * q11EdgeS002G029082E2LogP6) / ((1 : Rat) - (q11EdgeS002G029082E2LogY ^ 2))))) + ((q11EdgeS002G029082E2LogUp - q11EdgeS002G029082E2LogDown) / q11EdgeS002G029082E2LogDown)) + ((q11EdgeS002G029082E2LogK : Rat) * L2.lo)) = N3.frac (-436521366936119887444705947712670679925055075564754695384037713094692599084260563507441772385068581878476666172549709536744116569100437736606403454180644670524237322393) (260773041752893438356233564101587649441667207300865281358491934718778296299402328674135509186995359380441710142696961094950520470525745086728241152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (260773041752893438356233564101587649441667207300865281358491934718778296299402328674135509186995359380441710142696961094950520470525745086728241152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1840528896335 : Int) * 260773041752893438356233564101587649441667207300865281358491934718778296299402328674135509186995359380441710142696961094950520470525745086728241152000000000000000000000 ≤ (-436521366947413888263484694114487129580410246129246037559865479683544784583017999149136294658667925152725596896780427424659744381913060818614204895488457182084549273447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18185412488480295497401499779914412387116552218681473506502828821193063562122259540677242737215706697751153103047434753273988090487038371787463027339203493010895536128 rfl
  have hInt115 : (-436521366947413888263484694114487129580410246129246037559865479683544784583017999149136294658667925152725596896780427424659744381913060818614204895488457182084549273447 : Int) * 1099511627776 < ((-1840528896335 : Int)+1) * 260773041752893438356233564101587649441667207300865281358491934718778296299402328674135509186995359380441710142696961094950520470525745086728241152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 242587629264413142858832064321673237054550655082183807851989105897585232737280069133458266449779652682690557039649526341676532380038706714940778124660796506989104463871 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G029082E2LogY * q11EdgeS002G029082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G029082E2LogY) * q11EdgeS002G029082E2LogP6) / ((1 : Rat) - (q11EdgeS002G029082E2LogY ^ 2))))) + ((q11EdgeS002G029082E2LogK : Rat) * L2.hi))) = N3.frac (-1840528896335) 1099511627776 := root129_rdn_cert (-1840528896335 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (260773041752893438356233564101587649441667207300865281358491934718778296299402328674135509186995359380441710142696961094950520470525745086728241152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1840528896287 : Int)-1) * 260773041752893438356233564101587649441667207300865281358491934718778296299402328674135509186995359380441710142696961094950520470525745086728241152000000000000000000000 < (-436521366936119887444705947712670679925055075564754695384037713094692599084260563507441772385068581878476666172549709536744116569100437736606403454180644670524237322393 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 179737674461384937408331510738012671410754230281402491984835310232503625273316091844210664862473220243365966719442919505185359754524720358911989734836614394740874412031 rfl
  have hInt119 : (-436521366936119887444705947712670679925055075564754695384037713094692599084260563507441772385068581878476666172549709536744116569100437736606403454180644670524237322393 : Int) * 1099511627776 ≤ (-1840528896287 : Int) * 260773041752893438356233564101587649441667207300865281358491934718778296299402328674135509186995359380441710142696961094950520470525745086728241152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81035367291508500947902053363574978030912977019462789373656624486274671026086236829924844324522139137075743423254041589765160716001024727816251417163385605259125587968 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G029082E2LogY * q11EdgeS002G029082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082E2LogY) * q11EdgeS002G029082E2LogP6) / ((1 : Rat) - (q11EdgeS002G029082E2LogY ^ 2))))) + ((q11EdgeS002G029082E2LogUp - q11EdgeS002G029082E2LogDown) / q11EdgeS002G029082E2LogDown)) + ((q11EdgeS002G029082E2LogK : Rat) * L2.lo))) = N3.frac (-1840528896287) 1099511627776 := root129_rup_cert (-1840528896287 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G029082E2LogPositive.lo = N3.frac (-1840528896335) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G029082E2LogPositive.hi = N3.frac (-1840528896287) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1840528896335 : Int) * 1099511627776 = (-1840528896335 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G029082E2LogY * q11EdgeS002G029082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G029082E2LogY) * q11EdgeS002G029082E2LogP6) / ((1 : Rat) - (q11EdgeS002G029082E2LogY ^ 2))))) + ((q11EdgeS002G029082E2LogK : Rat) * L2.hi))) = q11EdgeS002G029082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1840528896287 : Int) * 1099511627776 = (-1840528896287 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G029082E2LogY * q11EdgeS002G029082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082E2LogY) * q11EdgeS002G029082E2LogP6) / ((1 : Rat) - (q11EdgeS002G029082E2LogY ^ 2))))) + ((q11EdgeS002G029082E2LogUp - q11EdgeS002G029082E2LogDown) / q11EdgeS002G029082E2LogDown)) + ((q11EdgeS002G029082E2LogK : Rat) * L2.lo))) = q11EdgeS002G029082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G029082E2LogValue : QI := ⟨((-1840528896335 : Rat) / 1099511627776), ((-1840528896287 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G029082E2LogValue_exact : logI q11EdgeS002G029082E2LogArgument = q11EdgeS002G029082E2LogValue := by
  refine q11LogI082_exact q11EdgeS002G029082E2LogArgument q11EdgeS002G029082E2LogK q11EdgeS002G029082E2LogPositive q11EdgeS002G029082E2LogValue q11EdgeS002G029082E2LogK_exact q11EdgeS002G029082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082E2LogArgument = N3.frac (72544773779939507685925347040217447921) (386895728095051713413007314598025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (386895728095051713413007314598025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 386895728095051713413007314598024999999 rfl
  have hInt7 : (0 : Int) * 386895728095051713413007314598025000000 < (72544773779939507685925347040217447921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72544773779939507685925347040217447920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G029082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G029082E2LogPositive.lo = N3.frac (-1840528896335) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G029082E2LogPositive.hi = N3.frac (-1840528896287) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G029082E2LogValue.lo = N3.frac (-1840528896335) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G029082E2LogValue.hi = N3.frac (-1840528896287) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1840528896335 : Int) * 1099511627776 = (-1840528896335 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G029082E2LogPositive.lo = q11EdgeS002G029082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1840528896287 : Int) * 1099511627776 = (-1840528896287 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G029082E2LogPositive.hi = q11EdgeS002G029082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G029082E2AtanMagnitude : Rat := ((7639879690800051161 : Rat) / 3765237321875000000)
def q11EdgeS002G029082E2AtanReduced : Rat := ((3765237321875000000 : Rat) / 7639879690800051161)
def q11EdgeS002G029082E2AtanRatio : Rat := ((-109405047050051161 : Rat) / 19044996703475102322)
def q11EdgeS002G029082E2AtanDown : Rat := ((-789525743 : Rat) / 137438953472)
def q11EdgeS002G029082E2AtanUp : Rat := ((-6316205943 : Rat) / 1099511627776)
def q11EdgeS002G029082E2AtanIndex : Nat := 2
theorem q11EdgeS002G029082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G029082E2AtanArgument = q11EdgeS002G029082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS002G029082E2AtanArgument = N3.frac (7639879690800051161) (3765237321875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt5 : (0 : Int) * 3765237321875000000 ≤ (7639879690800051161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7639879690800051161 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G029082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G029082E2AtanMagnitude = N3.frac (7639879690800051161) (3765237321875000000) := rfl
  have hInt8 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7639879690800051161 : Int) * 3765237321875000000 = (7639879690800051161 : Int) * 3765237321875000000 := rfl
  have hBridge11 : q11EdgeS002G029082E2AtanArgument = q11EdgeS002G029082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G029082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS002G029082E2AtanMagnitude = q11EdgeS002G029082E2AtanReduced := by
  have hBridge1 : q11EdgeS002G029082E2AtanMagnitude = N3.frac (7639879690800051161) (3765237321875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt5 : (1 : Int) * 3765237321875000000 < (7639879690800051161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3874642368925051160 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G029082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3765237321875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7639879690800051161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7639879690800051161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3765237321875000000 * (7639879690800051161 : Int) = (3765237321875000000 : Int) * 1 * (7639879690800051161 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G029082E2AtanMagnitude) = N3.frac (3765237321875000000) (7639879690800051161) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G029082E2AtanReduced = N3.frac (3765237321875000000) (7639879690800051161) := rfl
  have hInt14 : (7639879690800051161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7639879690800051161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3765237321875000000 : Int) * 7639879690800051161 = (3765237321875000000 : Int) * 7639879690800051161 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G029082E2AtanMagnitude) = q11EdgeS002G029082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G029082E2AtanIndex_exact : atIdx q11EdgeS002G029082E2AtanReduced = q11EdgeS002G029082E2AtanIndex := by
  have hBridge1 : q11EdgeS002G029082E2AtanReduced = N3.frac (3765237321875000000) (7639879690800051161) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (7639879690800051161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7639879690800051160 rfl
  have hInt12 : (1 : Int) * 7639879690800051161 ≤ (3765237321875000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22482018884199948839 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G029082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (7639879690800051161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7639879690800051160 rfl
  have hInt24 : (3 : Int) * 7639879690800051161 ≤ (3765237321875000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7202259502599846517 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS002G029082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (7639879690800051161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7639879690800051160 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (3765237321875000000 : Int) * 8 < (5 : Int) * 7639879690800051161 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8077499879000255804 rfl
  have hBridge37 : q11EdgeS002G029082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS002G029082E2AtanIndex]
theorem q11EdgeS002G029082E2AtanRatio_exact : (q11EdgeS002G029082E2AtanReduced - (q11EdgeS002G029082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS002G029082E2AtanReduced * ((q11EdgeS002G029082E2AtanIndex : Rat) / 4)) = q11EdgeS002G029082E2AtanRatio := by
  have hBridge1 : q11EdgeS002G029082E2AtanReduced = N3.frac (3765237321875000000) (7639879690800051161) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS002G029082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS002G029082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS002G029082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G029082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7639879690800051161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15279759381600102322 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3765237321875000000 : Int) * 2 - (1 : Int) * 7639879690800051161) * (15279759381600102322 : Int) = (-109405047050051161 : Int) * 7639879690800051161 * 2 := rfl
  have hBridge16 : (q11EdgeS002G029082E2AtanReduced - ((q11EdgeS002G029082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-109405047050051161) (15279759381600102322) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7639879690800051161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7639879690800051161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3765237321875000000 : Int) * (1 : Int) * (7639879690800051161 : Int) = (1882618660937500000 : Int) * 7639879690800051161 * 2 := rfl
  have hBridge22 : (q11EdgeS002G029082E2AtanReduced * ((q11EdgeS002G029082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (1882618660937500000) (7639879690800051161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7639879690800051161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7639879690800051161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 7639879690800051161 + (1882618660937500000 : Int) * 1) * (7639879690800051161 : Int) = (9522498351737551161 : Int) * 1 * 7639879690800051161 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G029082E2AtanReduced * ((q11EdgeS002G029082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (9522498351737551161) (7639879690800051161) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (15279759381600102322 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7639879690800051161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19044996703475102322 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9522498351737551161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-109405047050051161 : Int) * 7639879690800051161 * (19044996703475102322 : Int) = (-109405047050051161 : Int) * 15279759381600102322 * (9522498351737551161 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G029082E2AtanReduced - ((q11EdgeS002G029082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G029082E2AtanReduced * ((q11EdgeS002G029082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-109405047050051161) (19044996703475102322) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G029082E2AtanRatio = N3.frac (-109405047050051161) (19044996703475102322) := rfl
  have hInt35 : (19044996703475102322 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19044996703475102322 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-109405047050051161 : Int) * 19044996703475102322 = (-109405047050051161 : Int) * 19044996703475102322 := rfl
  have hBridge38 : ((q11EdgeS002G029082E2AtanReduced - ((q11EdgeS002G029082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G029082E2AtanReduced * ((q11EdgeS002G029082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G029082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G029082E2AtanDown_exact : rdn q11EdgeS002G029082E2AtanRatio = q11EdgeS002G029082E2AtanDown := by
  have hBridge1 : q11EdgeS002G029082E2AtanRatio = N3.frac (-109405047050051161) (19044996703475102322) := rfl
  have hInt2 : 0 < (19044996703475102322 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-6316205944 : Int) * 19044996703475102322 ≤ (-109405047050051161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13038227767035954032 rfl
  have hInt4 : (-109405047050051161 : Int) * 1099511627776 < ((-6316205944 : Int)+1) * 19044996703475102322 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6006768936439148289 rfl
  have hBridge5 : (rdn q11EdgeS002G029082E2AtanRatio) = N3.frac (-6316205944) 1099511627776 := root129_rdn_cert (-6316205944 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G029082E2AtanDown = N3.frac (-789525743) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-6316205944 : Int) * 137438953472 = (-789525743 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G029082E2AtanRatio) = q11EdgeS002G029082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G029082E2AtanUp_exact : rup q11EdgeS002G029082E2AtanRatio = q11EdgeS002G029082E2AtanUp := by
  have hBridge1 : q11EdgeS002G029082E2AtanRatio = N3.frac (-109405047050051161) (19044996703475102322) := rfl
  have hInt2 : 0 < (19044996703475102322 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-6316205943 : Int)-1) * 19044996703475102322 < (-109405047050051161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13038227767035954031 rfl
  have hInt4 : (-109405047050051161 : Int) * 1099511627776 ≤ (-6316205943 : Int) * 19044996703475102322 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6006768936439148290 rfl
  have hBridge5 : (rup q11EdgeS002G029082E2AtanRatio) = N3.frac (-6316205943) 1099511627776 := root129_rup_cert (-6316205943 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G029082E2AtanUp = N3.frac (-6316205943) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-6316205943 : Int) * 1099511627776 = (-6316205943 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G029082E2AtanRatio) = q11EdgeS002G029082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G029082E2AtanH0 : Rat := ((8332913189473498646413919771927488072363836976578543551705621340894327384125313482991844970016838830313681996996837 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS002G029082E2AtanH1 : Rat := ((147045623056187577645578805175225711898634029791581991829010850431932063368981042851015908027 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS002G029082E2AtanH2 : Rat := ((4670700665488246384513988177635680190148223613856294357974623125093797 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS002G029082E2AtanH3 : Rat := ((35323473762003499421356558784414013847753842175 : Rat) / (693 * 2 ^ 148))
def q11EdgeS002G029082E2AtanH4 : Rat := ((207778515088174652084183 : Rat) / (99 * 2 ^ 74))
def q11EdgeS002G029082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G029082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G029082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G029082E2AtanP1 : Rat := ((623350898859702049 : Rat) / (1 * 2 ^ 74))
def q11EdgeS002G029082E2AtanP2 : Rat := ((388566343109198493252267617054798401 : Rat) / (1 * 2 ^ 148))
def q11EdgeS002G029082E2AtanP3 : Rat := ((242213179243746274172462935024115842750671628621623649 : Rat) / (1 * 2 ^ 222))
def q11EdgeS002G029082E2AtanP4 : Rat := ((150983802997255367380211919761180426851444204230525799074363698752156801 : Rat) / (1 * 2 ^ 296))
def q11EdgeS002G029082E2AtanP5 : Rat := ((94115889311595309594327788326451714090781460926874856851329678207351196528605242988985249 : Rat) / (1 * 2 ^ 370))
def q11EdgeS002G029082E2AtanP6 : Rat := ((58667224199363160932847929676680551534016696693926348321945561006273211286851031422935773582677104996075201 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS002G029082E2AtanH6_exact : hsum (-q11EdgeS002G029082E2AtanDown ^ 2) 6 0 = q11EdgeS002G029082E2AtanH6 := by
  have hBridge1 : q11EdgeS002G029082E2AtanDown = N3.frac (-789525743) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-789525743 : Int) * (-789525743 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (623350898859702049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G029082E2AtanDown * q11EdgeS002G029082E2AtanDown) = N3.frac (623350898859702049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082E2AtanDown ^ 2) = (q11EdgeS002G029082E2AtanDown * q11EdgeS002G029082E2AtanDown) := pow_two q11EdgeS002G029082E2AtanDown
  have hBridge8 : (q11EdgeS002G029082E2AtanDown ^ 2) = N3.frac (623350898859702049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082E2AtanDown ^ 2)) = N3.frac (-623350898859702049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (623350898859702049) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G029082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G029082E2AtanH5_exact : hsum (-q11EdgeS002G029082E2AtanDown ^ 2) 5 1 = q11EdgeS002G029082E2AtanH5 := by
  have hBridge1 : q11EdgeS002G029082E2AtanDown = N3.frac (-789525743) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-789525743 : Int) * (-789525743 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (623350898859702049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G029082E2AtanDown * q11EdgeS002G029082E2AtanDown) = N3.frac (623350898859702049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082E2AtanDown ^ 2) = (q11EdgeS002G029082E2AtanDown * q11EdgeS002G029082E2AtanDown) := pow_two q11EdgeS002G029082E2AtanDown
  have hBridge8 : (q11EdgeS002G029082E2AtanDown ^ 2) = N3.frac (623350898859702049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082E2AtanDown ^ 2)) = N3.frac (-623350898859702049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (623350898859702049) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-623350898859702049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G029082E2AtanDown ^ 2)) * q11EdgeS002G029082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G029082E2AtanDown ^ 2)) * q11EdgeS002G029082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G029082E2AtanDown ^ 2)) * q11EdgeS002G029082E2AtanH6)) = q11EdgeS002G029082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082E2AtanDown ^ 2) 5 0 q11EdgeS002G029082E2AtanH6 q11EdgeS002G029082E2AtanH5 q11EdgeS002G029082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1588a3cb30626f42 : q11EdgeS002G029082E2AtanH4 = N3.frac (207778515088174652084183) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G029082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082E2AtanH4_exact : hsum (-q11EdgeS002G029082E2AtanDown ^ 2) 4 2 = q11EdgeS002G029082E2AtanH4 := by
  have hBridge1 : q11EdgeS002G029082E2AtanDown = N3.frac (-789525743) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-789525743 : Int) * (-789525743 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (623350898859702049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G029082E2AtanDown * q11EdgeS002G029082E2AtanDown) = N3.frac (623350898859702049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082E2AtanDown ^ 2) = (q11EdgeS002G029082E2AtanDown * q11EdgeS002G029082E2AtanDown) := pow_two q11EdgeS002G029082E2AtanDown
  have hBridge8 : (q11EdgeS002G029082E2AtanDown ^ 2) = N3.frac (623350898859702049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082E2AtanDown ^ 2)) = N3.frac (-623350898859702049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (623350898859702049) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082E2AtanH4 = N3.frac (207778515088174652084183) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1588a3cb30626f42
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-623350898859702049 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-623350898859702049 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G029082E2AtanDown ^ 2)) * q11EdgeS002G029082E2AtanH5) = N3.frac (-623350898859702049) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-623350898859702049 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207778515088174652084183 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G029082E2AtanDown ^ 2)) * q11EdgeS002G029082E2AtanH5)) = N3.frac (207778515088174652084183) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207778515088174652084183 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207778515088174652084183 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G029082E2AtanDown ^ 2)) * q11EdgeS002G029082E2AtanH5)) = q11EdgeS002G029082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082E2AtanDown ^ 2) 4 1 q11EdgeS002G029082E2AtanH5 q11EdgeS002G029082E2AtanH4 q11EdgeS002G029082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b367567ed6acfc20 : q11EdgeS002G029082E2AtanH3 = N3.frac (35323473762003499421356558784414013847753842175) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G029082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082E2AtanH3_exact : hsum (-q11EdgeS002G029082E2AtanDown ^ 2) 3 3 = q11EdgeS002G029082E2AtanH3 := by
  have hBridge1 : q11EdgeS002G029082E2AtanDown = N3.frac (-789525743) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-789525743 : Int) * (-789525743 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (623350898859702049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G029082E2AtanDown * q11EdgeS002G029082E2AtanDown) = N3.frac (623350898859702049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082E2AtanDown ^ 2) = (q11EdgeS002G029082E2AtanDown * q11EdgeS002G029082E2AtanDown) := pow_two q11EdgeS002G029082E2AtanDown
  have hBridge8 : (q11EdgeS002G029082E2AtanDown ^ 2) = N3.frac (623350898859702049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082E2AtanDown ^ 2)) = N3.frac (-623350898859702049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (623350898859702049) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082E2AtanH3 = N3.frac (35323473762003499421356558784414013847753842175) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b367567ed6acfc20
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082E2AtanH4 = N3.frac (207778515088174652084183) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1588a3cb30626f42
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-623350898859702049 : Int) * (207778515088174652084183 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-129518924143947833716994208712968245590967 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082E2AtanDown ^ 2)) * q11EdgeS002G029082E2AtanH4) = N3.frac (-129518924143947833716994208712968245590967) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-129518924143947833716994208712968245590967 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35323473762003499421356558784414013847753842175 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G029082E2AtanDown ^ 2)) * q11EdgeS002G029082E2AtanH4)) = N3.frac (35323473762003499421356558784414013847753842175) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35323473762003499421356558784414013847753842175 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35323473762003499421356558784414013847753842175 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G029082E2AtanDown ^ 2)) * q11EdgeS002G029082E2AtanH4)) = q11EdgeS002G029082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082E2AtanDown ^ 2) 3 2 q11EdgeS002G029082E2AtanH4 q11EdgeS002G029082E2AtanH3 q11EdgeS002G029082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d3b8db6eb33bcaeb : q11EdgeS002G029082E2AtanH2 = N3.frac (4670700665488246384513988177635680190148223613856294357974623125093797) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G029082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082E2AtanH2_exact : hsum (-q11EdgeS002G029082E2AtanDown ^ 2) 2 4 = q11EdgeS002G029082E2AtanH2 := by
  have hBridge1 : q11EdgeS002G029082E2AtanDown = N3.frac (-789525743) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-789525743 : Int) * (-789525743 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (623350898859702049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G029082E2AtanDown * q11EdgeS002G029082E2AtanDown) = N3.frac (623350898859702049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082E2AtanDown ^ 2) = (q11EdgeS002G029082E2AtanDown * q11EdgeS002G029082E2AtanDown) := pow_two q11EdgeS002G029082E2AtanDown
  have hBridge8 : (q11EdgeS002G029082E2AtanDown ^ 2) = N3.frac (623350898859702049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082E2AtanDown ^ 2)) = N3.frac (-623350898859702049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (623350898859702049) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082E2AtanH2 = N3.frac (4670700665488246384513988177635680190148223613856294357974623125093797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_d3b8db6eb33bcaeb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082E2AtanH3 = N3.frac (35323473762003499421356558784414013847753842175) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b367567ed6acfc20
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-623350898859702049 : Int) * (35323473762003499421356558784414013847753842175 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-22018919120391982414437238094164811882331469771964875315470116575 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082E2AtanDown ^ 2)) * q11EdgeS002G029082E2AtanH3) = N3.frac (-22018919120391982414437238094164811882331469771964875315470116575) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-22018919120391982414437238094164811882331469771964875315470116575 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4670700665488246384513988177635680190148223613856294357974623125093797 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G029082E2AtanDown ^ 2)) * q11EdgeS002G029082E2AtanH3)) = N3.frac (4670700665488246384513988177635680190148223613856294357974623125093797) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4670700665488246384513988177635680190148223613856294357974623125093797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4670700665488246384513988177635680190148223613856294357974623125093797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G029082E2AtanDown ^ 2)) * q11EdgeS002G029082E2AtanH3)) = q11EdgeS002G029082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082E2AtanDown ^ 2) 2 3 q11EdgeS002G029082E2AtanH3 q11EdgeS002G029082E2AtanH2 q11EdgeS002G029082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_334d4cc349bbed25 : q11EdgeS002G029082E2AtanH1 = N3.frac (147045623056187577645578805175225711898634029791581991829010850431932063368981042851015908027) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G029082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082E2AtanH1_exact : hsum (-q11EdgeS002G029082E2AtanDown ^ 2) 1 5 = q11EdgeS002G029082E2AtanH1 := by
  have hBridge1 : q11EdgeS002G029082E2AtanDown = N3.frac (-789525743) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-789525743 : Int) * (-789525743 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (623350898859702049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G029082E2AtanDown * q11EdgeS002G029082E2AtanDown) = N3.frac (623350898859702049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082E2AtanDown ^ 2) = (q11EdgeS002G029082E2AtanDown * q11EdgeS002G029082E2AtanDown) := pow_two q11EdgeS002G029082E2AtanDown
  have hBridge8 : (q11EdgeS002G029082E2AtanDown ^ 2) = N3.frac (623350898859702049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082E2AtanDown ^ 2)) = N3.frac (-623350898859702049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (623350898859702049) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082E2AtanH1 = N3.frac (147045623056187577645578805175225711898634029791581991829010850431932063368981042851015908027) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_334d4cc349bbed25
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082E2AtanH2 = N3.frac (4670700665488246384513988177635680190148223613856294357974623125093797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_d3b8db6eb33bcaeb
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-623350898859702049 : Int) * (4670700665488246384513988177635680190148223613856294357974623125093797 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-2911485458136706924617956826274102268844876177781263785538255837336707684825626598090053 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082E2AtanDown ^ 2)) * q11EdgeS002G029082E2AtanH2) = N3.frac (-2911485458136706924617956826274102268844876177781263785538255837336707684825626598090053) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-2911485458136706924617956826274102268844876177781263785538255837336707684825626598090053 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (147045623056187577645578805175225711898634029791581991829010850431932063368981042851015908027 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G029082E2AtanDown ^ 2)) * q11EdgeS002G029082E2AtanH2)) = N3.frac (147045623056187577645578805175225711898634029791581991829010850431932063368981042851015908027) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (147045623056187577645578805175225711898634029791581991829010850431932063368981042851015908027 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (147045623056187577645578805175225711898634029791581991829010850431932063368981042851015908027 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G029082E2AtanDown ^ 2)) * q11EdgeS002G029082E2AtanH2)) = q11EdgeS002G029082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082E2AtanDown ^ 2) 1 4 q11EdgeS002G029082E2AtanH2 q11EdgeS002G029082E2AtanH1 q11EdgeS002G029082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_968ad8b154b43e31 : q11EdgeS002G029082E2AtanH0 = N3.frac (8332913189473498646413919771927488072363836976578543551705621340894327384125313482991844970016838830313681996996837) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G029082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082E2AtanH0_exact : hsum (-q11EdgeS002G029082E2AtanDown ^ 2) 0 6 = q11EdgeS002G029082E2AtanH0 := by
  have hBridge1 : q11EdgeS002G029082E2AtanDown = N3.frac (-789525743) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-789525743 : Int) * (-789525743 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (623350898859702049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G029082E2AtanDown * q11EdgeS002G029082E2AtanDown) = N3.frac (623350898859702049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082E2AtanDown ^ 2) = (q11EdgeS002G029082E2AtanDown * q11EdgeS002G029082E2AtanDown) := pow_two q11EdgeS002G029082E2AtanDown
  have hBridge8 : (q11EdgeS002G029082E2AtanDown ^ 2) = N3.frac (623350898859702049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082E2AtanDown ^ 2)) = N3.frac (-623350898859702049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (623350898859702049) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082E2AtanH0 = N3.frac (8332913189473498646413919771927488072363836976578543551705621340894327384125313482991844970016838830313681996996837) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_968ad8b154b43e31
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082E2AtanH1 = N3.frac (147045623056187577645578805175225711898634029791581991829010850431932063368981042851015908027) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_334d4cc349bbed25
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-623350898859702049 : Int) * (147045623056187577645578805175225711898634029791581991829010850431932063368981042851015908027 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-91661021305459454419702376565994689464816156000680743160192657395390425335611768313268092062091036108407447323 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082E2AtanDown ^ 2)) * q11EdgeS002G029082E2AtanH1) = N3.frac (-91661021305459454419702376565994689464816156000680743160192657395390425335611768313268092062091036108407447323) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-91661021305459454419702376565994689464816156000680743160192657395390425335611768313268092062091036108407447323 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8332913189473498646413919771927488072363836976578543551705621340894327384125313482991844970016838830313681996996837 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G029082E2AtanDown ^ 2)) * q11EdgeS002G029082E2AtanH1)) = N3.frac (8332913189473498646413919771927488072363836976578543551705621340894327384125313482991844970016838830313681996996837) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8332913189473498646413919771927488072363836976578543551705621340894327384125313482991844970016838830313681996996837 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8332913189473498646413919771927488072363836976578543551705621340894327384125313482991844970016838830313681996996837 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G029082E2AtanDown ^ 2)) * q11EdgeS002G029082E2AtanH1)) = q11EdgeS002G029082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082E2AtanDown ^ 2) 0 5 q11EdgeS002G029082E2AtanH1 q11EdgeS002G029082E2AtanH0 q11EdgeS002G029082E2AtanH1_exact hBridge33
theorem q11EdgeS002G029082E2AtanP0_exact : (q11EdgeS002G029082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G029082E2AtanP0 := by
  have hBridge1 : q11EdgeS002G029082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G029082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_efc41d8b42685ad6 : q11EdgeS002G029082E2AtanP1 = N3.frac (623350898859702049) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G029082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082E2AtanP1_exact : (q11EdgeS002G029082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G029082E2AtanP1 := by
  have hBridge1 : q11EdgeS002G029082E2AtanP1 = N3.frac (623350898859702049) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_efc41d8b42685ad6
  have hBridge2 : q11EdgeS002G029082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G029082E2AtanDown = N3.frac (-789525743) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-789525743 : Int) * (-789525743 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (623350898859702049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G029082E2AtanDown * q11EdgeS002G029082E2AtanDown) = N3.frac (623350898859702049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082E2AtanDown ^ 2) = (q11EdgeS002G029082E2AtanDown * q11EdgeS002G029082E2AtanDown) := pow_two q11EdgeS002G029082E2AtanDown
  have hBridge10 : (q11EdgeS002G029082E2AtanDown ^ 2) = N3.frac (623350898859702049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (623350898859702049 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (623350898859702049 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082E2AtanP0 * (q11EdgeS002G029082E2AtanDown ^ 2)) = N3.frac (623350898859702049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (623350898859702049 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (623350898859702049 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082E2AtanP0 * (q11EdgeS002G029082E2AtanDown ^ 2)) = q11EdgeS002G029082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082E2AtanDown ^ 2) 0 q11EdgeS002G029082E2AtanP0 q11EdgeS002G029082E2AtanP1 q11EdgeS002G029082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6a601c930573edc3 : q11EdgeS002G029082E2AtanP2 = N3.frac (388566343109198493252267617054798401) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G029082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082E2AtanP2_exact : (q11EdgeS002G029082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G029082E2AtanP2 := by
  have hBridge1 : q11EdgeS002G029082E2AtanP2 = N3.frac (388566343109198493252267617054798401) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_6a601c930573edc3
  have hBridge2 : q11EdgeS002G029082E2AtanP1 = N3.frac (623350898859702049) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_efc41d8b42685ad6
  have hBridge3 : q11EdgeS002G029082E2AtanDown = N3.frac (-789525743) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-789525743 : Int) * (-789525743 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (623350898859702049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G029082E2AtanDown * q11EdgeS002G029082E2AtanDown) = N3.frac (623350898859702049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082E2AtanDown ^ 2) = (q11EdgeS002G029082E2AtanDown * q11EdgeS002G029082E2AtanDown) := pow_two q11EdgeS002G029082E2AtanDown
  have hBridge10 : (q11EdgeS002G029082E2AtanDown ^ 2) = N3.frac (623350898859702049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (623350898859702049 : Int) * (623350898859702049 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (388566343109198493252267617054798401 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082E2AtanP1 * (q11EdgeS002G029082E2AtanDown ^ 2)) = N3.frac (388566343109198493252267617054798401) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (388566343109198493252267617054798401 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (388566343109198493252267617054798401 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082E2AtanP1 * (q11EdgeS002G029082E2AtanDown ^ 2)) = q11EdgeS002G029082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082E2AtanDown ^ 2) 1 q11EdgeS002G029082E2AtanP1 q11EdgeS002G029082E2AtanP2 q11EdgeS002G029082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f938ce8204d2e65e : q11EdgeS002G029082E2AtanP3 = N3.frac (242213179243746274172462935024115842750671628621623649) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G029082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082E2AtanP3_exact : (q11EdgeS002G029082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G029082E2AtanP3 := by
  have hBridge1 : q11EdgeS002G029082E2AtanP3 = N3.frac (242213179243746274172462935024115842750671628621623649) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f938ce8204d2e65e
  have hBridge2 : q11EdgeS002G029082E2AtanP2 = N3.frac (388566343109198493252267617054798401) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_6a601c930573edc3
  have hBridge3 : q11EdgeS002G029082E2AtanDown = N3.frac (-789525743) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-789525743 : Int) * (-789525743 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (623350898859702049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G029082E2AtanDown * q11EdgeS002G029082E2AtanDown) = N3.frac (623350898859702049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082E2AtanDown ^ 2) = (q11EdgeS002G029082E2AtanDown * q11EdgeS002G029082E2AtanDown) := pow_two q11EdgeS002G029082E2AtanDown
  have hBridge10 : (q11EdgeS002G029082E2AtanDown ^ 2) = N3.frac (623350898859702049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (388566343109198493252267617054798401 : Int) * (623350898859702049 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (242213179243746274172462935024115842750671628621623649 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082E2AtanP2 * (q11EdgeS002G029082E2AtanDown ^ 2)) = N3.frac (242213179243746274172462935024115842750671628621623649) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (242213179243746274172462935024115842750671628621623649 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (242213179243746274172462935024115842750671628621623649 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082E2AtanP2 * (q11EdgeS002G029082E2AtanDown ^ 2)) = q11EdgeS002G029082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082E2AtanDown ^ 2) 2 q11EdgeS002G029082E2AtanP2 q11EdgeS002G029082E2AtanP3 q11EdgeS002G029082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4235e3c0d51acf82 : q11EdgeS002G029082E2AtanP4 = N3.frac (150983802997255367380211919761180426851444204230525799074363698752156801) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G029082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082E2AtanP4_exact : (q11EdgeS002G029082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G029082E2AtanP4 := by
  have hBridge1 : q11EdgeS002G029082E2AtanP4 = N3.frac (150983802997255367380211919761180426851444204230525799074363698752156801) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_4235e3c0d51acf82
  have hBridge2 : q11EdgeS002G029082E2AtanP3 = N3.frac (242213179243746274172462935024115842750671628621623649) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f938ce8204d2e65e
  have hBridge3 : q11EdgeS002G029082E2AtanDown = N3.frac (-789525743) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-789525743 : Int) * (-789525743 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (623350898859702049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G029082E2AtanDown * q11EdgeS002G029082E2AtanDown) = N3.frac (623350898859702049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082E2AtanDown ^ 2) = (q11EdgeS002G029082E2AtanDown * q11EdgeS002G029082E2AtanDown) := pow_two q11EdgeS002G029082E2AtanDown
  have hBridge10 : (q11EdgeS002G029082E2AtanDown ^ 2) = N3.frac (623350898859702049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (242213179243746274172462935024115842750671628621623649 : Int) * (623350898859702049 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (150983802997255367380211919761180426851444204230525799074363698752156801 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082E2AtanP3 * (q11EdgeS002G029082E2AtanDown ^ 2)) = N3.frac (150983802997255367380211919761180426851444204230525799074363698752156801) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (150983802997255367380211919761180426851444204230525799074363698752156801 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (150983802997255367380211919761180426851444204230525799074363698752156801 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082E2AtanP3 * (q11EdgeS002G029082E2AtanDown ^ 2)) = q11EdgeS002G029082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082E2AtanDown ^ 2) 3 q11EdgeS002G029082E2AtanP3 q11EdgeS002G029082E2AtanP4 q11EdgeS002G029082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d107b6c98398af93 : q11EdgeS002G029082E2AtanP5 = N3.frac (94115889311595309594327788326451714090781460926874856851329678207351196528605242988985249) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G029082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082E2AtanP5_exact : (q11EdgeS002G029082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G029082E2AtanP5 := by
  have hBridge1 : q11EdgeS002G029082E2AtanP5 = N3.frac (94115889311595309594327788326451714090781460926874856851329678207351196528605242988985249) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_d107b6c98398af93
  have hBridge2 : q11EdgeS002G029082E2AtanP4 = N3.frac (150983802997255367380211919761180426851444204230525799074363698752156801) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_4235e3c0d51acf82
  have hBridge3 : q11EdgeS002G029082E2AtanDown = N3.frac (-789525743) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-789525743 : Int) * (-789525743 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (623350898859702049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G029082E2AtanDown * q11EdgeS002G029082E2AtanDown) = N3.frac (623350898859702049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082E2AtanDown ^ 2) = (q11EdgeS002G029082E2AtanDown * q11EdgeS002G029082E2AtanDown) := pow_two q11EdgeS002G029082E2AtanDown
  have hBridge10 : (q11EdgeS002G029082E2AtanDown ^ 2) = N3.frac (623350898859702049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (150983802997255367380211919761180426851444204230525799074363698752156801 : Int) * (623350898859702049 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (94115889311595309594327788326451714090781460926874856851329678207351196528605242988985249 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082E2AtanP4 * (q11EdgeS002G029082E2AtanDown ^ 2)) = N3.frac (94115889311595309594327788326451714090781460926874856851329678207351196528605242988985249) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (94115889311595309594327788326451714090781460926874856851329678207351196528605242988985249 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (94115889311595309594327788326451714090781460926874856851329678207351196528605242988985249 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082E2AtanP4 * (q11EdgeS002G029082E2AtanDown ^ 2)) = q11EdgeS002G029082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082E2AtanDown ^ 2) 4 q11EdgeS002G029082E2AtanP4 q11EdgeS002G029082E2AtanP5 q11EdgeS002G029082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7b061e03fb10536c : q11EdgeS002G029082E2AtanP6 = N3.frac (58667224199363160932847929676680551534016696693926348321945561006273211286851031422935773582677104996075201) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS002G029082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082E2AtanP6_exact : (q11EdgeS002G029082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G029082E2AtanP6 := by
  have hBridge1 : q11EdgeS002G029082E2AtanP6 = N3.frac (58667224199363160932847929676680551534016696693926348321945561006273211286851031422935773582677104996075201) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_7b061e03fb10536c
  have hBridge2 : q11EdgeS002G029082E2AtanP5 = N3.frac (94115889311595309594327788326451714090781460926874856851329678207351196528605242988985249) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_d107b6c98398af93
  have hBridge3 : q11EdgeS002G029082E2AtanDown = N3.frac (-789525743) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-789525743 : Int) * (-789525743 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (623350898859702049 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G029082E2AtanDown * q11EdgeS002G029082E2AtanDown) = N3.frac (623350898859702049) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082E2AtanDown ^ 2) = (q11EdgeS002G029082E2AtanDown * q11EdgeS002G029082E2AtanDown) := pow_two q11EdgeS002G029082E2AtanDown
  have hBridge10 : (q11EdgeS002G029082E2AtanDown ^ 2) = N3.frac (623350898859702049) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (94115889311595309594327788326451714090781460926874856851329678207351196528605242988985249 : Int) * (623350898859702049 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (58667224199363160932847929676680551534016696693926348321945561006273211286851031422935773582677104996075201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082E2AtanP5 * (q11EdgeS002G029082E2AtanDown ^ 2)) = N3.frac (58667224199363160932847929676680551534016696693926348321945561006273211286851031422935773582677104996075201) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58667224199363160932847929676680551534016696693926348321945561006273211286851031422935773582677104996075201 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (58667224199363160932847929676680551534016696693926348321945561006273211286851031422935773582677104996075201 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082E2AtanP5 * (q11EdgeS002G029082E2AtanDown ^ 2)) = q11EdgeS002G029082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082E2AtanDown ^ 2) 5 q11EdgeS002G029082E2AtanP5 q11EdgeS002G029082E2AtanP6 q11EdgeS002G029082E2AtanP5_exact hBridge19
def q11EdgeS002G029082E2AtanSeries : QI := ⟨((-1615571502512122340179634671734761014181427774594483220110146044626636634086605631037729624794648084575533538293418232600563270668915166441063894567 : Rat) / (45045 * 2 ^ 481)), ((-1615571502256337571930450199657562979753644580138688607149572925594195371473485230649740956162788963588137443540892885841897725705748223684561547737 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS002G029082E2AtanShifted : QI := ⟨((12281408912956020174341067996382031692045856536157962445611247475136669104758009603408746211302219886660480738710732213066353573106922299164226218591607833657995401 : Rat) / (4295825958251953125 * 2 ^ 481)), ((2456281782596082742153721236280784958071512449674064202482949421893963011655833599661253606437807025994358768125933890322172202986326904928158378006326386251085387 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS002G029082E2AtanPositive : QI := ⟨((5969776621282512577674940732892841338372407846888919276565096834853591115334565801089141954497582687086691090611254841001751514535696200850014151230223556089661877 : Rat) / (859165191650390625 * 2 ^ 481)), ((29848883106436956424936346734061928218501862362291141862396819047378589881529942758129720002393375245477479572977239904857828922233642678625262234461100317693054839 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS002G029082E2AtanValue : QI := ⟨((611819512679 : Rat) / 549755813888), ((76477439085 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_78ccaf99781696c3 : q11EdgeS002G029082E2AtanSeries.lo = N3.frac (-1615571502512122340179634671734761014181427774594483220110146044626636634086605631037729624794648084575533538293418232600563270668915166441063894567) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G029082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cc74139803edb427 : q11EdgeS002G029082E2AtanSeries.hi = N3.frac (-1615571502256337571930450199657562979753644580138688607149572925594195371473485230649740956162788963588137443540892885841897725705748223684561547737) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G029082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082E2AtanSeries_exact : atser q11EdgeS002G029082E2AtanRatio = q11EdgeS002G029082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G029082E2AtanRatio q11EdgeS002G029082E2AtanDown q11EdgeS002G029082E2AtanUp q11EdgeS002G029082E2AtanH0 q11EdgeS002G029082E2AtanP6 q11EdgeS002G029082E2AtanSeries
    q11EdgeS002G029082E2AtanDown_exact q11EdgeS002G029082E2AtanUp_exact q11EdgeS002G029082E2AtanH0_exact q11EdgeS002G029082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082E2AtanDown = N3.frac (-789525743) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G029082E2AtanUp = N3.frac (-6316205943) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G029082E2AtanH0 = N3.frac (8332913189473498646413919771927488072363836976578543551705621340894327384125313482991844970016838830313681996996837) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_968ad8b154b43e31
  have hBridge7 : q11EdgeS002G029082E2AtanP6 = N3.frac (58667224199363160932847929676680551534016696693926348321945561006273211286851031422935773582677104996075201) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_7b061e03fb10536c
  have hInt8 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-789525743 : Int) * 1 < (0 : Int) * 137438953472 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 789525742 rfl
  have hBridge11 : q11EdgeS002G029082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-789525743 : Int) * (8332913189473498646413919771927488072363836976578543551705621340894327384125313482991844970016838830313681996996837 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (-6579049477273563797619444293473440562456696155264048195518239606446250112436784532767054262893357400014660701744651501074891 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G029082E2AtanDown * q11EdgeS002G029082E2AtanH0) = N3.frac (-6579049477273563797619444293473440562456696155264048195518239606446250112436784532767054262893357400014660701744651501074891) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G029082E2AtanDown) = N3.frac (789525743) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-789525743) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (789525743 : Int) * (58667224199363160932847929676680551534016696693926348321945561006273211286851031422935773582677104996075201 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (46319283775749779762335334783992962223544322231677843746160872259029684802247046714509713879142913251115285153399343 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G029082E2AtanDown) * q11EdgeS002G029082E2AtanP6) = N3.frac (46319283775749779762335334783992962223544322231677843746160872259029684802247046714509713879142913251115285153399343) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (46319283775749779762335334783992962223544322231677843746160872259029684802247046714509713879142913251115285153399343 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (46319283775749779762335334783992962223544322231677843746160872259029684802247046714509713879142913251115285153399343 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G029082E2AtanDown) * q11EdgeS002G029082E2AtanP6) / (13 : Rat)) = N3.frac (46319283775749779762335334783992962223544322231677843746160872259029684802247046714509713879142913251115285153399343) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-6579049477273563797619444293473440562456696155264048195518239606446250112436784532767054262893357400014660701744651501074891 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (46319283775749779762335334783992962223544322231677843746160872259029684802247046714509713879142913251115285153399343 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-1615571502512122340179634671734761014181427774594483220110146044626636634086605631037729624794648084575533538293418232600563270668915166441063894567 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G029082E2AtanDown * q11EdgeS002G029082E2AtanH0) - (((-q11EdgeS002G029082E2AtanDown) * q11EdgeS002G029082E2AtanP6) / (13 : Rat))) = N3.frac (-1615571502512122340179634671734761014181427774594483220110146044626636634086605631037729624794648084575533538293418232600563270668915166441063894567) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-6579049477273563797619444293473440562456696155264048195518239606446250112436784532767054262893357400014660701744651501074891 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (46319283775749779762335334783992962223544322231677843746160872259029684802247046714509713879142913251115285153399343 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-1615571502512122340179634671413768377615481800841499350057074816417474481021078173876834780039572368895961504561865915418102881838686240328006447577 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G029082E2AtanDown * q11EdgeS002G029082E2AtanH0) + (((-q11EdgeS002G029082E2AtanDown) * q11EdgeS002G029082E2AtanP6) / (13 : Rat))) = N3.frac (-1615571502512122340179634671413768377615481800841499350057074816417474481021078173876834780039572368895961504561865915418102881838686240328006447577) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-6316205943 : Int) * 137438953472 - (-789525743 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge44 : (q11EdgeS002G029082E2AtanUp - q11EdgeS002G029082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1615571502512122340179634671413768377615481800841499350057074816417474481021078173876834780039572368895961504561865915418102881838686240328006447577 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-1615571502256337571930450199657562979753644580138688607149572925594195371473485230649740956162788963588137443540892885841897725705748223684561547737 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G029082E2AtanDown * q11EdgeS002G029082E2AtanH0) + (((-q11EdgeS002G029082E2AtanDown) * q11EdgeS002G029082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G029082E2AtanUp - q11EdgeS002G029082E2AtanDown)) = N3.frac (-1615571502256337571930450199657562979753644580138688607149572925594195371473485230649740956162788963588137443540892885841897725705748223684561547737) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G029082E2AtanSeries.lo = N3.frac (-1615571502512122340179634671734761014181427774594483220110146044626636634086605631037729624794648084575533538293418232600563270668915166441063894567) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_78ccaf99781696c3
  have hBridge53 : q11EdgeS002G029082E2AtanSeries.hi = N3.frac (-1615571502256337571930450199657562979753644580138688607149572925594195371473485230649740956162788963588137443540892885841897725705748223684561547737) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_cc74139803edb427
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1615571502512122340179634671734761014181427774594483220110146044626636634086605631037729624794648084575533538293418232600563270668915166441063894567 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-1615571502512122340179634671734761014181427774594483220110146044626636634086605631037729624794648084575533538293418232600563270668915166441063894567 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G029082E2AtanDown * q11EdgeS002G029082E2AtanH0) - (((-q11EdgeS002G029082E2AtanDown) * q11EdgeS002G029082E2AtanP6) / (13 : Rat))) = q11EdgeS002G029082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1615571502256337571930450199657562979753644580138688607149572925594195371473485230649740956162788963588137443540892885841897725705748223684561547737 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-1615571502256337571930450199657562979753644580138688607149572925594195371473485230649740956162788963588137443540892885841897725705748223684561547737 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G029082E2AtanDown * q11EdgeS002G029082E2AtanH0) + (((-q11EdgeS002G029082E2AtanDown) * q11EdgeS002G029082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G029082E2AtanUp - q11EdgeS002G029082E2AtanDown)) = q11EdgeS002G029082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_7602c1a71842e0fb : q11EdgeS002G029082E2AtanShifted.lo = N3.frac (12281408912956020174341067996382031692045856536157962445611247475136669104758009603408746211302219886660480738710732213066353573106922299164226218591607833657995401) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G029082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c5cf824b62fadbe2 : q11EdgeS002G029082E2AtanShifted.hi = N3.frac (2456281782596082742153721236280784958071512449674064202482949421893963011655833599661253606437807025994358768125933890322172202986326904928158378006326386251085387) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G029082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082E2AtanShifted_exact : atanS q11EdgeS002G029082E2AtanReduced = q11EdgeS002G029082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G029082E2AtanReduced q11EdgeS002G029082E2AtanRatio q11EdgeS002G029082E2AtanIndex q11EdgeS002G029082E2AtanSeries q11EdgeS002G029082E2AtanShifted
    q11EdgeS002G029082E2AtanIndex_exact q11EdgeS002G029082E2AtanRatio_exact q11EdgeS002G029082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G029082E2AtanSeries.lo = N3.frac (-1615571502512122340179634671734761014181427774594483220110146044626636634086605631037729624794648084575533538293418232600563270668915166441063894567) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_78ccaf99781696c3
  have hBridge9 : q11EdgeS002G029082E2AtanSeries.hi = N3.frac (-1615571502256337571930450199657562979753644580138688607149572925594195371473485230649740956162788963588137443540892885841897725705748223684561547737) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_cc74139803edb427
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-1615571502512122340179634671734761014181427774594483220110146044626636634086605631037729624794648084575533538293418232600563270668915166441063894567 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (12281408912956020174341067996382031692045856536157962445611247475136669104758009603408746211302219886660480738710732213066353573106922299164226218591607833657995401 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS002G029082E2AtanSeries.lo) = N3.frac (12281408912956020174341067996382031692045856536157962445611247475136669104758009603408746211302219886660480738710732213066353573106922299164226218591607833657995401) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-1615571502256337571930450199657562979753644580138688607149572925594195371473485230649740956162788963588137443540892885841897725705748223684561547737 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (2456281782596082742153721236280784958071512449674064202482949421893963011655833599661253606437807025994358768125933890322172202986326904928158378006326386251085387 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS002G029082E2AtanSeries.hi) = N3.frac (2456281782596082742153721236280784958071512449674064202482949421893963011655833599661253606437807025994358768125933890322172202986326904928158378006326386251085387) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G029082E2AtanShifted.lo = N3.frac (12281408912956020174341067996382031692045856536157962445611247475136669104758009603408746211302219886660480738710732213066353573106922299164226218591607833657995401) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7602c1a71842e0fb
  have hBridge21 : q11EdgeS002G029082E2AtanShifted.hi = N3.frac (2456281782596082742153721236280784958071512449674064202482949421893963011655833599661253606437807025994358768125933890322172202986326904928158378006326386251085387) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c5cf824b62fadbe2
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (12281408912956020174341067996382031692045856536157962445611247475136669104758009603408746211302219886660480738710732213066353573106922299164226218591607833657995401 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (12281408912956020174341067996382031692045856536157962445611247475136669104758009603408746211302219886660480738710732213066353573106922299164226218591607833657995401 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS002G029082E2AtanSeries.lo) = q11EdgeS002G029082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (2456281782596082742153721236280784958071512449674064202482949421893963011655833599661253606437807025994358768125933890322172202986326904928158378006326386251085387 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (2456281782596082742153721236280784958071512449674064202482949421893963011655833599661253606437807025994358768125933890322172202986326904928158378006326386251085387 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS002G029082E2AtanSeries.hi) = q11EdgeS002G029082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G029082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c1b72c3ef29442c8 : q11EdgeS002G029082E2AtanPositive.lo = N3.frac (5969776621282512577674940732892841338372407846888919276565096834853591115334565801089141954497582687086691090611254841001751514535696200850014151230223556089661877) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G029082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c164105f58d23a45 : q11EdgeS002G029082E2AtanPositive.hi = N3.frac (29848883106436956424936346734061928218501862362291141862396819047378589881529942758129720002393375245477479572977239904857828922233642678625262234461100317693054839) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G029082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082E2AtanPositive_exact : atanP q11EdgeS002G029082E2AtanMagnitude = q11EdgeS002G029082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G029082E2AtanMagnitude q11EdgeS002G029082E2AtanReduced q11EdgeS002G029082E2AtanShifted q11EdgeS002G029082E2AtanPositive
    q11EdgeS002G029082E2AtanReduced_exact q11EdgeS002G029082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082E2AtanMagnitude = N3.frac (7639879690800051161) (3765237321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt7 : (1 : Int) * 3765237321875000000 < (7639879690800051161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3874642368925051160 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G029082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G029082E2AtanShifted.lo = N3.frac (12281408912956020174341067996382031692045856536157962445611247475136669104758009603408746211302219886660480738710732213066353573106922299164226218591607833657995401) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7602c1a71842e0fb
  have hBridge24 : q11EdgeS002G029082E2AtanShifted.hi = N3.frac (2456281782596082742153721236280784958071512449674064202482949421893963011655833599661253606437807025994358768125933890322172202986326904928158378006326386251085387) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c5cf824b62fadbe2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) - (2456281782596082742153721236280784958071512449674064202482949421893963011655833599661253606437807025994358768125933890322172202986326904928158378006326386251085387 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (5969776621282512577674940732892841338372407846888919276565096834853591115334565801089141954497582687086691090611254841001751514535696200850014151230223556089661877 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G029082E2AtanShifted.hi) = N3.frac (5969776621282512577674940732892841338372407846888919276565096834853591115334565801089141954497582687086691090611254841001751514535696200850014151230223556089661877) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (12281408912956020174341067996382031692045856536157962445611247475136669104758009603408746211302219886660480738710732213066353573106922299164226218591607833657995401 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (29848883106436956424936346734061928218501862362291141862396819047378589881529942758129720002393375245477479572977239904857828922233642678625262234461100317693054839 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G029082E2AtanShifted.lo) = N3.frac (29848883106436956424936346734061928218501862362291141862396819047378589881529942758129720002393375245477479572977239904857828922233642678625262234461100317693054839) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G029082E2AtanPositive.lo = N3.frac (5969776621282512577674940732892841338372407846888919276565096834853591115334565801089141954497582687086691090611254841001751514535696200850014151230223556089661877) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c1b72c3ef29442c8
  have hBridge46 : q11EdgeS002G029082E2AtanPositive.hi = N3.frac (29848883106436956424936346734061928218501862362291141862396819047378589881529942758129720002393375245477479572977239904857828922233642678625262234461100317693054839) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c164105f58d23a45
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (5969776621282512577674940732892841338372407846888919276565096834853591115334565801089141954497582687086691090611254841001751514535696200850014151230223556089661877 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (5969776621282512577674940732892841338372407846888919276565096834853591115334565801089141954497582687086691090611254841001751514535696200850014151230223556089661877 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G029082E2AtanShifted.hi) = q11EdgeS002G029082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (29848883106436956424936346734061928218501862362291141862396819047378589881529942758129720002393375245477479572977239904857828922233642678625262234461100317693054839 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (29848883106436956424936346734061928218501862362291141862396819047378589881529942758129720002393375245477479572977239904857828922233642678625262234461100317693054839 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G029082E2AtanShifted.lo) = q11EdgeS002G029082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G029082E2AtanValue_exact : atanI q11EdgeS002G029082E2AtanArgument = q11EdgeS002G029082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G029082E2AtanArgument q11EdgeS002G029082E2AtanMagnitude q11EdgeS002G029082E2AtanPositive q11EdgeS002G029082E2AtanValue
    q11EdgeS002G029082E2AtanMagnitude_exact q11EdgeS002G029082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082E2AtanArgument = N3.frac (7639879690800051161) (3765237321875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3765237321875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3765237321874999999 rfl
  have hInt7 : (0 : Int) * 3765237321875000000 ≤ (7639879690800051161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7639879690800051161 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G029082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G029082E2AtanPositive.lo = N3.frac (5969776621282512577674940732892841338372407846888919276565096834853591115334565801089141954497582687086691090611254841001751514535696200850014151230223556089661877) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c1b72c3ef29442c8
  have hBridge10 : q11EdgeS002G029082E2AtanPositive.hi = N3.frac (29848883106436956424936346734061928218501862362291141862396819047378589881529942758129720002393375245477479572977239904857828922233642678625262234461100317693054839) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c164105f58d23a45
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1223639025358 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (5969776621282512577674940732892841338372407846888919276565096834853591115334565801089141954497582687086691090611254841001751514535696200850014151230223556089661877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 893477648705646883243789170233453848868864836486301970663294943010112190207241465967310228123886163217303871687519658125225053791280993122800684523367785721495552 rfl
  have hInt13 : (5969776621282512577674940732892841338372407846888919276565096834853591115334565801089141954497582687086691090611254841001751514535696200850014151230223556089661877 : Int) * 1099511627776 < ((1223639025358 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4470717734327490249880907455134022661844544714613232082774919368449424170538621203341130491957252288965252437530458297819807221007056592769756115476632214278504447 rfl
  have hBridge14 : (rdn q11EdgeS002G029082E2AtanPositive.lo) = N3.frac (1223639025358) 1099511627776 := root129_rdn_cert (1223639025358 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1223639025360 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (29848883106436956424936346734061928218501862362291141862396819047378589881529942758129720002393375245477479572977239904857828922233642678625262234461100317693054839 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4467388420468090369095515980837561654064250208826800629193340227064244454098870834084656894722004870880562923263185582261869990081167104443916458721459158923608063 rfl
  have hInt17 : (29848883106436956424936346734061928218501862362291141862396819047378589881529942758129720002393375245477479572977239904857828922233642678625262234461100317693054839 : Int) * 1099511627776 ≤ (1223639025360 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 22353588494697595296527967145999820899502797546670869637997731330233437349630442512457546705683687390032218622826704197463291383910520825018867541278540841076391936 rfl
  have hBridge18 : (rup q11EdgeS002G029082E2AtanPositive.hi) = N3.frac (1223639025360) 1099511627776 := root129_rup_cert (1223639025360 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G029082E2AtanValue.lo = N3.frac (611819512679) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G029082E2AtanValue.hi = N3.frac (76477439085) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1223639025358 : Int) * 549755813888 = (611819512679 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G029082E2AtanPositive.lo) = q11EdgeS002G029082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1223639025360 : Int) * 68719476736 = (76477439085 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G029082E2AtanPositive.hi) = q11EdgeS002G029082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G029082E2 : EV := ⟨⟨((-550266351741 : Rat) / 1099511627776), ((-275133175865 : Rat) / 549755813888)⟩, ⟨((-1840528896335 : Rat) / 2199023255552), ((-1840528896287 : Rat) / 2199023255552)⟩, ⟨((611819512679 : Rat) / 549755813888), ((76477439085 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS002G029082E2AtU_exact : edge q11EdgeS002G029082E2U q11EdgeS002G029082Y = q11EdgeS002G029082E2 := by
  refine q11Edge082_exact q11EdgeS002G029082E2U q11EdgeS002G029082Y q11EdgeS002G029082E2LogArgument q11EdgeS002G029082E2AtanArgument q11EdgeS002G029082E2LogValue q11EdgeS002G029082E2AtanValue q11EdgeS002G029082E2
    q11EdgeS002G029082E2LogArgument_exact q11EdgeS002G029082E2AtanArgument_exact q11EdgeS002G029082E2LogValue_exact q11EdgeS002G029082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082E2U = N3.frac (7639879690800051161) (19669665174960445000) := rfl
  have hBridge5 : q11EdgeS002G029082Y = N3.frac (753047464375000) (3933933034992089) := rfl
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
  have hInt17 : 0 < (19669665174960445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19669665174960444999 rfl
  have hInt18 : (0 : Int) * 19669665174960445000 ≤ (7639879690800051161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7639879690800051161 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G029082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3933933034992089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3933933034992088 rfl
  have hInt22 : (0 : Int) * 3933933034992089 ≤ (753047464375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 753047464375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G029082E2LogValue.lo = N3.frac (-1840528896335) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G029082E2LogValue.hi = N3.frac (-1840528896287) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1840528896335 : Int) * (2199023255552 : Int) = (-1840528896335 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082E2LogValue.lo) = N3.frac (-1840528896335) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1840528896287 : Int) * (2199023255552 : Int) = (-1840528896287 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082E2LogValue.hi) = N3.frac (-1840528896287) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G029082E2AtanValue.lo = N3.frac (611819512679) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G029082E2AtanValue.hi = N3.frac (76477439085) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1840528896335 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4039552151887 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4039552151887) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43254051148659317436726640640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7639879690800051161 : Int) * (-4039552151887 : Int) * (43254051148659317436726640640000 : Int) = (-30861692445129134864067242690807 : Int) * 19669665174960445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082E2LogValue.lo) - (1 : Rat))) = N3.frac (-30861692445129134864067242690807) (43254051148659317436726640640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (270337819679120733979541504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (753047464375000 : Int) * (611819512679 : Int) * (270337819679120733979541504 : Int) = (57591141584758639163828125 : Int) * 3933933034992089 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G029082Y * q11EdgeS002G029082E2AtanValue.lo) = N3.frac (57591141584758639163828125) (270337819679120733979541504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43254051148659317436726640640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (270337819679120733979541504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43254051148659317436726640640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-30861692445129134864067242690807 : Int) * 270337819679120733979541504 + (57591141584758639163828125 : Int) * 43254051148659317436726640640000) * (43254051148659317436726640640000 : Int) = (-21647109791567752597854742690807 : Int) * 43254051148659317436726640640000 * 270337819679120733979541504 := rfl
  have hBridge57 : ((q11EdgeS002G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082E2AtanValue.lo)) = N3.frac (-21647109791567752597854742690807) (43254051148659317436726640640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1840528896287 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4039552151839 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4039552151839) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (43254051148659317436726640640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7639879690800051161 : Int) * (-4039552151839 : Int) * (43254051148659317436726640640000 : Int) = (-30861692444762420638908840235079 : Int) * 19669665174960445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082E2LogValue.hi) - (1 : Rat))) = N3.frac (-30861692444762420638908840235079) (43254051148659317436726640640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (33792227459890091747442688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (753047464375000 : Int) * (76477439085 : Int) * (33792227459890091747442688 : Int) = (7198892698106596262109375 : Int) * 3933933034992089 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS002G029082Y * q11EdgeS002G029082E2AtanValue.hi) = N3.frac (7198892698106596262109375) (33792227459890091747442688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43254051148659317436726640640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (33792227459890091747442688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (43254051148659317436726640640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-30861692444762420638908840235079 : Int) * 33792227459890091747442688 + (7198892698106596262109375 : Int) * 43254051148659317436726640640000) * (43254051148659317436726640640000 : Int) = (-21647109791185977423408840235079 : Int) * 43254051148659317436726640640000 * 33792227459890091747442688 := rfl
  have hBridge77 : ((q11EdgeS002G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082E2AtanValue.hi)) = N3.frac (-21647109791185977423408840235079) (43254051148659317436726640640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43254051148659317436726640640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-550266351741 : Int) * 43254051148659317436726640640000 ≤ (-21647109791567752597854742690807 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18925311357475288504702513184768 rfl
  have hInt80 : (-21647109791567752597854742690807 : Int) * 1099511627776 < ((-550266351741 : Int)+1) * 43254051148659317436726640640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24328739791184028932024127455231 rfl
  have hBridge81 : (rdn ((q11EdgeS002G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082E2AtanValue.lo))) = N3.frac (-550266351741) 1099511627776 := root129_rdn_cert (-550266351741 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43254051148659317436726640640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-550266351730 : Int)-1) * 43254051148659317436726640640000 < (-21647109791185977423408840235079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6151043370362682088245161885695 rfl
  have hInt84 : (-21647109791185977423408840235079 : Int) * 1099511627776 ≤ (-550266351730 : Int) * 43254051148659317436726640640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37103007778296635348481478754304 rfl
  have hBridge85 : (rup ((q11EdgeS002G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082E2AtanValue.hi))) = N3.frac (-550266351730) 1099511627776 := root129_rup_cert (-550266351730 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G029082E2.g.lo = N3.frac (-550266351741) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-550266351741 : Int) * 1099511627776 = (-550266351741 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082E2AtanValue.lo))) = q11EdgeS002G029082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G029082E2.g.hi = N3.frac (-275133175865) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-550266351730 : Int) * 549755813888 = (-275133175865 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082E2AtanValue.hi))) = q11EdgeS002G029082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G029082E2.l.lo = N3.frac (-1840528896335) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1840528896335 : Int) * 2199023255552 = (-1840528896335 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082E2LogValue.lo) = q11EdgeS002G029082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G029082E2.l.hi = N3.frac (-1840528896287) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1840528896287 : Int) * 2199023255552 = (-1840528896287 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082E2LogValue.hi) = q11EdgeS002G029082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G029082E2.a.lo = N3.frac (611819512679) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (611819512679 : Int) * 549755813888 = (611819512679 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G029082E2AtanValue.lo = q11EdgeS002G029082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G029082E2.a.hi = N3.frac (76477439085) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (76477439085 : Int) * 68719476736 = (76477439085 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS002G029082E2AtanValue.hi = q11EdgeS002G029082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G029082E2_exact : edge (q11EdgeS002G029082X - 2) q11EdgeS002G029082Y = q11EdgeS002G029082E2 := by
  rw [q11EdgeS002G029082E2U_exact]
  exact q11EdgeS002G029082E2AtU_exact

end Li2Lean.P0.Q11Data
end
