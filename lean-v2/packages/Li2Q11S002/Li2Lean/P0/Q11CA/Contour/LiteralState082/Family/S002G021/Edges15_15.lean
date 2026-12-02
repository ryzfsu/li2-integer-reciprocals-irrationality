/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G021.Coordinates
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
def q11EdgeS002G021082E2U : Rat := ((1966578878497611203921 : Rat) / 5030425598317546645000)
def q11EdgeS002G021082E2LogArgument : Rat := ((4665206886038154055644495671543707045774241 : Rat) / 25305181700208447147234873291750756025000000)
def q11EdgeS002G021082E2AtanArgument : Rat := ((1966578878497611203921 : Rat) / 893182176650000000000)
theorem q11EdgeS002G021082E2U_exact : q11EdgeS002G021082X - 2 = q11EdgeS002G021082E2U := by
  have hBridge1 : q11EdgeS002G021082X = N3.frac (12027430075132704493921) (5030425598317546645000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027430075132704493921 : Int) * 1 - (2 : Int) * 5030425598317546645000) * (5030425598317546645000 : Int) = (1966578878497611203921 : Int) * 5030425598317546645000 * 1 := rfl
  have hBridge7 : (q11EdgeS002G021082X - (2 : Rat)) = N3.frac (1966578878497611203921) (5030425598317546645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G021082E2U = N3.frac (1966578878497611203921) (5030425598317546645000) := rfl
  have hInt9 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1966578878497611203921 : Int) * 5030425598317546645000 = (1966578878497611203921 : Int) * 5030425598317546645000 := rfl
  have hBridge12 : (q11EdgeS002G021082X - (2 : Rat)) = q11EdgeS002G021082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G021082E2LogArgument_exact : q11EdgeS002G021082E2U ^ 2 + q11EdgeS002G021082Y ^ 2 = q11EdgeS002G021082E2LogArgument := by
  have hBridge1 : q11EdgeS002G021082E2U = N3.frac (1966578878497611203921) (5030425598317546645000) := rfl
  have hInt2 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1966578878497611203921 : Int) * (1966578878497611203921 : Int) * (25305181700208447147234873291750756025000000 : Int) = (3867432485352922250421995671543707045774241 : Int) * 5030425598317546645000 * 5030425598317546645000 := rfl
  have hBridge6 : (q11EdgeS002G021082E2U * q11EdgeS002G021082E2U) = N3.frac (3867432485352922250421995671543707045774241) (25305181700208447147234873291750756025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082E2U ^ 2) = (q11EdgeS002G021082E2U * q11EdgeS002G021082E2U) := pow_two q11EdgeS002G021082E2U
  have hBridge8 : (q11EdgeS002G021082E2U ^ 2) = N3.frac (3867432485352922250421995671543707045774241) (25305181700208447147234873291750756025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082Y = N3.frac (178636435330000000) (1006085119663509329) := rfl
  have hInt10 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1012207268008337885889394931670030241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (178636435330000000 : Int) * (178636435330000000 : Int) * (1012207268008337885889394931670030241 : Int) = (31910976027409272208900000000000000 : Int) * 1006085119663509329 * 1006085119663509329 := rfl
  have hBridge14 : (q11EdgeS002G021082Y * q11EdgeS002G021082Y) = N3.frac (31910976027409272208900000000000000) (1012207268008337885889394931670030241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G021082Y ^ 2) = (q11EdgeS002G021082Y * q11EdgeS002G021082Y) := pow_two q11EdgeS002G021082Y
  have hBridge16 : (q11EdgeS002G021082Y ^ 2) = N3.frac (31910976027409272208900000000000000) (1012207268008337885889394931670030241) := hBridge15.trans hBridge14
  have hInt17 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1012207268008337885889394931670030241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3867432485352922250421995671543707045774241 : Int) * 1012207268008337885889394931670030241 + (31910976027409272208900000000000000 : Int) * 25305181700208447147234873291750756025000000) * (25305181700208447147234873291750756025000000 : Int) = (4665206886038154055644495671543707045774241 : Int) * 25305181700208447147234873291750756025000000 * 1012207268008337885889394931670030241 := rfl
  have hBridge21 : ((q11EdgeS002G021082E2U ^ 2) + (q11EdgeS002G021082Y ^ 2)) = N3.frac (4665206886038154055644495671543707045774241) (25305181700208447147234873291750756025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G021082E2LogArgument = N3.frac (4665206886038154055644495671543707045774241) (25305181700208447147234873291750756025000000) := rfl
  have hInt23 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4665206886038154055644495671543707045774241 : Int) * 25305181700208447147234873291750756025000000 = (4665206886038154055644495671543707045774241 : Int) * 25305181700208447147234873291750756025000000 := rfl
  have hBridge26 : ((q11EdgeS002G021082E2U ^ 2) + (q11EdgeS002G021082Y ^ 2)) = q11EdgeS002G021082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G021082E2AtanArgument_exact : q11EdgeS002G021082E2U / q11EdgeS002G021082Y = q11EdgeS002G021082E2AtanArgument := by
  have hBridge1 : q11EdgeS002G021082E2U = N3.frac (1966578878497611203921) (5030425598317546645000) := rfl
  have hBridge2 : q11EdgeS002G021082Y = N3.frac (178636435330000000) (1006085119663509329) := rfl
  have hInt3 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (178636435330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1966578878497611203921 : Int) * 1006085119663509329 * (893182176650000000000 : Int) = (1966578878497611203921 : Int) * 5030425598317546645000 * (178636435330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G021082E2U / q11EdgeS002G021082Y) = N3.frac (1966578878497611203921) (893182176650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G021082E2AtanArgument = N3.frac (1966578878497611203921) (893182176650000000000) := rfl
  have hInt10 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1966578878497611203921 : Int) * 893182176650000000000 = (1966578878497611203921 : Int) * 893182176650000000000 := rfl
  have hBridge13 : (q11EdgeS002G021082E2U / q11EdgeS002G021082Y) = q11EdgeS002G021082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G021082E2LogK : Int := -2
def q11EdgeS002G021082E2LogDown : Rat := ((810814050331 : Rat) / 1099511627776)
def q11EdgeS002G021082E2LogUp : Rat := ((202703512583 : Rat) / 274877906944)
def q11EdgeS002G021082E2LogY : Rat := ((-288697577445 : Rat) / 1910325678107)
theorem q11EdgeS002G021082E2LogK_exact : logRed q11EdgeS002G021082E2LogArgument = q11EdgeS002G021082E2LogK := by
  have hBridge1 : q11EdgeS002G021082E2LogArgument = N3.frac (4665206886038154055644495671543707045774241) (25305181700208447147234873291750756025000000) := rfl
  have hInt2 : (25305181700208447147234873291750756025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2107124377650991697242211660672475608860639 : Int) * 4665206886038154055644495671543707045774241 + (388464752903761680632938241851100056105665 : Int) * 25305181700208447147234873291750756025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G021082E2LogArgument.num = (4665206886038154055644495671543707045774241 : Int) ∧ q11EdgeS002G021082E2LogArgument.den = (25305181700208447147234873291750756025000000 : Nat) := N3.canonical hInt2 (-2107124377650991697242211660672475608860639) (388464752903761680632938241851100056105665) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4665206886038154055644495671543707045774241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4665206886038154055644495671543707045774241 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4665206886038154055644495671543707045774241 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25305181700208447147234873291750756025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25305181700208447147234873291750756025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25305181700208447147234873291750756025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3163147712526055893404359161468844503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4665206886038154055644495671543707045774241 : Int) * 8 * (3163147712526055893404359161468844503125000 : Int) = (4665206886038154055644495671543707045774241 : Int) * 25305181700208447147234873291750756025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G021082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4665206886038154055644495671543707045774241) (3163147712526055893404359161468844503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt41 : 0 < (3163147712526055893404359161468844503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3163147712526055893404359161468844503124999 rfl
  have hInt42 : (4 : Int) * 3163147712526055893404359161468844503125000 < (4665206886038154055644495671543707045774241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1343029808010238593316050368755743124822722 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G021082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS002G021082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G021082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4665206886038154055644495671543707045774241 : Int) - (Nat.log2 25305181700208447147234873291750756025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS002G021082E2LogArgument (-3) he hBridge43
theorem q11EdgeS002G021082E2LogDown_exact : rdn (q11EdgeS002G021082E2LogArgument / pow2z q11EdgeS002G021082E2LogK) = q11EdgeS002G021082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS002G021082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G021082E2LogK]
  have hBridge9 : pow2z q11EdgeS002G021082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G021082E2LogArgument = N3.frac (4665206886038154055644495671543707045774241) (25305181700208447147234873291750756025000000) := rfl
  have hInt11 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6326295425052111786808718322937689006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4665206886038154055644495671543707045774241 : Int) * 4 * (6326295425052111786808718322937689006250000 : Int) = (4665206886038154055644495671543707045774241 : Int) * 25305181700208447147234873291750756025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS002G021082E2LogArgument / pow2z q11EdgeS002G021082E2LogK) = N3.frac (4665206886038154055644495671543707045774241) (6326295425052111786808718322937689006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6326295425052111786808718322937689006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (810814050331 : Int) * 6326295425052111786808718322937689006250000 ≤ (4665206886038154055644495671543707045774241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2636888756573036429606290938102990552168016 rfl
  have hInt19 : (4665206886038154055644495671543707045774241 : Int) * 1099511627776 < ((810814050331 : Int)+1) * 6326295425052111786808718322937689006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3689406668479075357202427384834698454081983 rfl
  have hBridge20 : (rdn (q11EdgeS002G021082E2LogArgument / pow2z q11EdgeS002G021082E2LogK)) = N3.frac (810814050331) 1099511627776 := root129_rdn_cert (810814050331 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS002G021082E2LogDown = N3.frac (810814050331) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (810814050331 : Int) * 1099511627776 = (810814050331 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS002G021082E2LogArgument / pow2z q11EdgeS002G021082E2LogK)) = q11EdgeS002G021082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS002G021082E2LogUp_exact : rup (q11EdgeS002G021082E2LogArgument / pow2z q11EdgeS002G021082E2LogK) = q11EdgeS002G021082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS002G021082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G021082E2LogK]
  have hBridge16 : pow2z q11EdgeS002G021082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS002G021082E2LogArgument = N3.frac (4665206886038154055644495671543707045774241) (25305181700208447147234873291750756025000000) := rfl
  have hInt18 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6326295425052111786808718322937689006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4665206886038154055644495671543707045774241 : Int) * 4 * (6326295425052111786808718322937689006250000 : Int) = (4665206886038154055644495671543707045774241 : Int) * 25305181700208447147234873291750756025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G021082E2LogArgument / pow2z q11EdgeS002G021082E2LogK) = N3.frac (4665206886038154055644495671543707045774241) (6326295425052111786808718322937689006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6326295425052111786808718322937689006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((810814050332 : Int)-1) * 6326295425052111786808718322937689006250000 < (4665206886038154055644495671543707045774241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2636888756573036429606290938102990552168015 rfl
  have hInt26 : (4665206886038154055644495671543707045774241 : Int) * 1099511627776 ≤ (810814050332 : Int) * 6326295425052111786808718322937689006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3689406668479075357202427384834698454081984 rfl
  have hBridge27 : (rup (q11EdgeS002G021082E2LogArgument / pow2z q11EdgeS002G021082E2LogK)) = N3.frac (810814050332) 1099511627776 := root129_rup_cert (810814050332 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS002G021082E2LogUp = N3.frac (202703512583) (274877906944) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (810814050332 : Int) * 274877906944 = (202703512583 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS002G021082E2LogArgument / pow2z q11EdgeS002G021082E2LogK)) = q11EdgeS002G021082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS002G021082E2LogY_exact : logCoordinate q11EdgeS002G021082E2LogDown = q11EdgeS002G021082E2LogY := by
  have hBridge1 : q11EdgeS002G021082E2LogDown = N3.frac (810814050331) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((810814050331 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-288697577445 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G021082E2LogDown - (1 : Rat)) = N3.frac (-288697577445) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((810814050331 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1910325678107 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G021082E2LogDown + (1 : Rat)) = N3.frac (1910325678107) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1910325678107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1910325678107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-288697577445 : Int) * 1099511627776 * (1910325678107 : Int) = (-288697577445 : Int) * 1099511627776 * (1910325678107 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G021082E2LogDown - (1 : Rat)) / (q11EdgeS002G021082E2LogDown + (1 : Rat))) = N3.frac (-288697577445) (1910325678107) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G021082E2LogDown = ((q11EdgeS002G021082E2LogDown - (1 : Rat)) / (q11EdgeS002G021082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G021082E2LogDown = N3.frac (-288697577445) (1910325678107) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G021082E2LogY = N3.frac (-288697577445) (1910325678107) := rfl
  have hInt23 : (1910325678107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1910325678107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-288697577445 : Int) * 1910325678107 = (-288697577445 : Int) * 1910325678107 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G021082E2LogDown = q11EdgeS002G021082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G021082E2LogH0 : Rat := ((7174741308914517613839711598658817370713161838770659473711659187263356220657143807901660660526899782999374635206710522072164 : Rat) / 7119784015238240405383643602379622565951446326966416750234022411023821835598626543095186306263136676945614500647766483914739)
def q11EdgeS002G021082E2LogH1 : Rat := ((1978154979787535339598138616836597963052579770868731596192008364369848211082018410502108164834895371 : Rat) / 5852928881463302886172645826141455864964668824319127865425546191044658219679468665357691025042789633)
def q11EdgeS002G021082E2LogH2 : Rat := ((543489209652655083135643821898345756933723161678370296604973252967995010464 : Rat) / 2673050538404958302071213639846217554805631755594128755469328684677487531695)
def q11EdgeS002G021082E2LogH3 : Rat := ((21306531679851233648090126059831353982939832990273 : Rat) / 146494843704589516117596878386438127291457480651611)
def q11EdgeS002G021082E2LogH4 : Rat := ((40892902781788169124690164 : Rat) / 361285075447061968531241451)
def q11EdgeS002G021082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G021082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G021082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G021082E2LogP1 : Rat := ((83346291222611772728025 : Rat) / 3649344196434969379103449)
def q11EdgeS002G021082E2LogP2 : Rat := ((6946604260564412229187672367663855150620400625 : Rat) / 13317713064053592374326988944221647935587043695601)
def q11EdgeS002G021082E2LogP3 : Rat := ((578973701709237214782129528043314741040898211927244303511574665015625 : Rat) / 48600918880090150946749338906294864632829668283529613735805976085045227849)
def q11EdgeS002G021082E2LogP4 : Rat := ((48255310752891644391660923581852642474390182183237464323623334118569293550323834435500390625 : Rat) / 177361481256463723823413509883074420150444509827852359558349884577110855141802080768414879546751201)
def q11EdgeS002G021082E2LogP5 : Rat := ((4021901183048136355178825003077292288741231846571858136250061593656531676798359812794206182140793103628609384765625 : Rat) / 647253092294385491398513054761783869631949666087856068203092946456711075963511503917744209660285152449601318240706043992249)
def q11EdgeS002G021082E2LogP6 : Rat := ((335210547270896791761700309857154979381488295406812429973644062496541709301629612947862070191537957235041895745202012354598933281494140625 : Rat) / 2362049315989103292099847766950129076900587069809933452927385067835140937515453443913721822552175320322494507704739785513734644384342027888325166801)
theorem q11EdgeS002G021082E2LogH6_exact : hsum (q11EdgeS002G021082E2LogY ^ 2) 6 0 = q11EdgeS002G021082E2LogH6 := by
  have hBridge1 : q11EdgeS002G021082E2LogY = N3.frac (-288697577445) (1910325678107) := rfl
  have hInt2 : (1910325678107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1910325678107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3649344196434969379103449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-288697577445 : Int) * (-288697577445 : Int) * (3649344196434969379103449 : Int) = (83346291222611772728025 : Int) * 1910325678107 * 1910325678107 := rfl
  have hBridge6 : (q11EdgeS002G021082E2LogY * q11EdgeS002G021082E2LogY) = N3.frac (83346291222611772728025) (3649344196434969379103449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082E2LogY ^ 2) = (q11EdgeS002G021082E2LogY * q11EdgeS002G021082E2LogY) := pow_two q11EdgeS002G021082E2LogY
  have hBridge8 : (q11EdgeS002G021082E2LogY ^ 2) = N3.frac (83346291222611772728025) (3649344196434969379103449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G021082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G021082E2LogH5_exact : hsum (q11EdgeS002G021082E2LogY ^ 2) 5 1 = q11EdgeS002G021082E2LogH5 := by
  have hBridge1 : q11EdgeS002G021082E2LogY = N3.frac (-288697577445) (1910325678107) := rfl
  have hInt2 : (1910325678107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1910325678107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3649344196434969379103449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-288697577445 : Int) * (-288697577445 : Int) * (3649344196434969379103449 : Int) = (83346291222611772728025 : Int) * 1910325678107 * 1910325678107 := rfl
  have hBridge6 : (q11EdgeS002G021082E2LogY * q11EdgeS002G021082E2LogY) = N3.frac (83346291222611772728025) (3649344196434969379103449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082E2LogY ^ 2) = (q11EdgeS002G021082E2LogY * q11EdgeS002G021082E2LogY) := pow_two q11EdgeS002G021082E2LogY
  have hBridge8 : (q11EdgeS002G021082E2LogY ^ 2) = N3.frac (83346291222611772728025) (3649344196434969379103449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3649344196434969379103449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (83346291222611772728025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3649344196434969379103449 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G021082E2LogY ^ 2) * q11EdgeS002G021082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G021082E2LogY ^ 2) * q11EdgeS002G021082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G021082E2LogY ^ 2) * q11EdgeS002G021082E2LogH6)) = q11EdgeS002G021082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082E2LogY ^ 2) 5 0 q11EdgeS002G021082E2LogH6 q11EdgeS002G021082E2LogH5 q11EdgeS002G021082E2LogH6_exact hBridge32
theorem q11EdgeS002G021082E2LogH4_exact : hsum (q11EdgeS002G021082E2LogY ^ 2) 4 2 = q11EdgeS002G021082E2LogH4 := by
  have hBridge1 : q11EdgeS002G021082E2LogY = N3.frac (-288697577445) (1910325678107) := rfl
  have hInt2 : (1910325678107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1910325678107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3649344196434969379103449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-288697577445 : Int) * (-288697577445 : Int) * (3649344196434969379103449 : Int) = (83346291222611772728025 : Int) * 1910325678107 * 1910325678107 := rfl
  have hBridge6 : (q11EdgeS002G021082E2LogY * q11EdgeS002G021082E2LogY) = N3.frac (83346291222611772728025) (3649344196434969379103449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082E2LogY ^ 2) = (q11EdgeS002G021082E2LogY * q11EdgeS002G021082E2LogY) := pow_two q11EdgeS002G021082E2LogY
  have hBridge8 : (q11EdgeS002G021082E2LogY ^ 2) = N3.frac (83346291222611772728025) (3649344196434969379103449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082E2LogH4 = N3.frac (40892902781788169124690164) (361285075447061968531241451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3649344196434969379103449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40142786160784663170137939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (83346291222611772728025 : Int) * (1 : Int) * (40142786160784663170137939 : Int) = (83346291222611772728025 : Int) * 3649344196434969379103449 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G021082E2LogY ^ 2) * q11EdgeS002G021082E2LogH5) = N3.frac (83346291222611772728025) (40142786160784663170137939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40142786160784663170137939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (361285075447061968531241451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40142786160784663170137939 + (83346291222611772728025 : Int) * 9) * (361285075447061968531241451 : Int) = (40892902781788169124690164 : Int) * 9 * 40142786160784663170137939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G021082E2LogY ^ 2) * q11EdgeS002G021082E2LogH5)) = N3.frac (40892902781788169124690164) (361285075447061968531241451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (361285075447061968531241451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (361285075447061968531241451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40892902781788169124690164 : Int) * 361285075447061968531241451 = (40892902781788169124690164 : Int) * 361285075447061968531241451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G021082E2LogY ^ 2) * q11EdgeS002G021082E2LogH5)) = q11EdgeS002G021082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082E2LogY ^ 2) 4 1 q11EdgeS002G021082E2LogH5 q11EdgeS002G021082E2LogH4 q11EdgeS002G021082E2LogH5_exact hBridge32
theorem q11EdgeS002G021082E2LogH3_exact : hsum (q11EdgeS002G021082E2LogY ^ 2) 3 3 = q11EdgeS002G021082E2LogH3 := by
  have hBridge1 : q11EdgeS002G021082E2LogY = N3.frac (-288697577445) (1910325678107) := rfl
  have hInt2 : (1910325678107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1910325678107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3649344196434969379103449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-288697577445 : Int) * (-288697577445 : Int) * (3649344196434969379103449 : Int) = (83346291222611772728025 : Int) * 1910325678107 * 1910325678107 := rfl
  have hBridge6 : (q11EdgeS002G021082E2LogY * q11EdgeS002G021082E2LogY) = N3.frac (83346291222611772728025) (3649344196434969379103449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082E2LogY ^ 2) = (q11EdgeS002G021082E2LogY * q11EdgeS002G021082E2LogY) := pow_two q11EdgeS002G021082E2LogY
  have hBridge8 : (q11EdgeS002G021082E2LogY ^ 2) = N3.frac (83346291222611772728025) (3649344196434969379103449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082E2LogH3 = N3.frac (21306531679851233648090126059831353982939832990273) (146494843704589516117596878386438127291457480651611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082E2LogH4 = N3.frac (40892902781788169124690164) (361285075447061968531241451) := rfl
  have hInt19 : (3649344196434969379103449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (361285075447061968531241451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (146494843704589516117596878386438127291457480651611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (83346291222611772728025 : Int) * (40892902781788169124690164 : Int) * (146494843704589516117596878386438127291457480651611 : Int) = (378696864909874202719143433197335798445907182900 : Int) * 3649344196434969379103449 * 361285075447061968531241451 := rfl
  have hBridge23 : ((q11EdgeS002G021082E2LogY ^ 2) * q11EdgeS002G021082E2LogH4) = N3.frac (378696864909874202719143433197335798445907182900) (146494843704589516117596878386438127291457480651611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (146494843704589516117596878386438127291457480651611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (146494843704589516117596878386438127291457480651611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 146494843704589516117596878386438127291457480651611 + (378696864909874202719143433197335798445907182900 : Int) * 7) * (146494843704589516117596878386438127291457480651611 : Int) = (21306531679851233648090126059831353982939832990273 : Int) * 7 * 146494843704589516117596878386438127291457480651611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G021082E2LogY ^ 2) * q11EdgeS002G021082E2LogH4)) = N3.frac (21306531679851233648090126059831353982939832990273) (146494843704589516117596878386438127291457480651611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (146494843704589516117596878386438127291457480651611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (146494843704589516117596878386438127291457480651611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21306531679851233648090126059831353982939832990273 : Int) * 146494843704589516117596878386438127291457480651611 = (21306531679851233648090126059831353982939832990273 : Int) * 146494843704589516117596878386438127291457480651611 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G021082E2LogY ^ 2) * q11EdgeS002G021082E2LogH4)) = q11EdgeS002G021082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082E2LogY ^ 2) 3 2 q11EdgeS002G021082E2LogH4 q11EdgeS002G021082E2LogH3 q11EdgeS002G021082E2LogH4_exact hBridge32
theorem q11EdgeS002G021082E2LogH2_exact : hsum (q11EdgeS002G021082E2LogY ^ 2) 2 4 = q11EdgeS002G021082E2LogH2 := by
  have hBridge1 : q11EdgeS002G021082E2LogY = N3.frac (-288697577445) (1910325678107) := rfl
  have hInt2 : (1910325678107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1910325678107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3649344196434969379103449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-288697577445 : Int) * (-288697577445 : Int) * (3649344196434969379103449 : Int) = (83346291222611772728025 : Int) * 1910325678107 * 1910325678107 := rfl
  have hBridge6 : (q11EdgeS002G021082E2LogY * q11EdgeS002G021082E2LogY) = N3.frac (83346291222611772728025) (3649344196434969379103449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082E2LogY ^ 2) = (q11EdgeS002G021082E2LogY * q11EdgeS002G021082E2LogY) := pow_two q11EdgeS002G021082E2LogY
  have hBridge8 : (q11EdgeS002G021082E2LogY ^ 2) = N3.frac (83346291222611772728025) (3649344196434969379103449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082E2LogH2 = N3.frac (543489209652655083135643821898345756933723161678370296604973252967995010464) (2673050538404958302071213639846217554805631755594128755469328684677487531695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082E2LogH3 = N3.frac (21306531679851233648090126059831353982939832990273) (146494843704589516117596878386438127291457480651611) := rfl
  have hInt19 : (3649344196434969379103449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (146494843704589516117596878386438127291457480651611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (534610107680991660414242727969243510961126351118825751093865736935497506339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (83346291222611772728025 : Int) * (21306531679851233648090126059831353982939832990273 : Int) * (534610107680991660414242727969243510961126351118825751093865736935497506339 : Int) = (1775820394332684544280218785820449194519362111908909102221503206499500825 : Int) * 3649344196434969379103449 * 146494843704589516117596878386438127291457480651611 := rfl
  have hBridge23 : ((q11EdgeS002G021082E2LogY ^ 2) * q11EdgeS002G021082E2LogH3) = N3.frac (1775820394332684544280218785820449194519362111908909102221503206499500825) (534610107680991660414242727969243510961126351118825751093865736935497506339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (534610107680991660414242727969243510961126351118825751093865736935497506339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2673050538404958302071213639846217554805631755594128755469328684677487531695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 534610107680991660414242727969243510961126351118825751093865736935497506339 + (1775820394332684544280218785820449194519362111908909102221503206499500825 : Int) * 5) * (2673050538404958302071213639846217554805631755594128755469328684677487531695 : Int) = (543489209652655083135643821898345756933723161678370296604973252967995010464 : Int) * 5 * 534610107680991660414242727969243510961126351118825751093865736935497506339 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G021082E2LogY ^ 2) * q11EdgeS002G021082E2LogH3)) = N3.frac (543489209652655083135643821898345756933723161678370296604973252967995010464) (2673050538404958302071213639846217554805631755594128755469328684677487531695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2673050538404958302071213639846217554805631755594128755469328684677487531695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2673050538404958302071213639846217554805631755594128755469328684677487531695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (543489209652655083135643821898345756933723161678370296604973252967995010464 : Int) * 2673050538404958302071213639846217554805631755594128755469328684677487531695 = (543489209652655083135643821898345756933723161678370296604973252967995010464 : Int) * 2673050538404958302071213639846217554805631755594128755469328684677487531695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G021082E2LogY ^ 2) * q11EdgeS002G021082E2LogH3)) = q11EdgeS002G021082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082E2LogY ^ 2) 2 3 q11EdgeS002G021082E2LogH3 q11EdgeS002G021082E2LogH2 q11EdgeS002G021082E2LogH3_exact hBridge32
theorem q11EdgeS002G021082E2LogH1_exact : hsum (q11EdgeS002G021082E2LogY ^ 2) 1 5 = q11EdgeS002G021082E2LogH1 := by
  have hBridge1 : q11EdgeS002G021082E2LogY = N3.frac (-288697577445) (1910325678107) := rfl
  have hInt2 : (1910325678107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1910325678107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3649344196434969379103449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-288697577445 : Int) * (-288697577445 : Int) * (3649344196434969379103449 : Int) = (83346291222611772728025 : Int) * 1910325678107 * 1910325678107 := rfl
  have hBridge6 : (q11EdgeS002G021082E2LogY * q11EdgeS002G021082E2LogY) = N3.frac (83346291222611772728025) (3649344196434969379103449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082E2LogY ^ 2) = (q11EdgeS002G021082E2LogY * q11EdgeS002G021082E2LogY) := pow_two q11EdgeS002G021082E2LogY
  have hBridge8 : (q11EdgeS002G021082E2LogY ^ 2) = N3.frac (83346291222611772728025) (3649344196434969379103449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082E2LogH1 = N3.frac (1978154979787535339598138616836597963052579770868731596192008364369848211082018410502108164834895371) (5852928881463302886172645826141455864964668824319127865425546191044658219679468665357691025042789633) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082E2LogH2 = N3.frac (543489209652655083135643821898345756933723161678370296604973252967995010464) (2673050538404958302071213639846217554805631755594128755469328684677487531695) := rfl
  have hInt19 : (3649344196434969379103449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2673050538404958302071213639846217554805631755594128755469328684677487531695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1950976293821100962057548608713818621654889608106375955141848730348219406559822888452563675014263211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (83346291222611772728025 : Int) * (543489209652655083135643821898345756933723161678370296604973252967995010464 : Int) * (1950976293821100962057548608713818621654889608106375955141848730348219406559822888452563675014263211 : Int) = (9059561988811459180196669374259780465896720920785213683386544673876268174065174016514829940210720 : Int) * 3649344196434969379103449 * 2673050538404958302071213639846217554805631755594128755469328684677487531695 := rfl
  have hBridge23 : ((q11EdgeS002G021082E2LogY ^ 2) * q11EdgeS002G021082E2LogH2) = N3.frac (9059561988811459180196669374259780465896720920785213683386544673876268174065174016514829940210720) (1950976293821100962057548608713818621654889608106375955141848730348219406559822888452563675014263211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1950976293821100962057548608713818621654889608106375955141848730348219406559822888452563675014263211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5852928881463302886172645826141455864964668824319127865425546191044658219679468665357691025042789633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1950976293821100962057548608713818621654889608106375955141848730348219406559822888452563675014263211 + (9059561988811459180196669374259780465896720920785213683386544673876268174065174016514829940210720 : Int) * 3) * (5852928881463302886172645826141455864964668824319127865425546191044658219679468665357691025042789633 : Int) = (1978154979787535339598138616836597963052579770868731596192008364369848211082018410502108164834895371 : Int) * 3 * 1950976293821100962057548608713818621654889608106375955141848730348219406559822888452563675014263211 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G021082E2LogY ^ 2) * q11EdgeS002G021082E2LogH2)) = N3.frac (1978154979787535339598138616836597963052579770868731596192008364369848211082018410502108164834895371) (5852928881463302886172645826141455864964668824319127865425546191044658219679468665357691025042789633) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5852928881463302886172645826141455864964668824319127865425546191044658219679468665357691025042789633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5852928881463302886172645826141455864964668824319127865425546191044658219679468665357691025042789633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1978154979787535339598138616836597963052579770868731596192008364369848211082018410502108164834895371 : Int) * 5852928881463302886172645826141455864964668824319127865425546191044658219679468665357691025042789633 = (1978154979787535339598138616836597963052579770868731596192008364369848211082018410502108164834895371 : Int) * 5852928881463302886172645826141455864964668824319127865425546191044658219679468665357691025042789633 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G021082E2LogY ^ 2) * q11EdgeS002G021082E2LogH2)) = q11EdgeS002G021082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082E2LogY ^ 2) 1 4 q11EdgeS002G021082E2LogH2 q11EdgeS002G021082E2LogH1 q11EdgeS002G021082E2LogH2_exact hBridge32
theorem q11EdgeS002G021082E2LogH0_exact : hsum (q11EdgeS002G021082E2LogY ^ 2) 0 6 = q11EdgeS002G021082E2LogH0 := by
  have hBridge1 : q11EdgeS002G021082E2LogY = N3.frac (-288697577445) (1910325678107) := rfl
  have hInt2 : (1910325678107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1910325678107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3649344196434969379103449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-288697577445 : Int) * (-288697577445 : Int) * (3649344196434969379103449 : Int) = (83346291222611772728025 : Int) * 1910325678107 * 1910325678107 := rfl
  have hBridge6 : (q11EdgeS002G021082E2LogY * q11EdgeS002G021082E2LogY) = N3.frac (83346291222611772728025) (3649344196434969379103449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082E2LogY ^ 2) = (q11EdgeS002G021082E2LogY * q11EdgeS002G021082E2LogY) := pow_two q11EdgeS002G021082E2LogY
  have hBridge8 : (q11EdgeS002G021082E2LogY ^ 2) = N3.frac (83346291222611772728025) (3649344196434969379103449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082E2LogH0 = N3.frac (7174741308914517613839711598658817370713161838770659473711659187263356220657143807901660660526899782999374635206710522072164) (7119784015238240405383643602379622565951446326966416750234022411023821835598626543095186306263136676945614500647766483914739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082E2LogH1 = N3.frac (1978154979787535339598138616836597963052579770868731596192008364369848211082018410502108164834895371) (5852928881463302886172645826141455864964668824319127865425546191044658219679468665357691025042789633) := rfl
  have hInt19 : (3649344196434969379103449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5852928881463302886172645826141455864964668824319127865425546191044658219679468665357691025042789633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7119784015238240405383643602379622565951446326966416750234022411023821835598626543095186306263136676945614500647766483914739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (83346291222611772728025 : Int) * (1978154979787535339598138616836597963052579770868731596192008364369848211082018410502108164834895371 : Int) * (7119784015238240405383643602379622565951446326966416750234022411023821835598626543095186306263136676945614500647766483914739 : Int) = (54957293676277208456067996279194804761715511804242723477636776239534385058517264806474354263763106053760134558944038157425 : Int) * 3649344196434969379103449 * 5852928881463302886172645826141455864964668824319127865425546191044658219679468665357691025042789633 := rfl
  have hBridge23 : ((q11EdgeS002G021082E2LogY ^ 2) * q11EdgeS002G021082E2LogH1) = N3.frac (54957293676277208456067996279194804761715511804242723477636776239534385058517264806474354263763106053760134558944038157425) (7119784015238240405383643602379622565951446326966416750234022411023821835598626543095186306263136676945614500647766483914739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7119784015238240405383643602379622565951446326966416750234022411023821835598626543095186306263136676945614500647766483914739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7119784015238240405383643602379622565951446326966416750234022411023821835598626543095186306263136676945614500647766483914739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7119784015238240405383643602379622565951446326966416750234022411023821835598626543095186306263136676945614500647766483914739 + (54957293676277208456067996279194804761715511804242723477636776239534385058517264806474354263763106053760134558944038157425 : Int) * 1) * (7119784015238240405383643602379622565951446326966416750234022411023821835598626543095186306263136676945614500647766483914739 : Int) = (7174741308914517613839711598658817370713161838770659473711659187263356220657143807901660660526899782999374635206710522072164 : Int) * 1 * 7119784015238240405383643602379622565951446326966416750234022411023821835598626543095186306263136676945614500647766483914739 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G021082E2LogY ^ 2) * q11EdgeS002G021082E2LogH1)) = N3.frac (7174741308914517613839711598658817370713161838770659473711659187263356220657143807901660660526899782999374635206710522072164) (7119784015238240405383643602379622565951446326966416750234022411023821835598626543095186306263136676945614500647766483914739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7119784015238240405383643602379622565951446326966416750234022411023821835598626543095186306263136676945614500647766483914739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7119784015238240405383643602379622565951446326966416750234022411023821835598626543095186306263136676945614500647766483914739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7174741308914517613839711598658817370713161838770659473711659187263356220657143807901660660526899782999374635206710522072164 : Int) * 7119784015238240405383643602379622565951446326966416750234022411023821835598626543095186306263136676945614500647766483914739 = (7174741308914517613839711598658817370713161838770659473711659187263356220657143807901660660526899782999374635206710522072164 : Int) * 7119784015238240405383643602379622565951446326966416750234022411023821835598626543095186306263136676945614500647766483914739 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G021082E2LogY ^ 2) * q11EdgeS002G021082E2LogH1)) = q11EdgeS002G021082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082E2LogY ^ 2) 0 5 q11EdgeS002G021082E2LogH1 q11EdgeS002G021082E2LogH0 q11EdgeS002G021082E2LogH1_exact hBridge32
theorem q11EdgeS002G021082E2LogP0_exact : (q11EdgeS002G021082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G021082E2LogP0 := by
  have hBridge1 : q11EdgeS002G021082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G021082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G021082E2LogP1_exact : (q11EdgeS002G021082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G021082E2LogP1 := by
  have hBridge1 : q11EdgeS002G021082E2LogP1 = N3.frac (83346291222611772728025) (3649344196434969379103449) := rfl
  have hBridge2 : q11EdgeS002G021082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G021082E2LogY = N3.frac (-288697577445) (1910325678107) := rfl
  have hInt4 : (1910325678107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1910325678107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3649344196434969379103449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-288697577445 : Int) * (-288697577445 : Int) * (3649344196434969379103449 : Int) = (83346291222611772728025 : Int) * 1910325678107 * 1910325678107 := rfl
  have hBridge8 : (q11EdgeS002G021082E2LogY * q11EdgeS002G021082E2LogY) = N3.frac (83346291222611772728025) (3649344196434969379103449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082E2LogY ^ 2) = (q11EdgeS002G021082E2LogY * q11EdgeS002G021082E2LogY) := pow_two q11EdgeS002G021082E2LogY
  have hBridge10 : (q11EdgeS002G021082E2LogY ^ 2) = N3.frac (83346291222611772728025) (3649344196434969379103449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3649344196434969379103449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3649344196434969379103449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (83346291222611772728025 : Int) * (3649344196434969379103449 : Int) = (83346291222611772728025 : Int) * 1 * 3649344196434969379103449 := rfl
  have hBridge15 : (q11EdgeS002G021082E2LogP0 * (q11EdgeS002G021082E2LogY ^ 2)) = N3.frac (83346291222611772728025) (3649344196434969379103449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3649344196434969379103449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3649344196434969379103449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83346291222611772728025 : Int) * 3649344196434969379103449 = (83346291222611772728025 : Int) * 3649344196434969379103449 := rfl
  have hBridge19 : (q11EdgeS002G021082E2LogP0 * (q11EdgeS002G021082E2LogY ^ 2)) = q11EdgeS002G021082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082E2LogY ^ 2) 0 q11EdgeS002G021082E2LogP0 q11EdgeS002G021082E2LogP1 q11EdgeS002G021082E2LogP0_exact hBridge19
theorem q11EdgeS002G021082E2LogP2_exact : (q11EdgeS002G021082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G021082E2LogP2 := by
  have hBridge1 : q11EdgeS002G021082E2LogP2 = N3.frac (6946604260564412229187672367663855150620400625) (13317713064053592374326988944221647935587043695601) := rfl
  have hBridge2 : q11EdgeS002G021082E2LogP1 = N3.frac (83346291222611772728025) (3649344196434969379103449) := rfl
  have hBridge3 : q11EdgeS002G021082E2LogY = N3.frac (-288697577445) (1910325678107) := rfl
  have hInt4 : (1910325678107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1910325678107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3649344196434969379103449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-288697577445 : Int) * (-288697577445 : Int) * (3649344196434969379103449 : Int) = (83346291222611772728025 : Int) * 1910325678107 * 1910325678107 := rfl
  have hBridge8 : (q11EdgeS002G021082E2LogY * q11EdgeS002G021082E2LogY) = N3.frac (83346291222611772728025) (3649344196434969379103449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082E2LogY ^ 2) = (q11EdgeS002G021082E2LogY * q11EdgeS002G021082E2LogY) := pow_two q11EdgeS002G021082E2LogY
  have hBridge10 : (q11EdgeS002G021082E2LogY ^ 2) = N3.frac (83346291222611772728025) (3649344196434969379103449) := hBridge9.trans hBridge8
  have hInt11 : (3649344196434969379103449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3649344196434969379103449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13317713064053592374326988944221647935587043695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (83346291222611772728025 : Int) * (83346291222611772728025 : Int) * (13317713064053592374326988944221647935587043695601 : Int) = (6946604260564412229187672367663855150620400625 : Int) * 3649344196434969379103449 * 3649344196434969379103449 := rfl
  have hBridge15 : (q11EdgeS002G021082E2LogP1 * (q11EdgeS002G021082E2LogY ^ 2)) = N3.frac (6946604260564412229187672367663855150620400625) (13317713064053592374326988944221647935587043695601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13317713064053592374326988944221647935587043695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13317713064053592374326988944221647935587043695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6946604260564412229187672367663855150620400625 : Int) * 13317713064053592374326988944221647935587043695601 = (6946604260564412229187672367663855150620400625 : Int) * 13317713064053592374326988944221647935587043695601 := rfl
  have hBridge19 : (q11EdgeS002G021082E2LogP1 * (q11EdgeS002G021082E2LogY ^ 2)) = q11EdgeS002G021082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082E2LogY ^ 2) 1 q11EdgeS002G021082E2LogP1 q11EdgeS002G021082E2LogP2 q11EdgeS002G021082E2LogP1_exact hBridge19
theorem q11EdgeS002G021082E2LogP3_exact : (q11EdgeS002G021082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G021082E2LogP3 := by
  have hBridge1 : q11EdgeS002G021082E2LogP3 = N3.frac (578973701709237214782129528043314741040898211927244303511574665015625) (48600918880090150946749338906294864632829668283529613735805976085045227849) := rfl
  have hBridge2 : q11EdgeS002G021082E2LogP2 = N3.frac (6946604260564412229187672367663855150620400625) (13317713064053592374326988944221647935587043695601) := rfl
  have hBridge3 : q11EdgeS002G021082E2LogY = N3.frac (-288697577445) (1910325678107) := rfl
  have hInt4 : (1910325678107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1910325678107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3649344196434969379103449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-288697577445 : Int) * (-288697577445 : Int) * (3649344196434969379103449 : Int) = (83346291222611772728025 : Int) * 1910325678107 * 1910325678107 := rfl
  have hBridge8 : (q11EdgeS002G021082E2LogY * q11EdgeS002G021082E2LogY) = N3.frac (83346291222611772728025) (3649344196434969379103449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082E2LogY ^ 2) = (q11EdgeS002G021082E2LogY * q11EdgeS002G021082E2LogY) := pow_two q11EdgeS002G021082E2LogY
  have hBridge10 : (q11EdgeS002G021082E2LogY ^ 2) = N3.frac (83346291222611772728025) (3649344196434969379103449) := hBridge9.trans hBridge8
  have hInt11 : (13317713064053592374326988944221647935587043695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3649344196434969379103449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (48600918880090150946749338906294864632829668283529613735805976085045227849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6946604260564412229187672367663855150620400625 : Int) * (83346291222611772728025 : Int) * (48600918880090150946749338906294864632829668283529613735805976085045227849 : Int) = (578973701709237214782129528043314741040898211927244303511574665015625 : Int) * 13317713064053592374326988944221647935587043695601 * 3649344196434969379103449 := rfl
  have hBridge15 : (q11EdgeS002G021082E2LogP2 * (q11EdgeS002G021082E2LogY ^ 2)) = N3.frac (578973701709237214782129528043314741040898211927244303511574665015625) (48600918880090150946749338906294864632829668283529613735805976085045227849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (48600918880090150946749338906294864632829668283529613735805976085045227849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (48600918880090150946749338906294864632829668283529613735805976085045227849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (578973701709237214782129528043314741040898211927244303511574665015625 : Int) * 48600918880090150946749338906294864632829668283529613735805976085045227849 = (578973701709237214782129528043314741040898211927244303511574665015625 : Int) * 48600918880090150946749338906294864632829668283529613735805976085045227849 := rfl
  have hBridge19 : (q11EdgeS002G021082E2LogP2 * (q11EdgeS002G021082E2LogY ^ 2)) = q11EdgeS002G021082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082E2LogY ^ 2) 2 q11EdgeS002G021082E2LogP2 q11EdgeS002G021082E2LogP3 q11EdgeS002G021082E2LogP2_exact hBridge19
theorem q11EdgeS002G021082E2LogP4_exact : (q11EdgeS002G021082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G021082E2LogP4 := by
  have hBridge1 : q11EdgeS002G021082E2LogP4 = N3.frac (48255310752891644391660923581852642474390182183237464323623334118569293550323834435500390625) (177361481256463723823413509883074420150444509827852359558349884577110855141802080768414879546751201) := rfl
  have hBridge2 : q11EdgeS002G021082E2LogP3 = N3.frac (578973701709237214782129528043314741040898211927244303511574665015625) (48600918880090150946749338906294864632829668283529613735805976085045227849) := rfl
  have hBridge3 : q11EdgeS002G021082E2LogY = N3.frac (-288697577445) (1910325678107) := rfl
  have hInt4 : (1910325678107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1910325678107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3649344196434969379103449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-288697577445 : Int) * (-288697577445 : Int) * (3649344196434969379103449 : Int) = (83346291222611772728025 : Int) * 1910325678107 * 1910325678107 := rfl
  have hBridge8 : (q11EdgeS002G021082E2LogY * q11EdgeS002G021082E2LogY) = N3.frac (83346291222611772728025) (3649344196434969379103449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082E2LogY ^ 2) = (q11EdgeS002G021082E2LogY * q11EdgeS002G021082E2LogY) := pow_two q11EdgeS002G021082E2LogY
  have hBridge10 : (q11EdgeS002G021082E2LogY ^ 2) = N3.frac (83346291222611772728025) (3649344196434969379103449) := hBridge9.trans hBridge8
  have hInt11 : (48600918880090150946749338906294864632829668283529613735805976085045227849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3649344196434969379103449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (177361481256463723823413509883074420150444509827852359558349884577110855141802080768414879546751201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (578973701709237214782129528043314741040898211927244303511574665015625 : Int) * (83346291222611772728025 : Int) * (177361481256463723823413509883074420150444509827852359558349884577110855141802080768414879546751201 : Int) = (48255310752891644391660923581852642474390182183237464323623334118569293550323834435500390625 : Int) * 48600918880090150946749338906294864632829668283529613735805976085045227849 * 3649344196434969379103449 := rfl
  have hBridge15 : (q11EdgeS002G021082E2LogP3 * (q11EdgeS002G021082E2LogY ^ 2)) = N3.frac (48255310752891644391660923581852642474390182183237464323623334118569293550323834435500390625) (177361481256463723823413509883074420150444509827852359558349884577110855141802080768414879546751201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (177361481256463723823413509883074420150444509827852359558349884577110855141802080768414879546751201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (177361481256463723823413509883074420150444509827852359558349884577110855141802080768414879546751201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48255310752891644391660923581852642474390182183237464323623334118569293550323834435500390625 : Int) * 177361481256463723823413509883074420150444509827852359558349884577110855141802080768414879546751201 = (48255310752891644391660923581852642474390182183237464323623334118569293550323834435500390625 : Int) * 177361481256463723823413509883074420150444509827852359558349884577110855141802080768414879546751201 := rfl
  have hBridge19 : (q11EdgeS002G021082E2LogP3 * (q11EdgeS002G021082E2LogY ^ 2)) = q11EdgeS002G021082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082E2LogY ^ 2) 3 q11EdgeS002G021082E2LogP3 q11EdgeS002G021082E2LogP4 q11EdgeS002G021082E2LogP3_exact hBridge19
theorem q11EdgeS002G021082E2LogP5_exact : (q11EdgeS002G021082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G021082E2LogP5 := by
  have hBridge1 : q11EdgeS002G021082E2LogP5 = N3.frac (4021901183048136355178825003077292288741231846571858136250061593656531676798359812794206182140793103628609384765625) (647253092294385491398513054761783869631949666087856068203092946456711075963511503917744209660285152449601318240706043992249) := rfl
  have hBridge2 : q11EdgeS002G021082E2LogP4 = N3.frac (48255310752891644391660923581852642474390182183237464323623334118569293550323834435500390625) (177361481256463723823413509883074420150444509827852359558349884577110855141802080768414879546751201) := rfl
  have hBridge3 : q11EdgeS002G021082E2LogY = N3.frac (-288697577445) (1910325678107) := rfl
  have hInt4 : (1910325678107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1910325678107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3649344196434969379103449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-288697577445 : Int) * (-288697577445 : Int) * (3649344196434969379103449 : Int) = (83346291222611772728025 : Int) * 1910325678107 * 1910325678107 := rfl
  have hBridge8 : (q11EdgeS002G021082E2LogY * q11EdgeS002G021082E2LogY) = N3.frac (83346291222611772728025) (3649344196434969379103449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082E2LogY ^ 2) = (q11EdgeS002G021082E2LogY * q11EdgeS002G021082E2LogY) := pow_two q11EdgeS002G021082E2LogY
  have hBridge10 : (q11EdgeS002G021082E2LogY ^ 2) = N3.frac (83346291222611772728025) (3649344196434969379103449) := hBridge9.trans hBridge8
  have hInt11 : (177361481256463723823413509883074420150444509827852359558349884577110855141802080768414879546751201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3649344196434969379103449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (647253092294385491398513054761783869631949666087856068203092946456711075963511503917744209660285152449601318240706043992249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48255310752891644391660923581852642474390182183237464323623334118569293550323834435500390625 : Int) * (83346291222611772728025 : Int) * (647253092294385491398513054761783869631949666087856068203092946456711075963511503917744209660285152449601318240706043992249 : Int) = (4021901183048136355178825003077292288741231846571858136250061593656531676798359812794206182140793103628609384765625 : Int) * 177361481256463723823413509883074420150444509827852359558349884577110855141802080768414879546751201 * 3649344196434969379103449 := rfl
  have hBridge15 : (q11EdgeS002G021082E2LogP4 * (q11EdgeS002G021082E2LogY ^ 2)) = N3.frac (4021901183048136355178825003077292288741231846571858136250061593656531676798359812794206182140793103628609384765625) (647253092294385491398513054761783869631949666087856068203092946456711075963511503917744209660285152449601318240706043992249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (647253092294385491398513054761783869631949666087856068203092946456711075963511503917744209660285152449601318240706043992249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (647253092294385491398513054761783869631949666087856068203092946456711075963511503917744209660285152449601318240706043992249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4021901183048136355178825003077292288741231846571858136250061593656531676798359812794206182140793103628609384765625 : Int) * 647253092294385491398513054761783869631949666087856068203092946456711075963511503917744209660285152449601318240706043992249 = (4021901183048136355178825003077292288741231846571858136250061593656531676798359812794206182140793103628609384765625 : Int) * 647253092294385491398513054761783869631949666087856068203092946456711075963511503917744209660285152449601318240706043992249 := rfl
  have hBridge19 : (q11EdgeS002G021082E2LogP4 * (q11EdgeS002G021082E2LogY ^ 2)) = q11EdgeS002G021082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082E2LogY ^ 2) 4 q11EdgeS002G021082E2LogP4 q11EdgeS002G021082E2LogP5 q11EdgeS002G021082E2LogP4_exact hBridge19
theorem q11EdgeS002G021082E2LogP6_exact : (q11EdgeS002G021082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G021082E2LogP6 := by
  have hBridge1 : q11EdgeS002G021082E2LogP6 = N3.frac (335210547270896791761700309857154979381488295406812429973644062496541709301629612947862070191537957235041895745202012354598933281494140625) (2362049315989103292099847766950129076900587069809933452927385067835140937515453443913721822552175320322494507704739785513734644384342027888325166801) := rfl
  have hBridge2 : q11EdgeS002G021082E2LogP5 = N3.frac (4021901183048136355178825003077292288741231846571858136250061593656531676798359812794206182140793103628609384765625) (647253092294385491398513054761783869631949666087856068203092946456711075963511503917744209660285152449601318240706043992249) := rfl
  have hBridge3 : q11EdgeS002G021082E2LogY = N3.frac (-288697577445) (1910325678107) := rfl
  have hInt4 : (1910325678107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1910325678107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3649344196434969379103449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-288697577445 : Int) * (-288697577445 : Int) * (3649344196434969379103449 : Int) = (83346291222611772728025 : Int) * 1910325678107 * 1910325678107 := rfl
  have hBridge8 : (q11EdgeS002G021082E2LogY * q11EdgeS002G021082E2LogY) = N3.frac (83346291222611772728025) (3649344196434969379103449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082E2LogY ^ 2) = (q11EdgeS002G021082E2LogY * q11EdgeS002G021082E2LogY) := pow_two q11EdgeS002G021082E2LogY
  have hBridge10 : (q11EdgeS002G021082E2LogY ^ 2) = N3.frac (83346291222611772728025) (3649344196434969379103449) := hBridge9.trans hBridge8
  have hInt11 : (647253092294385491398513054761783869631949666087856068203092946456711075963511503917744209660285152449601318240706043992249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3649344196434969379103449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2362049315989103292099847766950129076900587069809933452927385067835140937515453443913721822552175320322494507704739785513734644384342027888325166801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4021901183048136355178825003077292288741231846571858136250061593656531676798359812794206182140793103628609384765625 : Int) * (83346291222611772728025 : Int) * (2362049315989103292099847766950129076900587069809933452927385067835140937515453443913721822552175320322494507704739785513734644384342027888325166801 : Int) = (335210547270896791761700309857154979381488295406812429973644062496541709301629612947862070191537957235041895745202012354598933281494140625 : Int) * 647253092294385491398513054761783869631949666087856068203092946456711075963511503917744209660285152449601318240706043992249 * 3649344196434969379103449 := rfl
  have hBridge15 : (q11EdgeS002G021082E2LogP5 * (q11EdgeS002G021082E2LogY ^ 2)) = N3.frac (335210547270896791761700309857154979381488295406812429973644062496541709301629612947862070191537957235041895745202012354598933281494140625) (2362049315989103292099847766950129076900587069809933452927385067835140937515453443913721822552175320322494507704739785513734644384342027888325166801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2362049315989103292099847766950129076900587069809933452927385067835140937515453443913721822552175320322494507704739785513734644384342027888325166801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2362049315989103292099847766950129076900587069809933452927385067835140937515453443913721822552175320322494507704739785513734644384342027888325166801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (335210547270896791761700309857154979381488295406812429973644062496541709301629612947862070191537957235041895745202012354598933281494140625 : Int) * 2362049315989103292099847766950129076900587069809933452927385067835140937515453443913721822552175320322494507704739785513734644384342027888325166801 = (335210547270896791761700309857154979381488295406812429973644062496541709301629612947862070191537957235041895745202012354598933281494140625 : Int) * 2362049315989103292099847766950129076900587069809933452927385067835140937515453443913721822552175320322494507704739785513734644384342027888325166801 := rfl
  have hBridge19 : (q11EdgeS002G021082E2LogP5 * (q11EdgeS002G021082E2LogY ^ 2)) = q11EdgeS002G021082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082E2LogY ^ 2) 5 q11EdgeS002G021082E2LogP5 q11EdgeS002G021082E2LogP6 q11EdgeS002G021082E2LogP5_exact hBridge19
def q11EdgeS002G021082E2LogPositive : QI := ⟨((-1859138926171 : Rat) / 1099511627776), ((-232392365759 : Rat) / 137438953472)⟩
theorem q11EdgeS002G021082E2LogPositive_exact : logPos q11EdgeS002G021082E2LogArgument q11EdgeS002G021082E2LogK = q11EdgeS002G021082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G021082E2LogArgument q11EdgeS002G021082E2LogK q11EdgeS002G021082E2LogDown q11EdgeS002G021082E2LogUp q11EdgeS002G021082E2LogY q11EdgeS002G021082E2LogH0 q11EdgeS002G021082E2LogP6 q11EdgeS002G021082E2LogPositive
    q11EdgeS002G021082E2LogDown_exact q11EdgeS002G021082E2LogUp_exact q11EdgeS002G021082E2LogY_exact q11EdgeS002G021082E2LogH0_exact q11EdgeS002G021082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082E2LogDown = N3.frac (810814050331) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G021082E2LogUp = N3.frac (202703512583) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G021082E2LogY = N3.frac (-288697577445) (1910325678107) := rfl
  have hBridge7 : q11EdgeS002G021082E2LogH0 = N3.frac (7174741308914517613839711598658817370713161838770659473711659187263356220657143807901660660526899782999374635206710522072164) (7119784015238240405383643602379622565951446326966416750234022411023821835598626543095186306263136676945614500647766483914739) := rfl
  have hBridge8 : q11EdgeS002G021082E2LogP6 = N3.frac (335210547270896791761700309857154979381488295406812429973644062496541709301629612947862070191537957235041895745202012354598933281494140625) (2362049315989103292099847766950129076900587069809933452927385067835140937515453443913721822552175320322494507704739785513734644384342027888325166801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (810814050331 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 810814050330 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G021082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1910325678107 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1910325678106 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-288697577445 : Int) * 1 < (0 : Int) * 1910325678107 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 288697577444 rfl
  have hBridge16 : q11EdgeS002G021082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G021082E2LogY) = N3.frac (288697577445) (1910325678107) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-288697577445) (1910325678107))
  have hInt18 : (1910325678107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7119784015238240405383643602379622565951446326966416750234022411023821835598626543095186306263136676945614500647766483914739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13601106226885370823571995538202264757139916034199534518606772113281317520220699723216161039159627153562953614509756699139410888146919073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-288697577445 : Int) * (7174741308914517613839711598658817370713161838770659473711659187263356220657143807901660660526899782999374635206710522072164 : Int) * (13601106226885370823571995538202264757139916034199534518606772113281317520220699723216161039159627153562953614509756699139410888146919073 : Int) = (-2071330434678189617706306743070268686013574314829311067005594669814408540123788283274191881486574504608215653134157934529624948268740980 : Int) * 1910325678107 * 7119784015238240405383643602379622565951446326966416750234022411023821835598626543095186306263136676945614500647766483914739 := rfl
  have hBridge22 : (q11EdgeS002G021082E2LogY * q11EdgeS002G021082E2LogH0) = N3.frac (-2071330434678189617706306743070268686013574314829311067005594669814408540123788283274191881486574504608215653134157934529624948268740980) (13601106226885370823571995538202264757139916034199534518606772113281317520220699723216161039159627153562953614509756699139410888146919073) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (13601106226885370823571995538202264757139916034199534518606772113281317520220699723216161039159627153562953614509756699139410888146919073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13601106226885370823571995538202264757139916034199534518606772113281317520220699723216161039159627153562953614509756699139410888146919073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2071330434678189617706306743070268686013574314829311067005594669814408540123788283274191881486574504608215653134157934529624948268740980 : Int) * (13601106226885370823571995538202264757139916034199534518606772113281317520220699723216161039159627153562953614509756699139410888146919073 : Int) = (-4142660869356379235412613486140537372027148629658622134011189339628817080247576566548383762973149009216431306268315869059249896537481960 : Int) * 1 * 13601106226885370823571995538202264757139916034199534518606772113281317520220699723216161039159627153562953614509756699139410888146919073 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G021082E2LogY * q11EdgeS002G021082E2LogH0)) = N3.frac (-4142660869356379235412613486140537372027148629658622134011189339628817080247576566548383762973149009216431306268315869059249896537481960) (13601106226885370823571995538202264757139916034199534518606772113281317520220699723216161039159627153562953614509756699139410888146919073) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1910325678107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2362049315989103292099847766950129076900587069809933452927385067835140937515453443913721822552175320322494507704739785513734644384342027888325166801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4512283461289059263903507781350475032081291943961057271068050843942471805943124316036069132669148244183019258356840166899506869895576683958784279537634208925707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (288697577445 : Int) * (335210547270896791761700309857154979381488295406812429973644062496541709301629612947862070191537957235041895745202012354598933281494140625 : Int) * (4512283461289059263903507781350475032081291943961057271068050843942471805943124316036069132669148244183019258356840166899506869895576683958784279537634208925707 : Int) = (96774472931120559934225513189866496547354595362569269282904746041459770165779892048720784756299555392520605764720073948911672342948542648399658203125 : Int) * 1910325678107 * 2362049315989103292099847766950129076900587069809933452927385067835140937515453443913721822552175320322494507704739785513734644384342027888325166801 := rfl
  have hBridge32 : ((-q11EdgeS002G021082E2LogY) * q11EdgeS002G021082E2LogP6) = N3.frac (96774472931120559934225513189866496547354595362569269282904746041459770165779892048720784756299555392520605764720073948911672342948542648399658203125) (4512283461289059263903507781350475032081291943961057271068050843942471805943124316036069132669148244183019258356840166899506869895576683958784279537634208925707) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1910325678107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1910325678107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3649344196434969379103449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-288697577445 : Int) * (-288697577445 : Int) * (3649344196434969379103449 : Int) = (83346291222611772728025 : Int) * 1910325678107 * 1910325678107 := rfl
  have hBridge37 : (q11EdgeS002G021082E2LogY * q11EdgeS002G021082E2LogY) = N3.frac (83346291222611772728025) (3649344196434969379103449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G021082E2LogY ^ 2) = (q11EdgeS002G021082E2LogY * q11EdgeS002G021082E2LogY) := pow_two q11EdgeS002G021082E2LogY
  have hBridge39 : (q11EdgeS002G021082E2LogY ^ 2) = N3.frac (83346291222611772728025) (3649344196434969379103449) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3649344196434969379103449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3649344196434969379103449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3649344196434969379103449 - (83346291222611772728025 : Int) * 1) * (3649344196434969379103449 : Int) = (3565997905212357606375424 : Int) * 1 * 3649344196434969379103449 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G021082E2LogY ^ 2)) = N3.frac (3565997905212357606375424) (3649344196434969379103449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4512283461289059263903507781350475032081291943961057271068050843942471805943124316036069132669148244183019258356840166899506869895576683958784279537634208925707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3649344196434969379103449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4409228755785816854036828417685166762492752882760899951415914180789329416474929141599941805578566903805610962827514277777855602191956472908860888080880744005632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3565997905212357606375424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (96774472931120559934225513189866496547354595362569269282904746041459770165779892048720784756299555392520605764720073948911672342948542648399658203125 : Int) * 3649344196434969379103449 * (4409228755785816854036828417685166762492752882760899951415914180789329416474929141599941805578566903805610962827514277777855602191956472908860888080880744005632 : Int) = (96774472931120559934225513189866496547354595362569269282904746041459770165779892048720784756299555392520605764720073948911672342948542648399658203125 : Int) * 4512283461289059263903507781350475032081291943961057271068050843942471805943124316036069132669148244183019258356840166899506869895576683958784279537634208925707 * (3565997905212357606375424 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G021082E2LogY) * q11EdgeS002G021082E2LogP6) / ((1 : Rat) - (q11EdgeS002G021082E2LogY ^ 2))) = N3.frac (96774472931120559934225513189866496547354595362569269282904746041459770165779892048720784756299555392520605764720073948911672342948542648399658203125) (4409228755785816854036828417685166762492752882760899951415914180789329416474929141599941805578566903805610962827514277777855602191956472908860888080880744005632) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4409228755785816854036828417685166762492752882760899951415914180789329416474929141599941805578566903805610962827514277777855602191956472908860888080880744005632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2204614377892908427018414208842583381246376441380449975707957090394664708237464570799970902789283451902805481413757138888927801095978236454430444040440372002816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (96774472931120559934225513189866496547354595362569269282904746041459770165779892048720784756299555392520605764720073948911672342948542648399658203125 : Int) * (2204614377892908427018414208842583381246376441380449975707957090394664708237464570799970902789283451902805481413757138888927801095978236454430444040440372002816 : Int) = (96774472931120559934225513189866496547354595362569269282904746041459770165779892048720784756299555392520605764720073948911672342948542648399658203125 : Int) * 1 * 4409228755785816854036828417685166762492752882760899951415914180789329416474929141599941805578566903805610962827514277777855602191956472908860888080880744005632 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G021082E2LogY) * q11EdgeS002G021082E2LogP6) / ((1 : Rat) - (q11EdgeS002G021082E2LogY ^ 2)))) = N3.frac (96774472931120559934225513189866496547354595362569269282904746041459770165779892048720784756299555392520605764720073948911672342948542648399658203125) (2204614377892908427018414208842583381246376441380449975707957090394664708237464570799970902789283451902805481413757138888927801095978236454430444040440372002816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS002G021082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS002G021082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS002G021082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS002G021082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((202703512583 : Int) * 1099511627776 - (810814050331 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G021082E2LogUp - q11EdgeS002G021082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (810814050331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (810814050331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (810814050331 : Int) = (1 : Int) * 1099511627776 * (810814050331 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G021082E2LogUp - q11EdgeS002G021082E2LogDown) / q11EdgeS002G021082E2LogDown) = N3.frac (1) (810814050331) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (13601106226885370823571995538202264757139916034199534518606772113281317520220699723216161039159627153562953614509756699139410888146919073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2204614377892908427018414208842583381246376441380449975707957090394664708237464570799970902789283451902805481413757138888927801095978236454430444040440372002816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (24250758156821992697202556297268417193710140855184949732787527994341311790612110278799679930682117970930860295551328527778205812055760600998734884444844092030976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4142660869356379235412613486140537372027148629658622134011189339628817080247576566548383762973149009216431306268315869059249896537481960 : Int) * 2204614377892908427018414208842583381246376441380449975707957090394664708237464570799970902789283451902805481413757138888927801095978236454430444040440372002816 - (96774472931120559934225513189866496547354595362569269282904746041459770165779892048720784756299555392520605764720073948911672342948542648399658203125 : Int) * 13601106226885370823571995538202264757139916034199534518606772113281317520220699723216161039159627153562953614509756699139410888146919073) * (24250758156821992697202556297268417193710140855184949732787527994341311790612110278799679930682117970930860295551328527778205812055760600998734884444844092030976 : Int) = (-7386359992129545501296593795091223217297872120913055122701730098338392750059251565849940737739451923375659870036792932733021468564946105945154464858133933909895 : Int) * 13601106226885370823571995538202264757139916034199534518606772113281317520220699723216161039159627153562953614509756699139410888146919073 * 2204614377892908427018414208842583381246376441380449975707957090394664708237464570799970902789283451902805481413757138888927801095978236454430444040440372002816 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G021082E2LogY * q11EdgeS002G021082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G021082E2LogY) * q11EdgeS002G021082E2LogP6) / ((1 : Rat) - (q11EdgeS002G021082E2LogY ^ 2))))) = N3.frac (-7386359992129545501296593795091223217297872120913055122701730098338392750059251565849940737739451923375659870036792932733021468564946105945154464858133933909895) (24250758156821992697202556297268417193710140855184949732787527994341311790612110278799679930682117970930860295551328527778205812055760600998734884444844092030976) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G021082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (24250758156821992697202556297268417193710140855184949732787527994341311790612110278799679930682117970930860295551328527778205812055760600998734884444844092030976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (11563662603770252560235288761743744465689726283638453356164707181139617820077948703193511929837283120599203250671066535843947320964699078082435075972005888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7386359992129545501296593795091223217297872120913055122701730098338392750059251565849940737739451923375659870036792932733021468564946105945154464858133933909895 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 24250758156821992697202556297268417193710140855184949732787527994341311790612110278799679930682117970930860295551328527778205812055760600998734884444844092030976) * (11563662603770252560235288761743744465689726283638453356164707181139617820077948703193511929837283120599203250671066535843947320964699078082435075972005888000000000000000000000 : Int) = (-19552731169611962347447987320109251459529077706682109748492425370560094244609778671472827926068359884348908484350419309927888240581771257227329564614493140776536643328413128243 : Int) * 24250758156821992697202556297268417193710140855184949732787527994341311790612110278799679930682117970930860295551328527778205812055760600998734884444844092030976 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G021082E2LogY * q11EdgeS002G021082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G021082E2LogY) * q11EdgeS002G021082E2LogP6) / ((1 : Rat) - (q11EdgeS002G021082E2LogY ^ 2))))) + ((q11EdgeS002G021082E2LogK : Rat) * L2.hi)) = N3.frac (-19552731169611962347447987320109251459529077706682109748492425370560094244609778671472827926068359884348908484350419309927888240581771257227329564614493140776536643328413128243) (11563662603770252560235288761743744465689726283638453356164707181139617820077948703193511929837283120599203250671066535843947320964699078082435075972005888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (13601106226885370823571995538202264757139916034199534518606772113281317520220699723216161039159627153562953614509756699139410888146919073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2204614377892908427018414208842583381246376441380449975707957090394664708237464570799970902789283451902805481413757138888927801095978236454430444040440372002816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (24250758156821992697202556297268417193710140855184949732787527994341311790612110278799679930682117970930860295551328527778205812055760600998734884444844092030976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4142660869356379235412613486140537372027148629658622134011189339628817080247576566548383762973149009216431306268315869059249896537481960 : Int) * 2204614377892908427018414208842583381246376441380449975707957090394664708237464570799970902789283451902805481413757138888927801095978236454430444040440372002816 + (96774472931120559934225513189866496547354595362569269282904746041459770165779892048720784756299555392520605764720073948911672342948542648399658203125 : Int) * 13601106226885370823571995538202264757139916034199534518606772113281317520220699723216161039159627153562953614509756699139410888146919073) * (24250758156821992697202556297268417193710140855184949732787527994341311790612110278799679930682117970930860295551328527778205812055760600998734884444844092030976 : Int) = (-7386359990000507096811941476538261927120809196871254024725206174114488337147136622202783112667594658737069651401339605909179841688889314400286526593341453441145 : Int) * 13601106226885370823571995538202264757139916034199534518606772113281317520220699723216161039159627153562953614509756699139410888146919073 * 2204614377892908427018414208842583381246376441380449975707957090394664708237464570799970902789283451902805481413757138888927801095978236454430444040440372002816 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G021082E2LogY * q11EdgeS002G021082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082E2LogY) * q11EdgeS002G021082E2LogP6) / ((1 : Rat) - (q11EdgeS002G021082E2LogY ^ 2))))) = N3.frac (-7386359990000507096811941476538261927120809196871254024725206174114488337147136622202783112667594658737069651401339605909179841688889314400286526593341453441145) (24250758156821992697202556297268417193710140855184949732787527994341311790612110278799679930682117970930860295551328527778205812055760600998734884444844092030976) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (24250758156821992697202556297268417193710140855184949732787527994341311790612110278799679930682117970930860295551328527778205812055760600998734884444844092030976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (810814050331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (24250758156821992697202556297268417193710140855184949732787527994341311790612110278799679930682117970930860295551328527778205812055760600998734884444844092030976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7386359990000507096811941476538261927120809196871254024725206174114488337147136622202783112667594658737069651401339605909179841688889314400286526593341453441145 : Int) * 810814050331 + (1 : Int) * 24250758156821992697202556297268417193710140855184949732787527994341311790612110278799679930682117970930860295551328527778205812055760600998734884444844092030976) * (24250758156821992697202556297268417193710140855184949732787527994341311790612110278799679930682117970930860295551328527778205812055760600998734884444844092030976 : Int) = (-7386359989970597947917787429240687882070934434239548771931312788747018672015274572412247573972708430972917344739909100615619830887880325672326292884954311497849 : Int) * 24250758156821992697202556297268417193710140855184949732787527994341311790612110278799679930682117970930860295551328527778205812055760600998734884444844092030976 * 810814050331 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G021082E2LogY * q11EdgeS002G021082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082E2LogY) * q11EdgeS002G021082E2LogP6) / ((1 : Rat) - (q11EdgeS002G021082E2LogY ^ 2))))) + ((q11EdgeS002G021082E2LogUp - q11EdgeS002G021082E2LogDown) / q11EdgeS002G021082E2LogDown)) = N3.frac (-7386359989970597947917787429240687882070934434239548771931312788747018672015274572412247573972708430972917344739909100615619830887880325672326292884954311497849) (24250758156821992697202556297268417193710140855184949732787527994341311790612110278799679930682117970930860295551328527778205812055760600998734884444844092030976) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G021082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (24250758156821992697202556297268417193710140855184949732787527994341311790612110278799679930682117970930860295551328527778205812055760600998734884444844092030976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (11563662603770252560235288761743744465689726283638453356164707181139617820077948703193511929837283120599203250671066535843947320964699078082435075972005888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7386359989970597947917787429240687882070934434239548771931312788747018672015274572412247573972708430972917344739909100615619830887880325672326292884954311497849 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 24250758156821992697202556297268417193710140855184949732787527994341311790612110278799679930682117970930860295551328527778205812055760600998734884444844092030976) * (11563662603770252560235288761743744465689726283638453356164707181139617820077948703193511929837283120599203250671066535843947320964699078082435075972005888000000000000000000000 : Int) = (-19552731168582495931362120448197163389317026887634161299759173040113019365197341208939651605349610021220083351428128475472749386427104148058139833208619296813846542768754272717 : Int) * 24250758156821992697202556297268417193710140855184949732787527994341311790612110278799679930682117970930860295551328527778205812055760600998734884444844092030976 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G021082E2LogY * q11EdgeS002G021082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082E2LogY) * q11EdgeS002G021082E2LogP6) / ((1 : Rat) - (q11EdgeS002G021082E2LogY ^ 2))))) + ((q11EdgeS002G021082E2LogUp - q11EdgeS002G021082E2LogDown) / q11EdgeS002G021082E2LogDown)) + ((q11EdgeS002G021082E2LogK : Rat) * L2.lo)) = N3.frac (-19552731168582495931362120448197163389317026887634161299759173040113019365197341208939651605349610021220083351428128475472749386427104148058139833208619296813846542768754272717) (11563662603770252560235288761743744465689726283638453356164707181139617820077948703193511929837283120599203250671066535843947320964699078082435075972005888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (11563662603770252560235288761743744465689726283638453356164707181139617820077948703193511929837283120599203250671066535843947320964699078082435075972005888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1859138926171 : Int) * 11563662603770252560235288761743744465689726283638453356164707181139617820077948703193511929837283120599203250671066535843947320964699078082435075972005888000000000000000000000 ≤ (-19552731169611962347447987320109251459529077706682109748492425370560094244609778671472827926068359884348908484350419309927888240581771257227329564614493140776536643328413128243 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10596133905139625780038300995301860152469177640540130561832246326186574573431999306591875299859147973792617141254066947930903557020894896529107536812769474265350814530831122432 rfl
  have hInt115 : (-19552731169611962347447987320109251459529077706682109748492425370560094244609778671472827926068359884348908484350419309927888240581771257227329564614493140776536643328413128243 : Int) * 1099511627776 < ((-1859138926171 : Int)+1) * 11563662603770252560235288761743744465689726283638453356164707181139617820077948703193511929837283120599203250671066535843947320964699078082435075972005888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 967528698630626780196987766441884313220548643098322794332460854953043246645949396601636629978135146806586109416999587913043763943804181553327539159236413734649185469168877567 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G021082E2LogY * q11EdgeS002G021082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G021082E2LogY) * q11EdgeS002G021082E2LogP6) / ((1 : Rat) - (q11EdgeS002G021082E2LogY ^ 2))))) + ((q11EdgeS002G021082E2LogK : Rat) * L2.hi))) = N3.frac (-1859138926171) 1099511627776 := root129_rdn_cert (-1859138926171 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (11563662603770252560235288761743744465689726283638453356164707181139617820077948703193511929837283120599203250671066535843947320964699078082435075972005888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1859138926072 : Int)-1) * 11563662603770252560235288761743744465689726283638453356164707181139617820077948703193511929837283120599203250671066535843947320964699078082435075972005888000000000000000000000 < (-19552731168582495931362120448197163389317026887634161299759173040113019365197341208939651605349610021220083351428128475472749386427104148058139833208619296813846542768754272717 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9267493626951269801073249994337476057519827304004056726099689055032053095448735190719002468357128440918261682144614014925559772504481809507049194675815128456987653176303812607 rfl
  have hInt119 : (-19552731168582495931362120448197163389317026887634161299759173040113019365197341208939651605349610021220083351428128475472749386427104148058139833208619296813846542768754272717 : Int) * 1099511627776 ≤ (-1859138926072 : Int) * 11563662603770252560235288761743744465689726283638453356164707181139617820077948703193511929837283120599203250671066535843947320964699078082435075972005888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2296168976818982759162038767406268408169898979634396630065018126107564724629213512474509461480154679680941568526452520918387548460217268575385881296190759543012346823696187392 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G021082E2LogY * q11EdgeS002G021082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082E2LogY) * q11EdgeS002G021082E2LogP6) / ((1 : Rat) - (q11EdgeS002G021082E2LogY ^ 2))))) + ((q11EdgeS002G021082E2LogUp - q11EdgeS002G021082E2LogDown) / q11EdgeS002G021082E2LogDown)) + ((q11EdgeS002G021082E2LogK : Rat) * L2.lo))) = N3.frac (-1859138926072) 1099511627776 := root129_rup_cert (-1859138926072 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G021082E2LogPositive.lo = N3.frac (-1859138926171) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G021082E2LogPositive.hi = N3.frac (-232392365759) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1859138926171 : Int) * 1099511627776 = (-1859138926171 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G021082E2LogY * q11EdgeS002G021082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G021082E2LogY) * q11EdgeS002G021082E2LogP6) / ((1 : Rat) - (q11EdgeS002G021082E2LogY ^ 2))))) + ((q11EdgeS002G021082E2LogK : Rat) * L2.hi))) = q11EdgeS002G021082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1859138926072 : Int) * 137438953472 = (-232392365759 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G021082E2LogY * q11EdgeS002G021082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082E2LogY) * q11EdgeS002G021082E2LogP6) / ((1 : Rat) - (q11EdgeS002G021082E2LogY ^ 2))))) + ((q11EdgeS002G021082E2LogUp - q11EdgeS002G021082E2LogDown) / q11EdgeS002G021082E2LogDown)) + ((q11EdgeS002G021082E2LogK : Rat) * L2.lo))) = q11EdgeS002G021082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G021082E2LogValue : QI := ⟨((-1859138926171 : Rat) / 1099511627776), ((-232392365759 : Rat) / 137438953472)⟩
theorem q11EdgeS002G021082E2LogValue_exact : logI q11EdgeS002G021082E2LogArgument = q11EdgeS002G021082E2LogValue := by
  refine q11LogI082_exact q11EdgeS002G021082E2LogArgument q11EdgeS002G021082E2LogK q11EdgeS002G021082E2LogPositive q11EdgeS002G021082E2LogValue q11EdgeS002G021082E2LogK_exact q11EdgeS002G021082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082E2LogArgument = N3.frac (4665206886038154055644495671543707045774241) (25305181700208447147234873291750756025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25305181700208447147234873291750756025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25305181700208447147234873291750756024999999 rfl
  have hInt7 : (0 : Int) * 25305181700208447147234873291750756025000000 < (4665206886038154055644495671543707045774241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4665206886038154055644495671543707045774240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G021082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G021082E2LogPositive.lo = N3.frac (-1859138926171) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G021082E2LogPositive.hi = N3.frac (-232392365759) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G021082E2LogValue.lo = N3.frac (-1859138926171) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G021082E2LogValue.hi = N3.frac (-232392365759) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1859138926171 : Int) * 1099511627776 = (-1859138926171 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G021082E2LogPositive.lo = q11EdgeS002G021082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-232392365759 : Int) * 137438953472 = (-232392365759 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G021082E2LogPositive.hi = q11EdgeS002G021082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G021082E2AtanMagnitude : Rat := ((1966578878497611203921 : Rat) / 893182176650000000000)
def q11EdgeS002G021082E2AtanReduced : Rat := ((893182176650000000000 : Rat) / 1966578878497611203921)
def q11EdgeS002G021082E2AtanRatio : Rat := ((-180214525197611203921 : Rat) / 4826339933645222407842)
def q11EdgeS002G021082E2AtanDown : Rat := ((-41055534561 : Rat) / 1099511627776)
def q11EdgeS002G021082E2AtanUp : Rat := ((-1282985455 : Rat) / 34359738368)
def q11EdgeS002G021082E2AtanIndex : Nat := 2
theorem q11EdgeS002G021082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G021082E2AtanArgument = q11EdgeS002G021082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS002G021082E2AtanArgument = N3.frac (1966578878497611203921) (893182176650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt5 : (0 : Int) * 893182176650000000000 ≤ (1966578878497611203921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1966578878497611203921 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G021082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G021082E2AtanMagnitude = N3.frac (1966578878497611203921) (893182176650000000000) := rfl
  have hInt8 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1966578878497611203921 : Int) * 893182176650000000000 = (1966578878497611203921 : Int) * 893182176650000000000 := rfl
  have hBridge11 : q11EdgeS002G021082E2AtanArgument = q11EdgeS002G021082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G021082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS002G021082E2AtanMagnitude = q11EdgeS002G021082E2AtanReduced := by
  have hBridge1 : q11EdgeS002G021082E2AtanMagnitude = N3.frac (1966578878497611203921) (893182176650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt5 : (1 : Int) * 893182176650000000000 < (1966578878497611203921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1073396701847611203920 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G021082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1966578878497611203921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1966578878497611203921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 893182176650000000000 * (1966578878497611203921 : Int) = (893182176650000000000 : Int) * 1 * (1966578878497611203921 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G021082E2AtanMagnitude) = N3.frac (893182176650000000000) (1966578878497611203921) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G021082E2AtanReduced = N3.frac (893182176650000000000) (1966578878497611203921) := rfl
  have hInt14 : (1966578878497611203921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1966578878497611203921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (893182176650000000000 : Int) * 1966578878497611203921 = (893182176650000000000 : Int) * 1966578878497611203921 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G021082E2AtanMagnitude) = q11EdgeS002G021082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G021082E2AtanIndex_exact : atIdx q11EdgeS002G021082E2AtanReduced = q11EdgeS002G021082E2AtanIndex := by
  have hBridge1 : q11EdgeS002G021082E2AtanReduced = N3.frac (893182176650000000000) (1966578878497611203921) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1966578878497611203921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1966578878497611203920 rfl
  have hInt12 : (1 : Int) * 1966578878497611203921 ≤ (893182176650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5178878534702388796079 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G021082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1966578878497611203921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1966578878497611203920 rfl
  have hInt24 : (3 : Int) * 1966578878497611203921 ≤ (893182176650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1245720777707166388237 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS002G021082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (1966578878497611203921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1966578878497611203920 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (893182176650000000000 : Int) * 8 < (5 : Int) * 1966578878497611203921 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2687436979288056019604 rfl
  have hBridge37 : q11EdgeS002G021082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS002G021082E2AtanIndex]
theorem q11EdgeS002G021082E2AtanRatio_exact : (q11EdgeS002G021082E2AtanReduced - (q11EdgeS002G021082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS002G021082E2AtanReduced * ((q11EdgeS002G021082E2AtanIndex : Rat) / 4)) = q11EdgeS002G021082E2AtanRatio := by
  have hBridge1 : q11EdgeS002G021082E2AtanReduced = N3.frac (893182176650000000000) (1966578878497611203921) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS002G021082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS002G021082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS002G021082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G021082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1966578878497611203921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3933157756995222407842 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((893182176650000000000 : Int) * 2 - (1 : Int) * 1966578878497611203921) * (3933157756995222407842 : Int) = (-180214525197611203921 : Int) * 1966578878497611203921 * 2 := rfl
  have hBridge16 : (q11EdgeS002G021082E2AtanReduced - ((q11EdgeS002G021082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-180214525197611203921) (3933157756995222407842) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1966578878497611203921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1966578878497611203921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (893182176650000000000 : Int) * (1 : Int) * (1966578878497611203921 : Int) = (446591088325000000000 : Int) * 1966578878497611203921 * 2 := rfl
  have hBridge22 : (q11EdgeS002G021082E2AtanReduced * ((q11EdgeS002G021082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (446591088325000000000) (1966578878497611203921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1966578878497611203921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1966578878497611203921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1966578878497611203921 + (446591088325000000000 : Int) * 1) * (1966578878497611203921 : Int) = (2413169966822611203921 : Int) * 1 * 1966578878497611203921 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G021082E2AtanReduced * ((q11EdgeS002G021082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2413169966822611203921) (1966578878497611203921) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3933157756995222407842 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1966578878497611203921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4826339933645222407842 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2413169966822611203921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-180214525197611203921 : Int) * 1966578878497611203921 * (4826339933645222407842 : Int) = (-180214525197611203921 : Int) * 3933157756995222407842 * (2413169966822611203921 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G021082E2AtanReduced - ((q11EdgeS002G021082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G021082E2AtanReduced * ((q11EdgeS002G021082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-180214525197611203921) (4826339933645222407842) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G021082E2AtanRatio = N3.frac (-180214525197611203921) (4826339933645222407842) := rfl
  have hInt35 : (4826339933645222407842 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4826339933645222407842 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-180214525197611203921 : Int) * 4826339933645222407842 = (-180214525197611203921 : Int) * 4826339933645222407842 := rfl
  have hBridge38 : ((q11EdgeS002G021082E2AtanReduced - ((q11EdgeS002G021082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G021082E2AtanReduced * ((q11EdgeS002G021082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G021082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G021082E2AtanDown_exact : rdn q11EdgeS002G021082E2AtanRatio = q11EdgeS002G021082E2AtanDown := by
  have hBridge1 : q11EdgeS002G021082E2AtanRatio = N3.frac (-180214525197611203921) (4826339933645222407842) := rfl
  have hInt2 : 0 < (4826339933645222407842 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-41055534561 : Int) * 4826339933645222407842 ≤ (-180214525197611203921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1412387735084717666 rfl
  have hInt4 : (-180214525197611203921 : Int) * 1099511627776 < ((-41055534561 : Int)+1) * 4826339933645222407842 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4824927545910137690175 rfl
  have hBridge5 : (rdn q11EdgeS002G021082E2AtanRatio) = N3.frac (-41055534561) 1099511627776 := root129_rdn_cert (-41055534561 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G021082E2AtanDown = N3.frac (-41055534561) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-41055534561 : Int) * 1099511627776 = (-41055534561 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G021082E2AtanRatio) = q11EdgeS002G021082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G021082E2AtanUp_exact : rup q11EdgeS002G021082E2AtanRatio = q11EdgeS002G021082E2AtanUp := by
  have hBridge1 : q11EdgeS002G021082E2AtanRatio = N3.frac (-180214525197611203921) (4826339933645222407842) := rfl
  have hInt2 : 0 < (4826339933645222407842 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-41055534560 : Int)-1) * 4826339933645222407842 < (-180214525197611203921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1412387735084717665 rfl
  have hInt4 : (-180214525197611203921 : Int) * 1099511627776 ≤ (-41055534560 : Int) * 4826339933645222407842 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4824927545910137690176 rfl
  have hBridge5 : (rup q11EdgeS002G021082E2AtanRatio) = N3.frac (-41055534560) 1099511627776 := root129_rup_cert (-41055534560 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G021082E2AtanUp = N3.frac (-1282985455) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-41055534560 : Int) * 34359738368 = (-1282985455 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G021082E2AtanRatio) = q11EdgeS002G021082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G021082E2AtanH0 : Rat := ((993704547144908454183076141139006665122084277279653717474318652457605206419506374647167430737325594023980886350000533687197 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G021082E2AtanH1 : Rat := ((821667747194133979492572318205481909052061917638469054958920827163930123351331871862397300198799209 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G021082E2AtanH2 : Rat := ((135911881317619195631132317196940808934011862970399200418960442693231938077 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G021082E2AtanH3 : Rat := ((16059104129192517825443816713307206853654926617735 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G021082E2AtanH4 : Rat := ((13283014003498115732603447 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G021082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G021082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G021082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G021082E2AtanP1 : Rat := ((1685556918089465462721 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G021082E2AtanP2 : Rat := ((2841102124119256983230909376775882640723841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G021082E2AtanP3 : Rat := ((4788839340307888781276614592047121365611050796647587833441431361 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G021082E2AtanP4 : Rat := ((8071861279674953912732560253668290285365190327149190957102948499443032932564425793281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G021082E2AtanP5 : Rat := ((13605581621814604163343378163699389524346937440338147922932551819211927455521898928653945410697552157777601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G021082E2AtanP6 : Rat := ((22932982227280495416339010262462610878966363003616096344245385300899455426548179467059996949196229637058193758171323072474312321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G021082E2AtanH6_exact : hsum (-q11EdgeS002G021082E2AtanDown ^ 2) 6 0 = q11EdgeS002G021082E2AtanH6 := by
  have hBridge1 : q11EdgeS002G021082E2AtanDown = N3.frac (-41055534561) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-41055534561 : Int) * (-41055534561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1685556918089465462721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082E2AtanDown * q11EdgeS002G021082E2AtanDown) = N3.frac (1685556918089465462721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082E2AtanDown ^ 2) = (q11EdgeS002G021082E2AtanDown * q11EdgeS002G021082E2AtanDown) := pow_two q11EdgeS002G021082E2AtanDown
  have hBridge8 : (q11EdgeS002G021082E2AtanDown ^ 2) = N3.frac (1685556918089465462721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082E2AtanDown ^ 2)) = N3.frac (-1685556918089465462721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1685556918089465462721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G021082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G021082E2AtanH5_exact : hsum (-q11EdgeS002G021082E2AtanDown ^ 2) 5 1 = q11EdgeS002G021082E2AtanH5 := by
  have hBridge1 : q11EdgeS002G021082E2AtanDown = N3.frac (-41055534561) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-41055534561 : Int) * (-41055534561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1685556918089465462721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082E2AtanDown * q11EdgeS002G021082E2AtanDown) = N3.frac (1685556918089465462721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082E2AtanDown ^ 2) = (q11EdgeS002G021082E2AtanDown * q11EdgeS002G021082E2AtanDown) := pow_two q11EdgeS002G021082E2AtanDown
  have hBridge8 : (q11EdgeS002G021082E2AtanDown ^ 2) = N3.frac (1685556918089465462721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082E2AtanDown ^ 2)) = N3.frac (-1685556918089465462721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1685556918089465462721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1685556918089465462721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G021082E2AtanDown ^ 2)) * q11EdgeS002G021082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G021082E2AtanDown ^ 2)) * q11EdgeS002G021082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G021082E2AtanDown ^ 2)) * q11EdgeS002G021082E2AtanH6)) = q11EdgeS002G021082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082E2AtanDown ^ 2) 5 0 q11EdgeS002G021082E2AtanH6 q11EdgeS002G021082E2AtanH5 q11EdgeS002G021082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ab585fad734cb68f : q11EdgeS002G021082E2AtanH4 = N3.frac (13283014003498115732603447) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G021082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082E2AtanH4_exact : hsum (-q11EdgeS002G021082E2AtanDown ^ 2) 4 2 = q11EdgeS002G021082E2AtanH4 := by
  have hBridge1 : q11EdgeS002G021082E2AtanDown = N3.frac (-41055534561) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-41055534561 : Int) * (-41055534561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1685556918089465462721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082E2AtanDown * q11EdgeS002G021082E2AtanDown) = N3.frac (1685556918089465462721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082E2AtanDown ^ 2) = (q11EdgeS002G021082E2AtanDown * q11EdgeS002G021082E2AtanDown) := pow_two q11EdgeS002G021082E2AtanDown
  have hBridge8 : (q11EdgeS002G021082E2AtanDown ^ 2) = N3.frac (1685556918089465462721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082E2AtanDown ^ 2)) = N3.frac (-1685556918089465462721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1685556918089465462721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082E2AtanH4 = N3.frac (13283014003498115732603447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ab585fad734cb68f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1685556918089465462721 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1685556918089465462721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G021082E2AtanDown ^ 2)) * q11EdgeS002G021082E2AtanH5) = N3.frac (-1685556918089465462721) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1685556918089465462721 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13283014003498115732603447 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G021082E2AtanDown ^ 2)) * q11EdgeS002G021082E2AtanH5)) = N3.frac (13283014003498115732603447) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13283014003498115732603447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13283014003498115732603447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G021082E2AtanDown ^ 2)) * q11EdgeS002G021082E2AtanH5)) = q11EdgeS002G021082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082E2AtanDown ^ 2) 4 1 q11EdgeS002G021082E2AtanH5 q11EdgeS002G021082E2AtanH4 q11EdgeS002G021082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_77cbd89e47079cf1 : q11EdgeS002G021082E2AtanH3 = N3.frac (16059104129192517825443816713307206853654926617735) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G021082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082E2AtanH3_exact : hsum (-q11EdgeS002G021082E2AtanDown ^ 2) 3 3 = q11EdgeS002G021082E2AtanH3 := by
  have hBridge1 : q11EdgeS002G021082E2AtanDown = N3.frac (-41055534561) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-41055534561 : Int) * (-41055534561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1685556918089465462721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082E2AtanDown * q11EdgeS002G021082E2AtanDown) = N3.frac (1685556918089465462721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082E2AtanDown ^ 2) = (q11EdgeS002G021082E2AtanDown * q11EdgeS002G021082E2AtanDown) := pow_two q11EdgeS002G021082E2AtanDown
  have hBridge8 : (q11EdgeS002G021082E2AtanDown ^ 2) = N3.frac (1685556918089465462721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082E2AtanDown ^ 2)) = N3.frac (-1685556918089465462721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1685556918089465462721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082E2AtanH3 = N3.frac (16059104129192517825443816713307206853654926617735) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_77cbd89e47079cf1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082E2AtanH4 = N3.frac (13283014003498115732603447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ab585fad734cb68f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1685556918089465462721 : Int) * (13283014003498115732603447 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-2487697349630610685245206653129480365761622143 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082E2AtanDown ^ 2)) * q11EdgeS002G021082E2AtanH4) = N3.frac (-2487697349630610685245206653129480365761622143) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-2487697349630610685245206653129480365761622143 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16059104129192517825443816713307206853654926617735 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G021082E2AtanDown ^ 2)) * q11EdgeS002G021082E2AtanH4)) = N3.frac (16059104129192517825443816713307206853654926617735) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16059104129192517825443816713307206853654926617735 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16059104129192517825443816713307206853654926617735 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G021082E2AtanDown ^ 2)) * q11EdgeS002G021082E2AtanH4)) = q11EdgeS002G021082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082E2AtanDown ^ 2) 3 2 q11EdgeS002G021082E2AtanH4 q11EdgeS002G021082E2AtanH3 q11EdgeS002G021082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e3c3c175cc98a5fb : q11EdgeS002G021082E2AtanH2 = N3.frac (135911881317619195631132317196940808934011862970399200418960442693231938077) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G021082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082E2AtanH2_exact : hsum (-q11EdgeS002G021082E2AtanDown ^ 2) 2 4 = q11EdgeS002G021082E2AtanH2 := by
  have hBridge1 : q11EdgeS002G021082E2AtanDown = N3.frac (-41055534561) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-41055534561 : Int) * (-41055534561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1685556918089465462721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082E2AtanDown * q11EdgeS002G021082E2AtanDown) = N3.frac (1685556918089465462721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082E2AtanDown ^ 2) = (q11EdgeS002G021082E2AtanDown * q11EdgeS002G021082E2AtanDown) := pow_two q11EdgeS002G021082E2AtanDown
  have hBridge8 : (q11EdgeS002G021082E2AtanDown ^ 2) = N3.frac (1685556918089465462721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082E2AtanDown ^ 2)) = N3.frac (-1685556918089465462721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1685556918089465462721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082E2AtanH2 = N3.frac (135911881317619195631132317196940808934011862970399200418960442693231938077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e3c3c175cc98a5fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082E2AtanH3 = N3.frac (16059104129192517825443816713307206853654926617735) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_77cbd89e47079cf1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1685556918089465462721 : Int) * (16059104129192517825443816713307206853654926617735 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-27068534063279549356318072052783356940879417804691871280646961259956935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082E2AtanDown ^ 2)) * q11EdgeS002G021082E2AtanH3) = N3.frac (-27068534063279549356318072052783356940879417804691871280646961259956935) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-27068534063279549356318072052783356940879417804691871280646961259956935 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135911881317619195631132317196940808934011862970399200418960442693231938077 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G021082E2AtanDown ^ 2)) * q11EdgeS002G021082E2AtanH3)) = N3.frac (135911881317619195631132317196940808934011862970399200418960442693231938077) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135911881317619195631132317196940808934011862970399200418960442693231938077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135911881317619195631132317196940808934011862970399200418960442693231938077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G021082E2AtanDown ^ 2)) * q11EdgeS002G021082E2AtanH3)) = q11EdgeS002G021082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082E2AtanDown ^ 2) 2 3 q11EdgeS002G021082E2AtanH3 q11EdgeS002G021082E2AtanH2 q11EdgeS002G021082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_474a62ab476fdaf9 : q11EdgeS002G021082E2AtanH1 = N3.frac (821667747194133979492572318205481909052061917638469054958920827163930123351331871862397300198799209) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G021082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082E2AtanH1_exact : hsum (-q11EdgeS002G021082E2AtanDown ^ 2) 1 5 = q11EdgeS002G021082E2AtanH1 := by
  have hBridge1 : q11EdgeS002G021082E2AtanDown = N3.frac (-41055534561) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-41055534561 : Int) * (-41055534561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1685556918089465462721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082E2AtanDown * q11EdgeS002G021082E2AtanDown) = N3.frac (1685556918089465462721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082E2AtanDown ^ 2) = (q11EdgeS002G021082E2AtanDown * q11EdgeS002G021082E2AtanDown) := pow_two q11EdgeS002G021082E2AtanDown
  have hBridge8 : (q11EdgeS002G021082E2AtanDown ^ 2) = N3.frac (1685556918089465462721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082E2AtanDown ^ 2)) = N3.frac (-1685556918089465462721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1685556918089465462721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082E2AtanH1 = N3.frac (821667747194133979492572318205481909052061917638469054958920827163930123351331871862397300198799209) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_474a62ab476fdaf9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082E2AtanH2 = N3.frac (135911881317619195631132317196940808934011862970399200418960442693231938077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e3c3c175cc98a5fb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1685556918089465462721 : Int) * (135911881317619195631132317196940808934011862970399200418960442693231938077 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-229087211805467409837012889931885023326441156280753823563397282541490358071579965481034423927517 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082E2AtanDown ^ 2)) * q11EdgeS002G021082E2AtanH2) = N3.frac (-229087211805467409837012889931885023326441156280753823563397282541490358071579965481034423927517) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-229087211805467409837012889931885023326441156280753823563397282541490358071579965481034423927517 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821667747194133979492572318205481909052061917638469054958920827163930123351331871862397300198799209 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G021082E2AtanDown ^ 2)) * q11EdgeS002G021082E2AtanH2)) = N3.frac (821667747194133979492572318205481909052061917638469054958920827163930123351331871862397300198799209) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821667747194133979492572318205481909052061917638469054958920827163930123351331871862397300198799209 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821667747194133979492572318205481909052061917638469054958920827163930123351331871862397300198799209 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G021082E2AtanDown ^ 2)) * q11EdgeS002G021082E2AtanH2)) = q11EdgeS002G021082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082E2AtanDown ^ 2) 1 4 q11EdgeS002G021082E2AtanH2 q11EdgeS002G021082E2AtanH1 q11EdgeS002G021082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_98d5bbdd43a82eb3 : q11EdgeS002G021082E2AtanH0 = N3.frac (993704547144908454183076141139006665122084277279653717474318652457605206419506374647167430737325594023980886350000533687197) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G021082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082E2AtanH0_exact : hsum (-q11EdgeS002G021082E2AtanDown ^ 2) 0 6 = q11EdgeS002G021082E2AtanH0 := by
  have hBridge1 : q11EdgeS002G021082E2AtanDown = N3.frac (-41055534561) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-41055534561 : Int) * (-41055534561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1685556918089465462721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082E2AtanDown * q11EdgeS002G021082E2AtanDown) = N3.frac (1685556918089465462721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082E2AtanDown ^ 2) = (q11EdgeS002G021082E2AtanDown * q11EdgeS002G021082E2AtanDown) := pow_two q11EdgeS002G021082E2AtanDown
  have hBridge8 : (q11EdgeS002G021082E2AtanDown ^ 2) = N3.frac (1685556918089465462721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082E2AtanDown ^ 2)) = N3.frac (-1685556918089465462721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1685556918089465462721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082E2AtanH0 = N3.frac (993704547144908454183076141139006665122084277279653717474318652457605206419506374647167430737325594023980886350000533687197) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_98d5bbdd43a82eb3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082E2AtanH1 = N3.frac (821667747194133979492572318205481909052061917638469054958920827163930123351331871862397300198799209) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_474a62ab476fdaf9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1685556918089465462721 : Int) * (821667747194133979492572318205481909052061917638469054958920827163930123351331871862397300198799209 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-461655918551352834452740082152906494852452959597334965485199810544128056977485285246030275527471078841834859507251262563 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082E2AtanDown ^ 2)) * q11EdgeS002G021082E2AtanH1) = N3.frac (-461655918551352834452740082152906494852452959597334965485199810544128056977485285246030275527471078841834859507251262563) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-461655918551352834452740082152906494852452959597334965485199810544128056977485285246030275527471078841834859507251262563 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993704547144908454183076141139006665122084277279653717474318652457605206419506374647167430737325594023980886350000533687197 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G021082E2AtanDown ^ 2)) * q11EdgeS002G021082E2AtanH1)) = N3.frac (993704547144908454183076141139006665122084277279653717474318652457605206419506374647167430737325594023980886350000533687197) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993704547144908454183076141139006665122084277279653717474318652457605206419506374647167430737325594023980886350000533687197 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993704547144908454183076141139006665122084277279653717474318652457605206419506374647167430737325594023980886350000533687197 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G021082E2AtanDown ^ 2)) * q11EdgeS002G021082E2AtanH1)) = q11EdgeS002G021082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082E2AtanDown ^ 2) 0 5 q11EdgeS002G021082E2AtanH1 q11EdgeS002G021082E2AtanH0 q11EdgeS002G021082E2AtanH1_exact hBridge33
theorem q11EdgeS002G021082E2AtanP0_exact : (q11EdgeS002G021082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G021082E2AtanP0 := by
  have hBridge1 : q11EdgeS002G021082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G021082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c08f341ed32ee8de : q11EdgeS002G021082E2AtanP1 = N3.frac (1685556918089465462721) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G021082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082E2AtanP1_exact : (q11EdgeS002G021082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G021082E2AtanP1 := by
  have hBridge1 : q11EdgeS002G021082E2AtanP1 = N3.frac (1685556918089465462721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c08f341ed32ee8de
  have hBridge2 : q11EdgeS002G021082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G021082E2AtanDown = N3.frac (-41055534561) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-41055534561 : Int) * (-41055534561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1685556918089465462721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G021082E2AtanDown * q11EdgeS002G021082E2AtanDown) = N3.frac (1685556918089465462721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082E2AtanDown ^ 2) = (q11EdgeS002G021082E2AtanDown * q11EdgeS002G021082E2AtanDown) := pow_two q11EdgeS002G021082E2AtanDown
  have hBridge10 : (q11EdgeS002G021082E2AtanDown ^ 2) = N3.frac (1685556918089465462721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1685556918089465462721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1685556918089465462721 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082E2AtanP0 * (q11EdgeS002G021082E2AtanDown ^ 2)) = N3.frac (1685556918089465462721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1685556918089465462721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1685556918089465462721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082E2AtanP0 * (q11EdgeS002G021082E2AtanDown ^ 2)) = q11EdgeS002G021082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082E2AtanDown ^ 2) 0 q11EdgeS002G021082E2AtanP0 q11EdgeS002G021082E2AtanP1 q11EdgeS002G021082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e67af371436850fb : q11EdgeS002G021082E2AtanP2 = N3.frac (2841102124119256983230909376775882640723841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G021082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082E2AtanP2_exact : (q11EdgeS002G021082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G021082E2AtanP2 := by
  have hBridge1 : q11EdgeS002G021082E2AtanP2 = N3.frac (2841102124119256983230909376775882640723841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e67af371436850fb
  have hBridge2 : q11EdgeS002G021082E2AtanP1 = N3.frac (1685556918089465462721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c08f341ed32ee8de
  have hBridge3 : q11EdgeS002G021082E2AtanDown = N3.frac (-41055534561) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-41055534561 : Int) * (-41055534561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1685556918089465462721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G021082E2AtanDown * q11EdgeS002G021082E2AtanDown) = N3.frac (1685556918089465462721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082E2AtanDown ^ 2) = (q11EdgeS002G021082E2AtanDown * q11EdgeS002G021082E2AtanDown) := pow_two q11EdgeS002G021082E2AtanDown
  have hBridge10 : (q11EdgeS002G021082E2AtanDown ^ 2) = N3.frac (1685556918089465462721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1685556918089465462721 : Int) * (1685556918089465462721 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2841102124119256983230909376775882640723841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082E2AtanP1 * (q11EdgeS002G021082E2AtanDown ^ 2)) = N3.frac (2841102124119256983230909376775882640723841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2841102124119256983230909376775882640723841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2841102124119256983230909376775882640723841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082E2AtanP1 * (q11EdgeS002G021082E2AtanDown ^ 2)) = q11EdgeS002G021082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082E2AtanDown ^ 2) 1 q11EdgeS002G021082E2AtanP1 q11EdgeS002G021082E2AtanP2 q11EdgeS002G021082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_70ce33a51bc49fe4 : q11EdgeS002G021082E2AtanP3 = N3.frac (4788839340307888781276614592047121365611050796647587833441431361) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G021082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082E2AtanP3_exact : (q11EdgeS002G021082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G021082E2AtanP3 := by
  have hBridge1 : q11EdgeS002G021082E2AtanP3 = N3.frac (4788839340307888781276614592047121365611050796647587833441431361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_70ce33a51bc49fe4
  have hBridge2 : q11EdgeS002G021082E2AtanP2 = N3.frac (2841102124119256983230909376775882640723841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e67af371436850fb
  have hBridge3 : q11EdgeS002G021082E2AtanDown = N3.frac (-41055534561) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-41055534561 : Int) * (-41055534561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1685556918089465462721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G021082E2AtanDown * q11EdgeS002G021082E2AtanDown) = N3.frac (1685556918089465462721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082E2AtanDown ^ 2) = (q11EdgeS002G021082E2AtanDown * q11EdgeS002G021082E2AtanDown) := pow_two q11EdgeS002G021082E2AtanDown
  have hBridge10 : (q11EdgeS002G021082E2AtanDown ^ 2) = N3.frac (1685556918089465462721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2841102124119256983230909376775882640723841 : Int) * (1685556918089465462721 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4788839340307888781276614592047121365611050796647587833441431361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082E2AtanP2 * (q11EdgeS002G021082E2AtanDown ^ 2)) = N3.frac (4788839340307888781276614592047121365611050796647587833441431361) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4788839340307888781276614592047121365611050796647587833441431361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4788839340307888781276614592047121365611050796647587833441431361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082E2AtanP2 * (q11EdgeS002G021082E2AtanDown ^ 2)) = q11EdgeS002G021082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082E2AtanDown ^ 2) 2 q11EdgeS002G021082E2AtanP2 q11EdgeS002G021082E2AtanP3 q11EdgeS002G021082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2b38c4c4121f0f3b : q11EdgeS002G021082E2AtanP4 = N3.frac (8071861279674953912732560253668290285365190327149190957102948499443032932564425793281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G021082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082E2AtanP4_exact : (q11EdgeS002G021082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G021082E2AtanP4 := by
  have hBridge1 : q11EdgeS002G021082E2AtanP4 = N3.frac (8071861279674953912732560253668290285365190327149190957102948499443032932564425793281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2b38c4c4121f0f3b
  have hBridge2 : q11EdgeS002G021082E2AtanP3 = N3.frac (4788839340307888781276614592047121365611050796647587833441431361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_70ce33a51bc49fe4
  have hBridge3 : q11EdgeS002G021082E2AtanDown = N3.frac (-41055534561) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-41055534561 : Int) * (-41055534561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1685556918089465462721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G021082E2AtanDown * q11EdgeS002G021082E2AtanDown) = N3.frac (1685556918089465462721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082E2AtanDown ^ 2) = (q11EdgeS002G021082E2AtanDown * q11EdgeS002G021082E2AtanDown) := pow_two q11EdgeS002G021082E2AtanDown
  have hBridge10 : (q11EdgeS002G021082E2AtanDown ^ 2) = N3.frac (1685556918089465462721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4788839340307888781276614592047121365611050796647587833441431361 : Int) * (1685556918089465462721 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (8071861279674953912732560253668290285365190327149190957102948499443032932564425793281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082E2AtanP3 * (q11EdgeS002G021082E2AtanDown ^ 2)) = N3.frac (8071861279674953912732560253668290285365190327149190957102948499443032932564425793281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8071861279674953912732560253668290285365190327149190957102948499443032932564425793281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (8071861279674953912732560253668290285365190327149190957102948499443032932564425793281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082E2AtanP3 * (q11EdgeS002G021082E2AtanDown ^ 2)) = q11EdgeS002G021082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082E2AtanDown ^ 2) 3 q11EdgeS002G021082E2AtanP3 q11EdgeS002G021082E2AtanP4 q11EdgeS002G021082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4dce195dee9181ab : q11EdgeS002G021082E2AtanP5 = N3.frac (13605581621814604163343378163699389524346937440338147922932551819211927455521898928653945410697552157777601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G021082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082E2AtanP5_exact : (q11EdgeS002G021082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G021082E2AtanP5 := by
  have hBridge1 : q11EdgeS002G021082E2AtanP5 = N3.frac (13605581621814604163343378163699389524346937440338147922932551819211927455521898928653945410697552157777601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4dce195dee9181ab
  have hBridge2 : q11EdgeS002G021082E2AtanP4 = N3.frac (8071861279674953912732560253668290285365190327149190957102948499443032932564425793281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2b38c4c4121f0f3b
  have hBridge3 : q11EdgeS002G021082E2AtanDown = N3.frac (-41055534561) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-41055534561 : Int) * (-41055534561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1685556918089465462721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G021082E2AtanDown * q11EdgeS002G021082E2AtanDown) = N3.frac (1685556918089465462721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082E2AtanDown ^ 2) = (q11EdgeS002G021082E2AtanDown * q11EdgeS002G021082E2AtanDown) := pow_two q11EdgeS002G021082E2AtanDown
  have hBridge10 : (q11EdgeS002G021082E2AtanDown ^ 2) = N3.frac (1685556918089465462721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8071861279674953912732560253668290285365190327149190957102948499443032932564425793281 : Int) * (1685556918089465462721 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (13605581621814604163343378163699389524346937440338147922932551819211927455521898928653945410697552157777601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082E2AtanP4 * (q11EdgeS002G021082E2AtanDown ^ 2)) = N3.frac (13605581621814604163343378163699389524346937440338147922932551819211927455521898928653945410697552157777601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13605581621814604163343378163699389524346937440338147922932551819211927455521898928653945410697552157777601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (13605581621814604163343378163699389524346937440338147922932551819211927455521898928653945410697552157777601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082E2AtanP4 * (q11EdgeS002G021082E2AtanDown ^ 2)) = q11EdgeS002G021082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082E2AtanDown ^ 2) 4 q11EdgeS002G021082E2AtanP4 q11EdgeS002G021082E2AtanP5 q11EdgeS002G021082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7007b87c51978940 : q11EdgeS002G021082E2AtanP6 = N3.frac (22932982227280495416339010262462610878966363003616096344245385300899455426548179467059996949196229637058193758171323072474312321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G021082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082E2AtanP6_exact : (q11EdgeS002G021082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G021082E2AtanP6 := by
  have hBridge1 : q11EdgeS002G021082E2AtanP6 = N3.frac (22932982227280495416339010262462610878966363003616096344245385300899455426548179467059996949196229637058193758171323072474312321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7007b87c51978940
  have hBridge2 : q11EdgeS002G021082E2AtanP5 = N3.frac (13605581621814604163343378163699389524346937440338147922932551819211927455521898928653945410697552157777601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4dce195dee9181ab
  have hBridge3 : q11EdgeS002G021082E2AtanDown = N3.frac (-41055534561) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-41055534561 : Int) * (-41055534561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1685556918089465462721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G021082E2AtanDown * q11EdgeS002G021082E2AtanDown) = N3.frac (1685556918089465462721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082E2AtanDown ^ 2) = (q11EdgeS002G021082E2AtanDown * q11EdgeS002G021082E2AtanDown) := pow_two q11EdgeS002G021082E2AtanDown
  have hBridge10 : (q11EdgeS002G021082E2AtanDown ^ 2) = N3.frac (1685556918089465462721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13605581621814604163343378163699389524346937440338147922932551819211927455521898928653945410697552157777601 : Int) * (1685556918089465462721 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (22932982227280495416339010262462610878966363003616096344245385300899455426548179467059996949196229637058193758171323072474312321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082E2AtanP5 * (q11EdgeS002G021082E2AtanDown ^ 2)) = N3.frac (22932982227280495416339010262462610878966363003616096344245385300899455426548179467059996949196229637058193758171323072474312321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22932982227280495416339010262462610878966363003616096344245385300899455426548179467059996949196229637058193758171323072474312321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (22932982227280495416339010262462610878966363003616096344245385300899455426548179467059996949196229637058193758171323072474312321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082E2AtanP5 * (q11EdgeS002G021082E2AtanDown ^ 2)) = q11EdgeS002G021082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082E2AtanDown ^ 2) 5 q11EdgeS002G021082E2AtanP5 q11EdgeS002G021082E2AtanP6 q11EdgeS002G021082E2AtanP5_exact hBridge19
def q11EdgeS002G021082E2AtanSeries : QI := ⟨((-641168228407310136095107548873236962110433961995426664958550947808738402765461924281120982799043348767080467911593096365140172569368677248137403575898150170081 : Rat) / (5005 * 2 ^ 520)), ((-641168228391685783875801107552608952788153758294393031782505226925085365375991368070232043849280826859283245923562279957823459062512292597841871002706975756831 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G021082E2AtanShifted : QI := ⟨((698462147009934300892808556651724251716810021048710477940602968973045568735106420605529623881502690701338865946387397796243599576802427673626361611763054765836051950415962607 : Rat) / (477313995361328125 * 2 ^ 520)), ((139692429402284871047330128640394000049897771010636543290571584141942290534902757681772977250631729321035479630942863974515660938731487073908572919508381547084884769542545309 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G021082E2AtanPositive : QI := ⟨((375004747896837282952069174201059298992978513743406269106934689784115868446979501265084932698254656267557338724564982567933877182595892824027066457794172767214780113394032739 : Rat) / (95462799072265625 * 2 ^ 520)), ((1875023739485676469112379617551802338527279409937814650925350547377467995809986810777420500688431935315220609237197410069274184956863690893752401459255795001778227104559341073 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS002G021082E2AtanValue : QI := ⟨((1258359358701 : Rat) / 1099511627776), ((1258359358703 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8e571ef481eac3a2 : q11EdgeS002G021082E2AtanSeries.lo = N3.frac (-641168228407310136095107548873236962110433961995426664958550947808738402765461924281120982799043348767080467911593096365140172569368677248137403575898150170081) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G021082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c7d751725a5f6243 : q11EdgeS002G021082E2AtanSeries.hi = N3.frac (-641168228391685783875801107552608952788153758294393031782505226925085365375991368070232043849280826859283245923562279957823459062512292597841871002706975756831) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G021082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082E2AtanSeries_exact : atser q11EdgeS002G021082E2AtanRatio = q11EdgeS002G021082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G021082E2AtanRatio q11EdgeS002G021082E2AtanDown q11EdgeS002G021082E2AtanUp q11EdgeS002G021082E2AtanH0 q11EdgeS002G021082E2AtanP6 q11EdgeS002G021082E2AtanSeries
    q11EdgeS002G021082E2AtanDown_exact q11EdgeS002G021082E2AtanUp_exact q11EdgeS002G021082E2AtanH0_exact q11EdgeS002G021082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082E2AtanDown = N3.frac (-41055534561) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G021082E2AtanUp = N3.frac (-1282985455) (34359738368) := rfl
  have hBridge6 : q11EdgeS002G021082E2AtanH0 = N3.frac (993704547144908454183076141139006665122084277279653717474318652457605206419506374647167430737325594023980886350000533687197) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_98d5bbdd43a82eb3
  have hBridge7 : q11EdgeS002G021082E2AtanP6 = N3.frac (22932982227280495416339010262462610878966363003616096344245385300899455426548179467059996949196229637058193758171323072474312321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7007b87c51978940
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-41055534561 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41055534560 rfl
  have hBridge11 : q11EdgeS002G021082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-41055534561 : Int) * (993704547144908454183076141139006665122084277279653717474318652457605206419506374647167430737325594023980886350000533687197 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-40797071378730642915894367533827002045129084330209530259879019065900158139449583028886596633389844638161402342345860053163161196715517 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G021082E2AtanDown * q11EdgeS002G021082E2AtanH0) = N3.frac (-40797071378730642915894367533827002045129084330209530259879019065900158139449583028886596633389844638161402342345860053163161196715517) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G021082E2AtanDown) = N3.frac (41055534561) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-41055534561) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (41055534561 : Int) * (22932982227280495416339010262462610878966363003616096344245385300899455426548179467059996949196229637058193758171323072474312321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (941525844418913136606708319923067401911698104251432411437072169685838976650727779041512265808280367035135160206837230561065837279523626081 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G021082E2AtanDown) * q11EdgeS002G021082E2AtanP6) = N3.frac (941525844418913136606708319923067401911698104251432411437072169685838976650727779041512265808280367035135160206837230561065837279523626081) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (941525844418913136606708319923067401911698104251432411437072169685838976650727779041512265808280367035135160206837230561065837279523626081 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (941525844418913136606708319923067401911698104251432411437072169685838976650727779041512265808280367035135160206837230561065837279523626081 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G021082E2AtanDown) * q11EdgeS002G021082E2AtanP6) / (13 : Rat)) = N3.frac (941525844418913136606708319923067401911698104251432411437072169685838976650727779041512265808280367035135160206837230561065837279523626081) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-40797071378730642915894367533827002045129084330209530259879019065900158139449583028886596633389844638161402342345860053163161196715517 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (941525844418913136606708319923067401911698104251432411437072169685838976650727779041512265808280367035135160206837230561065837279523626081 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-641168228407310136095107548873236962110433961995426664958550947808738402765461924281120982799043348767080467911593096365140172569368677248137403575898150170081 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G021082E2AtanDown * q11EdgeS002G021082E2AtanH0) - (((-q11EdgeS002G021082E2AtanDown) * q11EdgeS002G021082E2AtanP6) / (13 : Rat))) = N3.frac (-641168228407310136095107548873236962110433961995426664958550947808738402765461924281120982799043348767080467911593096365140172569368677248137403575898150170081) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-40797071378730642915894367533827002045129084330209530259879019065900158139449583028886596633389844638161402342345860053163161196715517 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (941525844418913136606708319923067401911698104251432411437072169685838976650727779041512265808280367035135160206837230561065837279523626081 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-641168228407310135370132648670673846923268555654664765486543407535135445958916353623024970777982958905116023239217213748086099210104009716116708870664958087711 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G021082E2AtanDown * q11EdgeS002G021082E2AtanH0) + (((-q11EdgeS002G021082E2AtanDown) * q11EdgeS002G021082E2AtanP6) / (13 : Rat))) = N3.frac (-641168228407310135370132648670673846923268555654664765486543407535135445958916353623024970777982958905116023239217213748086099210104009716116708870664958087711) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-1282985455 : Int) * 1099511627776 - (-41055534561 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G021082E2AtanUp - q11EdgeS002G021082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-641168228407310135370132648670673846923268555654664765486543407535135445958916353623024970777982958905116023239217213748086099210104009716116708870664958087711 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-641168228391685783875801107552608952788153758294393031782505226925085365375991368070232043849280826859283245923562279957823459062512292597841871002706975756831 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G021082E2AtanDown * q11EdgeS002G021082E2AtanH0) + (((-q11EdgeS002G021082E2AtanDown) * q11EdgeS002G021082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G021082E2AtanUp - q11EdgeS002G021082E2AtanDown)) = N3.frac (-641168228391685783875801107552608952788153758294393031782505226925085365375991368070232043849280826859283245923562279957823459062512292597841871002706975756831) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G021082E2AtanSeries.lo = N3.frac (-641168228407310136095107548873236962110433961995426664958550947808738402765461924281120982799043348767080467911593096365140172569368677248137403575898150170081) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e571ef481eac3a2
  have hBridge53 : q11EdgeS002G021082E2AtanSeries.hi = N3.frac (-641168228391685783875801107552608952788153758294393031782505226925085365375991368070232043849280826859283245923562279957823459062512292597841871002706975756831) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7d751725a5f6243
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-641168228407310136095107548873236962110433961995426664958550947808738402765461924281120982799043348767080467911593096365140172569368677248137403575898150170081 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-641168228407310136095107548873236962110433961995426664958550947808738402765461924281120982799043348767080467911593096365140172569368677248137403575898150170081 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G021082E2AtanDown * q11EdgeS002G021082E2AtanH0) - (((-q11EdgeS002G021082E2AtanDown) * q11EdgeS002G021082E2AtanP6) / (13 : Rat))) = q11EdgeS002G021082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-641168228391685783875801107552608952788153758294393031782505226925085365375991368070232043849280826859283245923562279957823459062512292597841871002706975756831 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-641168228391685783875801107552608952788153758294393031782505226925085365375991368070232043849280826859283245923562279957823459062512292597841871002706975756831 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G021082E2AtanDown * q11EdgeS002G021082E2AtanH0) + (((-q11EdgeS002G021082E2AtanDown) * q11EdgeS002G021082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G021082E2AtanUp - q11EdgeS002G021082E2AtanDown)) = q11EdgeS002G021082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_0d591a43162ba327 : q11EdgeS002G021082E2AtanShifted.lo = N3.frac (698462147009934300892808556651724251716810021048710477940602968973045568735106420605529623881502690701338865946387397796243599576802427673626361611763054765836051950415962607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G021082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_08263f4e927557f3 : q11EdgeS002G021082E2AtanShifted.hi = N3.frac (139692429402284871047330128640394000049897771010636543290571584141942290534902757681772977250631729321035479630942863974515660938731487073908572919508381547084884769542545309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G021082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082E2AtanShifted_exact : atanS q11EdgeS002G021082E2AtanReduced = q11EdgeS002G021082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G021082E2AtanReduced q11EdgeS002G021082E2AtanRatio q11EdgeS002G021082E2AtanIndex q11EdgeS002G021082E2AtanSeries q11EdgeS002G021082E2AtanShifted
    q11EdgeS002G021082E2AtanIndex_exact q11EdgeS002G021082E2AtanRatio_exact q11EdgeS002G021082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G021082E2AtanSeries.lo = N3.frac (-641168228407310136095107548873236962110433961995426664958550947808738402765461924281120982799043348767080467911593096365140172569368677248137403575898150170081) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e571ef481eac3a2
  have hBridge9 : q11EdgeS002G021082E2AtanSeries.hi = N3.frac (-641168228391685783875801107552608952788153758294393031782505226925085365375991368070232043849280826859283245923562279957823459062512292597841871002706975756831) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7d751725a5f6243
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-641168228407310136095107548873236962110433961995426664958550947808738402765461924281120982799043348767080467911593096365140172569368677248137403575898150170081 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (698462147009934300892808556651724251716810021048710477940602968973045568735106420605529623881502690701338865946387397796243599576802427673626361611763054765836051950415962607 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS002G021082E2AtanSeries.lo) = N3.frac (698462147009934300892808556651724251716810021048710477940602968973045568735106420605529623881502690701338865946387397796243599576802427673626361611763054765836051950415962607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-641168228391685783875801107552608952788153758294393031782505226925085365375991368070232043849280826859283245923562279957823459062512292597841871002706975756831 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (139692429402284871047330128640394000049897771010636543290571584141942290534902757681772977250631729321035479630942863974515660938731487073908572919508381547084884769542545309 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS002G021082E2AtanSeries.hi) = N3.frac (139692429402284871047330128640394000049897771010636543290571584141942290534902757681772977250631729321035479630942863974515660938731487073908572919508381547084884769542545309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G021082E2AtanShifted.lo = N3.frac (698462147009934300892808556651724251716810021048710477940602968973045568735106420605529623881502690701338865946387397796243599576802427673626361611763054765836051950415962607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d591a43162ba327
  have hBridge21 : q11EdgeS002G021082E2AtanShifted.hi = N3.frac (139692429402284871047330128640394000049897771010636543290571584141942290534902757681772977250631729321035479630942863974515660938731487073908572919508381547084884769542545309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_08263f4e927557f3
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (698462147009934300892808556651724251716810021048710477940602968973045568735106420605529623881502690701338865946387397796243599576802427673626361611763054765836051950415962607 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (698462147009934300892808556651724251716810021048710477940602968973045568735106420605529623881502690701338865946387397796243599576802427673626361611763054765836051950415962607 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS002G021082E2AtanSeries.lo) = q11EdgeS002G021082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (139692429402284871047330128640394000049897771010636543290571584141942290534902757681772977250631729321035479630942863974515660938731487073908572919508381547084884769542545309 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (139692429402284871047330128640394000049897771010636543290571584141942290534902757681772977250631729321035479630942863974515660938731487073908572919508381547084884769542545309 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS002G021082E2AtanSeries.hi) = q11EdgeS002G021082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G021082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d1acf0008edfe597 : q11EdgeS002G021082E2AtanPositive.lo = N3.frac (375004747896837282952069174201059298992978513743406269106934689784115868446979501265084932698254656267557338724564982567933877182595892824027066457794172767214780113394032739) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G021082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1213cc23870fba3d : q11EdgeS002G021082E2AtanPositive.hi = N3.frac (1875023739485676469112379617551802338527279409937814650925350547377467995809986810777420500688431935315220609237197410069274184956863690893752401459255795001778227104559341073) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G021082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082E2AtanPositive_exact : atanP q11EdgeS002G021082E2AtanMagnitude = q11EdgeS002G021082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G021082E2AtanMagnitude q11EdgeS002G021082E2AtanReduced q11EdgeS002G021082E2AtanShifted q11EdgeS002G021082E2AtanPositive
    q11EdgeS002G021082E2AtanReduced_exact q11EdgeS002G021082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082E2AtanMagnitude = N3.frac (1966578878497611203921) (893182176650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt7 : (1 : Int) * 893182176650000000000 < (1966578878497611203921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1073396701847611203920 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G021082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G021082E2AtanShifted.lo = N3.frac (698462147009934300892808556651724251716810021048710477940602968973045568735106420605529623881502690701338865946387397796243599576802427673626361611763054765836051950415962607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d591a43162ba327
  have hBridge24 : q11EdgeS002G021082E2AtanShifted.hi = N3.frac (139692429402284871047330128640394000049897771010636543290571584141942290534902757681772977250631729321035479630942863974515660938731487073908572919508381547084884769542545309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_08263f4e927557f3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) - (139692429402284871047330128640394000049897771010636543290571584141942290534902757681772977250631729321035479630942863974515660938731487073908572919508381547084884769542545309 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (375004747896837282952069174201059298992978513743406269106934689784115868446979501265084932698254656267557338724564982567933877182595892824027066457794172767214780113394032739 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G021082E2AtanShifted.hi) = N3.frac (375004747896837282952069174201059298992978513743406269106934689784115868446979501265084932698254656267557338724564982567933877182595892824027066457794172767214780113394032739) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (698462147009934300892808556651724251716810021048710477940602968973045568735106420605529623881502690701338865946387397796243599576802427673626361611763054765836051950415962607 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1875023739485676469112379617551802338527279409937814650925350547377467995809986810777420500688431935315220609237197410069274184956863690893752401459255795001778227104559341073 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G021082E2AtanShifted.lo) = N3.frac (1875023739485676469112379617551802338527279409937814650925350547377467995809986810777420500688431935315220609237197410069274184956863690893752401459255795001778227104559341073) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G021082E2AtanPositive.lo = N3.frac (375004747896837282952069174201059298992978513743406269106934689784115868446979501265084932698254656267557338724564982567933877182595892824027066457794172767214780113394032739) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d1acf0008edfe597
  have hBridge46 : q11EdgeS002G021082E2AtanPositive.hi = N3.frac (1875023739485676469112379617551802338527279409937814650925350547377467995809986810777420500688431935315220609237197410069274184956863690893752401459255795001778227104559341073) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1213cc23870fba3d
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (375004747896837282952069174201059298992978513743406269106934689784115868446979501265084932698254656267557338724564982567933877182595892824027066457794172767214780113394032739 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (375004747896837282952069174201059298992978513743406269106934689784115868446979501265084932698254656267557338724564982567933877182595892824027066457794172767214780113394032739 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G021082E2AtanShifted.hi) = q11EdgeS002G021082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1875023739485676469112379617551802338527279409937814650925350547377467995809986810777420500688431935315220609237197410069274184956863690893752401459255795001778227104559341073 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1875023739485676469112379617551802338527279409937814650925350547377467995809986810777420500688431935315220609237197410069274184956863690893752401459255795001778227104559341073 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G021082E2AtanShifted.lo) = q11EdgeS002G021082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G021082E2AtanValue_exact : atanI q11EdgeS002G021082E2AtanArgument = q11EdgeS002G021082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G021082E2AtanArgument q11EdgeS002G021082E2AtanMagnitude q11EdgeS002G021082E2AtanPositive q11EdgeS002G021082E2AtanValue
    q11EdgeS002G021082E2AtanMagnitude_exact q11EdgeS002G021082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082E2AtanArgument = N3.frac (1966578878497611203921) (893182176650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt7 : (0 : Int) * 893182176650000000000 ≤ (1966578878497611203921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1966578878497611203921 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G021082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G021082E2AtanPositive.lo = N3.frac (375004747896837282952069174201059298992978513743406269106934689784115868446979501265084932698254656267557338724564982567933877182595892824027066457794172767214780113394032739) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d1acf0008edfe597
  have hBridge10 : q11EdgeS002G021082E2AtanPositive.hi = N3.frac (1875023739485676469112379617551802338527279409937814650925350547377467995809986810777420500688431935315220609237197410069274184956863690893752401459255795001778227104559341073) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1213cc23870fba3d
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1258359358701 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (375004747896837282952069174201059298992978513743406269106934689784115868446979501265084932698254656267557338724564982567933877182595892824027066457794172767214780113394032739 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 160503901607252153083841976854703975995619468057774253525633023466303473089595058520303497007122998120131352593275656583874844116773756780740842689559550683786796942925758464 rfl
  have hInt13 : (375004747896837282952069174201059298992978513743406269106934689784115868446979501265084932698254656267557338724564982567933877182595892824027066457794172767214780113394032739 : Int) * 1099511627776 < ((1258359358701 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 167162498243151648104478311797738699141266400751136531901644442480119519930512864423511839234700008010672404487893106524147803263469371063897342922136986916213203057074241535 rfl
  have hBridge14 : (rdn q11EdgeS002G021082E2AtanPositive.lo) = N3.frac (1258359358701) 1099511627776 := root129_rdn_cert (1258359358701 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1258359358703 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1875023739485676469112379617551802338527279409937814650925350547377467995809986810777420500688431935315220609237197410069274184956863690893752401459255795001778227104559341073 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 802519594863579360910066981387272902759975108113409479630039040330805382929022286506241880680001288574765507289357481301775621233477519398883681116992322289444454360204443647 rfl
  have hInt17 : (1875023739485676469112379617551802338527279409937814650925350547377467995809986810777420500688431935315220609237197410069274184956863690893752401459255795001778227104559341073 : Int) * 1099511627776 ≤ (1258359358703 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 835812404388439645031534461874940472924454235931144447506348289401309582171517328212834800529113742079253278116486334238337615667738119824307246941490365710555545639795556352 rfl
  have hBridge18 : (rup q11EdgeS002G021082E2AtanPositive.hi) = N3.frac (1258359358703) 1099511627776 := root129_rup_cert (1258359358703 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G021082E2AtanValue.lo = N3.frac (1258359358701) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G021082E2AtanValue.hi = N3.frac (1258359358703) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1258359358701 : Int) * 1099511627776 = (1258359358701 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G021082E2AtanPositive.lo) = q11EdgeS002G021082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1258359358703 : Int) * 1099511627776 = (1258359358703 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G021082E2AtanPositive.hi) = q11EdgeS002G021082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G021082E2 : EV := ⟨⟨((-569813390341 : Rat) / 1099511627776), ((-569813390321 : Rat) / 1099511627776)⟩, ⟨((-1859138926171 : Rat) / 2199023255552), ((-232392365759 : Rat) / 274877906944)⟩, ⟨((1258359358701 : Rat) / 1099511627776), ((1258359358703 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G021082E2AtU_exact : edge q11EdgeS002G021082E2U q11EdgeS002G021082Y = q11EdgeS002G021082E2 := by
  refine q11Edge082_exact q11EdgeS002G021082E2U q11EdgeS002G021082Y q11EdgeS002G021082E2LogArgument q11EdgeS002G021082E2AtanArgument q11EdgeS002G021082E2LogValue q11EdgeS002G021082E2AtanValue q11EdgeS002G021082E2
    q11EdgeS002G021082E2LogArgument_exact q11EdgeS002G021082E2AtanArgument_exact q11EdgeS002G021082E2LogValue_exact q11EdgeS002G021082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082E2U = N3.frac (1966578878497611203921) (5030425598317546645000) := rfl
  have hBridge5 : q11EdgeS002G021082Y = N3.frac (178636435330000000) (1006085119663509329) := rfl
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
  have hInt17 : 0 < (5030425598317546645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5030425598317546644999 rfl
  have hInt18 : (0 : Int) * 5030425598317546645000 ≤ (1966578878497611203921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1966578878497611203921 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G021082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006085119663509329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006085119663509328 rfl
  have hInt22 : (0 : Int) * 1006085119663509329 ≤ (178636435330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178636435330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G021082E2LogValue.lo = N3.frac (-1859138926171) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G021082E2LogValue.hi = N3.frac (-232392365759) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1859138926171 : Int) * (2199023255552 : Int) = (-1859138926171 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082E2LogValue.lo) = N3.frac (-1859138926171) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-232392365759 : Int) * (274877906944 : Int) = (-232392365759 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082E2LogValue.hi) = N3.frac (-232392365759) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G021082E2AtanValue.lo = N3.frac (1258359358701) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G021082E2AtanValue.hi = N3.frac (1258359358703) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1859138926171 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4058162181723 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4058162181723) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11062022876024368877173515223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1966578878497611203921 : Int) * (-4058162181723 : Int) * (11062022876024368877173515223040000 : Int) = (-7980696032094236415747854012135883 : Int) * 5030425598317546645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082E2LogValue.lo) - (1 : Rat))) = N3.frac (-7980696032094236415747854012135883) (11062022876024368877173515223040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8642205371894038185291808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (178636435330000000 : Int) * (1258359358701 : Int) * (8642205371894038185291808768 : Int) = (1756162735956964525830703125 : Int) * 1006085119663509329 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G021082Y * q11EdgeS002G021082E2AtanValue.lo) = N3.frac (1756162735956964525830703125) (8642205371894038185291808768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11062022876024368877173515223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8642205371894038185291808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11062022876024368877173515223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7980696032094236415747854012135883 : Int) * 8642205371894038185291808768 + (1756162735956964525830703125 : Int) * 11062022876024368877173515223040000) * (11062022876024368877173515223040000 : Int) = (-5732807730069321822684554012135883 : Int) * 11062022876024368877173515223040000 * 8642205371894038185291808768 := rfl
  have hBridge57 : ((q11EdgeS002G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082E2AtanValue.lo)) = N3.frac (-5732807730069321822684554012135883) (11062022876024368877173515223040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-232392365759 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-507270272703 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082E2LogValue.hi) - (1 : Rat)) = N3.frac (-507270272703) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1382752859503046109646689402880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1966578878497611203921 : Int) * (-507270272703 : Int) * (1382752859503046109646689402880000 : Int) = (-997587003987443138347073812868463 : Int) * 5030425598317546645000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082E2LogValue.hi) - (1 : Rat))) = N3.frac (-997587003987443138347073812868463) (1382752859503046109646689402880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8642205371894038185291808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (178636435330000000 : Int) * (1258359358703 : Int) * (8642205371894038185291808768 : Int) = (1756162735959755720132734375 : Int) * 1006085119663509329 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G021082Y * q11EdgeS002G021082E2AtanValue.hi) = N3.frac (1756162735959755720132734375) (8642205371894038185291808768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1382752859503046109646689402880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8642205371894038185291808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1382752859503046109646689402880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-997587003987443138347073812868463 : Int) * 8642205371894038185291808768 + (1756162735959755720132734375 : Int) * 1382752859503046109646689402880000) * (1382752859503046109646689402880000 : Int) = (-716600966233882223125836312868463 : Int) * 1382752859503046109646689402880000 * 8642205371894038185291808768 := rfl
  have hBridge77 : ((q11EdgeS002G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082E2AtanValue.hi)) = N3.frac (-716600966233882223125836312868463) (1382752859503046109646689402880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11062022876024368877173515223040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-569813390341 : Int) * 11062022876024368877173515223040000 ≤ (-5732807730069321822684554012135883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1789494656750890517080820827553792 rfl
  have hInt80 : (-5732807730069321822684554012135883 : Int) * 1099511627776 < ((-569813390341 : Int)+1) * 11062022876024368877173515223040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9272528219273478360092694395486207 rfl
  have hBridge81 : (rdn ((q11EdgeS002G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082E2AtanValue.lo))) = N3.frac (-569813390341) 1099511627776 := root129_rdn_cert (-569813390341 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1382752859503046109646689402880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-569813390321 : Int)-1) * 1382752859503046109646689402880000 < (-716600966233882223125836312868463 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1200584351114722995028782022131711 rfl
  have hInt84 : (-716600966233882223125836312868463 : Int) * 1099511627776 ≤ (-569813390321 : Int) * 1382752859503046109646689402880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182168508388323114617907380748288 rfl
  have hBridge85 : (rup ((q11EdgeS002G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082E2AtanValue.hi))) = N3.frac (-569813390321) 1099511627776 := root129_rup_cert (-569813390321 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G021082E2.g.lo = N3.frac (-569813390341) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-569813390341 : Int) * 1099511627776 = (-569813390341 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082E2AtanValue.lo))) = q11EdgeS002G021082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G021082E2.g.hi = N3.frac (-569813390321) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-569813390321 : Int) * 1099511627776 = (-569813390321 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G021082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082E2AtanValue.hi))) = q11EdgeS002G021082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G021082E2.l.lo = N3.frac (-1859138926171) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1859138926171 : Int) * 2199023255552 = (-1859138926171 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082E2LogValue.lo) = q11EdgeS002G021082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G021082E2.l.hi = N3.frac (-232392365759) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-232392365759 : Int) * 274877906944 = (-232392365759 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082E2LogValue.hi) = q11EdgeS002G021082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G021082E2.a.lo = N3.frac (1258359358701) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1258359358701 : Int) * 1099511627776 = (1258359358701 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G021082E2AtanValue.lo = q11EdgeS002G021082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G021082E2.a.hi = N3.frac (1258359358703) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1258359358703 : Int) * 1099511627776 = (1258359358703 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G021082E2AtanValue.hi = q11EdgeS002G021082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G021082E2_exact : edge (q11EdgeS002G021082X - 2) q11EdgeS002G021082Y = q11EdgeS002G021082E2 := by
  rw [q11EdgeS002G021082E2U_exact]
  exact q11EdgeS002G021082E2AtU_exact

end Li2Lean.P0.Q11Data
end
