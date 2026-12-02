/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G007.Coordinates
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
def q11EdgeS000G007082E2U : Rat := ((2031644237017267674169 : Rat) / 5000165455763525405000)
def q11EdgeS000G007082E2LogArgument : Rat := ((4131916638652993592226483400677206749840561 : Rat) / 25001654585010863733774739594080414025000000)
def q11EdgeS000G007082E2AtanArgument : Rat := ((2031644237017267674169 : Rat) / 65866021950000000000)
theorem q11EdgeS000G007082E2U_exact : q11EdgeS000G007082X - 2 = q11EdgeS000G007082E2U := by
  have hBridge1 : q11EdgeS000G007082X = N3.frac (12031975148544318484169) (5000165455763525405000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031975148544318484169 : Int) * 1 - (2 : Int) * 5000165455763525405000) * (5000165455763525405000 : Int) = (2031644237017267674169 : Int) * 5000165455763525405000 * 1 := rfl
  have hBridge7 : (q11EdgeS000G007082X - (2 : Rat)) = N3.frac (2031644237017267674169) (5000165455763525405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G007082E2U = N3.frac (2031644237017267674169) (5000165455763525405000) := rfl
  have hInt9 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2031644237017267674169 : Int) * 5000165455763525405000 = (2031644237017267674169 : Int) * 5000165455763525405000 := rfl
  have hBridge12 : (q11EdgeS000G007082X - (2 : Rat)) = q11EdgeS000G007082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G007082E2LogArgument_exact : q11EdgeS000G007082E2U ^ 2 + q11EdgeS000G007082Y ^ 2 = q11EdgeS000G007082E2LogArgument := by
  have hBridge1 : q11EdgeS000G007082E2U = N3.frac (2031644237017267674169) (5000165455763525405000) := rfl
  have hInt2 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2031644237017267674169 : Int) * (2031644237017267674169 : Int) * (25001654585010863733774739594080414025000000 : Int) = (4127578305805475710423983400677206749840561 : Int) * 5000165455763525405000 * 5000165455763525405000 := rfl
  have hBridge6 : (q11EdgeS000G007082E2U * q11EdgeS000G007082E2U) = N3.frac (4127578305805475710423983400677206749840561) (25001654585010863733774739594080414025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082E2U ^ 2) = (q11EdgeS000G007082E2U * q11EdgeS000G007082E2U) := pow_two q11EdgeS000G007082E2U
  have hBridge8 : (q11EdgeS000G007082E2U ^ 2) = N3.frac (4127578305805475710423983400677206749840561) (25001654585010863733774739594080414025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082Y = N3.frac (13173204390000000) (1000033091152705081) := rfl
  have hInt10 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000066183400434549350989583763216561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13173204390000000 : Int) * (13173204390000000 : Int) * (1000066183400434549350989583763216561 : Int) = (173533313900715272100000000000000 : Int) * 1000033091152705081 * 1000033091152705081 := rfl
  have hBridge14 : (q11EdgeS000G007082Y * q11EdgeS000G007082Y) = N3.frac (173533313900715272100000000000000) (1000066183400434549350989583763216561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G007082Y ^ 2) = (q11EdgeS000G007082Y * q11EdgeS000G007082Y) := pow_two q11EdgeS000G007082Y
  have hBridge16 : (q11EdgeS000G007082Y ^ 2) = N3.frac (173533313900715272100000000000000) (1000066183400434549350989583763216561) := hBridge15.trans hBridge14
  have hInt17 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000066183400434549350989583763216561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4127578305805475710423983400677206749840561 : Int) * 1000066183400434549350989583763216561 + (173533313900715272100000000000000 : Int) * 25001654585010863733774739594080414025000000) * (25001654585010863733774739594080414025000000 : Int) = (4131916638652993592226483400677206749840561 : Int) * 25001654585010863733774739594080414025000000 * 1000066183400434549350989583763216561 := rfl
  have hBridge21 : ((q11EdgeS000G007082E2U ^ 2) + (q11EdgeS000G007082Y ^ 2)) = N3.frac (4131916638652993592226483400677206749840561) (25001654585010863733774739594080414025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G007082E2LogArgument = N3.frac (4131916638652993592226483400677206749840561) (25001654585010863733774739594080414025000000) := rfl
  have hInt23 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4131916638652993592226483400677206749840561 : Int) * 25001654585010863733774739594080414025000000 = (4131916638652993592226483400677206749840561 : Int) * 25001654585010863733774739594080414025000000 := rfl
  have hBridge26 : ((q11EdgeS000G007082E2U ^ 2) + (q11EdgeS000G007082Y ^ 2)) = q11EdgeS000G007082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G007082E2AtanArgument_exact : q11EdgeS000G007082E2U / q11EdgeS000G007082Y = q11EdgeS000G007082E2AtanArgument := by
  have hBridge1 : q11EdgeS000G007082E2U = N3.frac (2031644237017267674169) (5000165455763525405000) := rfl
  have hBridge2 : q11EdgeS000G007082Y = N3.frac (13173204390000000) (1000033091152705081) := rfl
  have hInt3 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13173204390000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2031644237017267674169 : Int) * 1000033091152705081 * (65866021950000000000 : Int) = (2031644237017267674169 : Int) * 5000165455763525405000 * (13173204390000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G007082E2U / q11EdgeS000G007082Y) = N3.frac (2031644237017267674169) (65866021950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G007082E2AtanArgument = N3.frac (2031644237017267674169) (65866021950000000000) := rfl
  have hInt10 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2031644237017267674169 : Int) * 65866021950000000000 = (2031644237017267674169 : Int) * 65866021950000000000 := rfl
  have hBridge13 : (q11EdgeS000G007082E2U / q11EdgeS000G007082Y) = q11EdgeS000G007082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G007082E2LogK : Int := -3
def q11EdgeS000G007082E2LogDown : Rat := ((1453692714217 : Rat) / 1099511627776)
def q11EdgeS000G007082E2LogUp : Rat := ((726846357109 : Rat) / 549755813888)
def q11EdgeS000G007082E2LogY : Rat := ((354181086441 : Rat) / 2553204341993)
theorem q11EdgeS000G007082E2LogK_exact : logRed q11EdgeS000G007082E2LogArgument = q11EdgeS000G007082E2LogK := by
  have hBridge1 : q11EdgeS000G007082E2LogArgument = N3.frac (4131916638652993592226483400677206749840561) (25001654585010863733774739594080414025000000) := rfl
  have hInt2 : (25001654585010863733774739594080414025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8750817415302391901507846750453230677982959 : Int) * 4131916638652993592226483400677206749840561 + (1446210208094778594241988100553386121011373 : Int) * 25001654585010863733774739594080414025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G007082E2LogArgument.num = (4131916638652993592226483400677206749840561 : Int) ∧ q11EdgeS000G007082E2LogArgument.den = (25001654585010863733774739594080414025000000 : Nat) := N3.canonical hInt2 (-8750817415302391901507846750453230677982959) (1446210208094778594241988100553386121011373) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4131916638652993592226483400677206749840561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4131916638652993592226483400677206749840561 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4131916638652993592226483400677206749840561 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25001654585010863733774739594080414025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25001654585010863733774739594080414025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25001654585010863733774739594080414025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3125206823126357966721842449260051753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4131916638652993592226483400677206749840561 : Int) * 8 * (3125206823126357966721842449260051753125000 : Int) = (4131916638652993592226483400677206749840561 : Int) * 25001654585010863733774739594080414025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G007082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4131916638652993592226483400677206749840561) (3125206823126357966721842449260051753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (3125206823126357966721842449260051753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3125206823126357966721842449260051753124999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (4131916638652993592226483400677206749840561 : Int) * 3 ≤ (4 : Int) * 3125206823126357966721842449260051753125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105077376546451090207919595008586762978317 rfl
  have hBridge43 : (q11EdgeS000G007082E2LogArgument / pow2z (-3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (3125206823126357966721842449260051753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3125206823126357966721842449260051753124999 rfl
  have hInt46 : (2 : Int) * 3125206823126357966721842449260051753125000 ≤ (4131916638652993592226483400677206749840561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6145336269706264843235765303511516743271683 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G007082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS000G007082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G007082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4131916638652993592226483400677206749840561 : Int) - (Nat.log2 25001654585010863733774739594080414025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS000G007082E2LogArgument (-3) he hBridge43 hBridge47
theorem q11EdgeS000G007082E2LogDown_exact : rdn (q11EdgeS000G007082E2LogArgument / pow2z q11EdgeS000G007082E2LogK) = q11EdgeS000G007082E2LogDown := by
  have hInt1 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt2 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge3 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge3]
  have hBridge6 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge5
  have hBridge7 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS000G007082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G007082E2LogK]
  have hBridge9 : pow2z q11EdgeS000G007082E2LogK = N3.frac (1) (8) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G007082E2LogArgument = N3.frac (4131916638652993592226483400677206749840561) (25001654585010863733774739594080414025000000) := rfl
  have hInt11 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3125206823126357966721842449260051753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4131916638652993592226483400677206749840561 : Int) * 8 * (3125206823126357966721842449260051753125000 : Int) = (4131916638652993592226483400677206749840561 : Int) * 25001654585010863733774739594080414025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS000G007082E2LogArgument / pow2z q11EdgeS000G007082E2LogK) = N3.frac (4131916638652993592226483400677206749840561) (3125206823126357966721842449260051753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (3125206823126357966721842449260051753125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1453692714217 : Int) * 3125206823126357966721842449260051753125000 ≤ (4131916638652993592226483400677206749840561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48226406421832010947877987919191900897336 rfl
  have hInt19 : (4131916638652993592226483400677206749840561 : Int) * 1099511627776 < ((1453692714217 : Int)+1) * 3125206823126357966721842449260051753125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3076980416704525955773964461340859852227663 rfl
  have hBridge20 : (rdn (q11EdgeS000G007082E2LogArgument / pow2z q11EdgeS000G007082E2LogK)) = N3.frac (1453692714217) 1099511627776 := root129_rdn_cert (1453692714217 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS000G007082E2LogDown = N3.frac (1453692714217) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1453692714217 : Int) * 1099511627776 = (1453692714217 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS000G007082E2LogArgument / pow2z q11EdgeS000G007082E2LogK)) = q11EdgeS000G007082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS000G007082E2LogUp_exact : rup (q11EdgeS000G007082E2LogArgument / pow2z q11EdgeS000G007082E2LogK) = q11EdgeS000G007082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt10 : (-(-3 : Int)).toNat = 3 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 3 = 8 := rfl
  have hBridge12 : (2 : Rat) ^ 3 = 8 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-3 : Int) = ((1 : Rat) / (8 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS000G007082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G007082E2LogK]
  have hBridge16 : pow2z q11EdgeS000G007082E2LogK = N3.frac (1) (8) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS000G007082E2LogArgument = N3.frac (4131916638652993592226483400677206749840561) (25001654585010863733774739594080414025000000) := rfl
  have hInt18 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3125206823126357966721842449260051753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4131916638652993592226483400677206749840561 : Int) * 8 * (3125206823126357966721842449260051753125000 : Int) = (4131916638652993592226483400677206749840561 : Int) * 25001654585010863733774739594080414025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G007082E2LogArgument / pow2z q11EdgeS000G007082E2LogK) = N3.frac (4131916638652993592226483400677206749840561) (3125206823126357966721842449260051753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (3125206823126357966721842449260051753125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1453692714218 : Int)-1) * 3125206823126357966721842449260051753125000 < (4131916638652993592226483400677206749840561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48226406421832010947877987919191900897335 rfl
  have hInt26 : (4131916638652993592226483400677206749840561 : Int) * 1099511627776 ≤ (1453692714218 : Int) * 3125206823126357966721842449260051753125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3076980416704525955773964461340859852227664 rfl
  have hBridge27 : (rup (q11EdgeS000G007082E2LogArgument / pow2z q11EdgeS000G007082E2LogK)) = N3.frac (1453692714218) 1099511627776 := root129_rup_cert (1453692714218 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS000G007082E2LogUp = N3.frac (726846357109) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1453692714218 : Int) * 549755813888 = (726846357109 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS000G007082E2LogArgument / pow2z q11EdgeS000G007082E2LogK)) = q11EdgeS000G007082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS000G007082E2LogY_exact : logCoordinate q11EdgeS000G007082E2LogDown = q11EdgeS000G007082E2LogY := by
  have hBridge1 : q11EdgeS000G007082E2LogDown = N3.frac (1453692714217) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1453692714217 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (354181086441 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G007082E2LogDown - (1 : Rat)) = N3.frac (354181086441) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1453692714217 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2553204341993 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G007082E2LogDown + (1 : Rat)) = N3.frac (2553204341993) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2553204341993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2553204341993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (354181086441 : Int) * 1099511627776 * (2553204341993 : Int) = (354181086441 : Int) * 1099511627776 * (2553204341993 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G007082E2LogDown - (1 : Rat)) / (q11EdgeS000G007082E2LogDown + (1 : Rat))) = N3.frac (354181086441) (2553204341993) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G007082E2LogDown = ((q11EdgeS000G007082E2LogDown - (1 : Rat)) / (q11EdgeS000G007082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G007082E2LogDown = N3.frac (354181086441) (2553204341993) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G007082E2LogY = N3.frac (354181086441) (2553204341993) := rfl
  have hInt23 : (2553204341993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2553204341993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (354181086441 : Int) * 2553204341993 = (354181086441 : Int) * 2553204341993 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G007082E2LogDown = q11EdgeS000G007082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G007082E2LogH0 : Rat := ((651669947450082011527513175321954213803349024549295796357919392348701713175728316256061416376408019291625797825998978135843284 : Rat) / 647468184407373141298878796444710018775190073104046899796518240689811014718463284551415931404459507156596052903348752559438695)
def q11EdgeS000G007082E2LogH1 : Rat := ((100485195078762762891451322472094488082621645612008687671978275582888998667801635122214894954280616407 : Rat) / 297967254122041916423988823695840177023200032959675324465416349826189454684536592351592315199979272165)
def q11EdgeS000G007082E2LogH2 : Rat := ((3089757966335865008386918913535705946870250982286891873893133386190297276064 : Rat) / 15236181426392546474492723954481838121562671939649592973349805837241228450695)
def q11EdgeS000G007082E2LogH3 : Rat := ((474556285204739041602120107833359757654253208636695 : Rat) / 3272148631218541219201457192860493108661751525936877)
def q11EdgeS000G007082E2LogH4 : Rat := ((72836374709623733161750868 : Rat) / 645366388785218902217992851)
def q11EdgeS000G007082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G007082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G007082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G007082E2LogP1 : Rat := ((125444241992527114046481 : Rat) / 6518852411971908103212049)
def q11EdgeS000G007082E2LogP2 : Rat := ((15736257849079702972072567649278301573828483361 : Rat) / 42495436769071963885733210296889520891711058778401)
def q11EdgeS000G007082E2LogP3 : Rat := ((1974022937676758476675449593616352580050881420201521257743471889102641 : Rat) / 277021480479864481354413162808760693119321307993628963151814651586204153649)
def q11EdgeS000G007082E2LogP4 : Rat := ((247629811092722559840737493500835505151737383183418894645177415483482187352827638385453856321 : Rat) / 1805862146194193432872659537550546527413333533088941360396462726219330028391130862736923122424116801)
def q11EdgeS000G007082E2LogP5 : Rat := ((31063733947279263898533585723275064169546625817168519155732038658663558879297243833882775663207814415247068289656401 : Rat) / 11772148807406784387252341753540182159548910420073579996300331648905654813062968810025744207353809221029019143697250046535249)
def q11EdgeS000G007082E2LogP6 : Rat := ((3896766558473979480991036040924092594236613456114177123001625072818955044069607446464663526910957838545320628485448082565323717328233174881 : Rat) / 76740900647255937878733798251067626334678005157777746705124621209857418305463534543209768431333141077468681749115363515337631319581932753340400015201)
theorem q11EdgeS000G007082E2LogH6_exact : hsum (q11EdgeS000G007082E2LogY ^ 2) 6 0 = q11EdgeS000G007082E2LogH6 := by
  have hBridge1 : q11EdgeS000G007082E2LogY = N3.frac (354181086441) (2553204341993) := rfl
  have hInt2 : (2553204341993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2553204341993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6518852411971908103212049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (354181086441 : Int) * (354181086441 : Int) * (6518852411971908103212049 : Int) = (125444241992527114046481 : Int) * 2553204341993 * 2553204341993 := rfl
  have hBridge6 : (q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogY) = N3.frac (125444241992527114046481) (6518852411971908103212049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082E2LogY ^ 2) = (q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogY) := pow_two q11EdgeS000G007082E2LogY
  have hBridge8 : (q11EdgeS000G007082E2LogY ^ 2) = N3.frac (125444241992527114046481) (6518852411971908103212049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G007082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G007082E2LogH5_exact : hsum (q11EdgeS000G007082E2LogY ^ 2) 5 1 = q11EdgeS000G007082E2LogH5 := by
  have hBridge1 : q11EdgeS000G007082E2LogY = N3.frac (354181086441) (2553204341993) := rfl
  have hInt2 : (2553204341993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2553204341993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6518852411971908103212049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (354181086441 : Int) * (354181086441 : Int) * (6518852411971908103212049 : Int) = (125444241992527114046481 : Int) * 2553204341993 * 2553204341993 := rfl
  have hBridge6 : (q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogY) = N3.frac (125444241992527114046481) (6518852411971908103212049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082E2LogY ^ 2) = (q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogY) := pow_two q11EdgeS000G007082E2LogY
  have hBridge8 : (q11EdgeS000G007082E2LogY ^ 2) = N3.frac (125444241992527114046481) (6518852411971908103212049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6518852411971908103212049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125444241992527114046481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6518852411971908103212049 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G007082E2LogY ^ 2) * q11EdgeS000G007082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G007082E2LogY ^ 2) * q11EdgeS000G007082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G007082E2LogY ^ 2) * q11EdgeS000G007082E2LogH6)) = q11EdgeS000G007082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082E2LogY ^ 2) 5 0 q11EdgeS000G007082E2LogH6 q11EdgeS000G007082E2LogH5 q11EdgeS000G007082E2LogH6_exact hBridge32
theorem q11EdgeS000G007082E2LogH4_exact : hsum (q11EdgeS000G007082E2LogY ^ 2) 4 2 = q11EdgeS000G007082E2LogH4 := by
  have hBridge1 : q11EdgeS000G007082E2LogY = N3.frac (354181086441) (2553204341993) := rfl
  have hInt2 : (2553204341993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2553204341993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6518852411971908103212049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (354181086441 : Int) * (354181086441 : Int) * (6518852411971908103212049 : Int) = (125444241992527114046481 : Int) * 2553204341993 * 2553204341993 := rfl
  have hBridge6 : (q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogY) = N3.frac (125444241992527114046481) (6518852411971908103212049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082E2LogY ^ 2) = (q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogY) := pow_two q11EdgeS000G007082E2LogY
  have hBridge8 : (q11EdgeS000G007082E2LogY ^ 2) = N3.frac (125444241992527114046481) (6518852411971908103212049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082E2LogH4 = N3.frac (72836374709623733161750868) (645366388785218902217992851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6518852411971908103212049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71707376531690989135332539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125444241992527114046481 : Int) * (1 : Int) * (71707376531690989135332539 : Int) = (125444241992527114046481 : Int) * 6518852411971908103212049 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G007082E2LogY ^ 2) * q11EdgeS000G007082E2LogH5) = N3.frac (125444241992527114046481) (71707376531690989135332539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71707376531690989135332539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (645366388785218902217992851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71707376531690989135332539 + (125444241992527114046481 : Int) * 9) * (645366388785218902217992851 : Int) = (72836374709623733161750868 : Int) * 9 * 71707376531690989135332539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G007082E2LogY ^ 2) * q11EdgeS000G007082E2LogH5)) = N3.frac (72836374709623733161750868) (645366388785218902217992851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (645366388785218902217992851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (645366388785218902217992851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72836374709623733161750868 : Int) * 645366388785218902217992851 = (72836374709623733161750868 : Int) * 645366388785218902217992851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G007082E2LogY ^ 2) * q11EdgeS000G007082E2LogH5)) = q11EdgeS000G007082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082E2LogY ^ 2) 4 1 q11EdgeS000G007082E2LogH5 q11EdgeS000G007082E2LogH4 q11EdgeS000G007082E2LogH5_exact hBridge32
theorem q11EdgeS000G007082E2LogH3_exact : hsum (q11EdgeS000G007082E2LogY ^ 2) 3 3 = q11EdgeS000G007082E2LogH3 := by
  have hBridge1 : q11EdgeS000G007082E2LogY = N3.frac (354181086441) (2553204341993) := rfl
  have hInt2 : (2553204341993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2553204341993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6518852411971908103212049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (354181086441 : Int) * (354181086441 : Int) * (6518852411971908103212049 : Int) = (125444241992527114046481 : Int) * 2553204341993 * 2553204341993 := rfl
  have hBridge6 : (q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogY) = N3.frac (125444241992527114046481) (6518852411971908103212049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082E2LogY ^ 2) = (q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogY) := pow_two q11EdgeS000G007082E2LogY
  have hBridge8 : (q11EdgeS000G007082E2LogY ^ 2) = N3.frac (125444241992527114046481) (6518852411971908103212049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082E2LogH3 = N3.frac (474556285204739041602120107833359757654253208636695) (3272148631218541219201457192860493108661751525936877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082E2LogH4 = N3.frac (72836374709623733161750868) (645366388785218902217992851) := rfl
  have hInt19 : (6518852411971908103212049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (645366388785218902217992851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (467449804459791602743065313265784729808821646562411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125444241992527114046481 : Int) * (72836374709623733161750868 : Int) * (467449804459791602743065313265784729808821646562411 : Int) = (1015211534992491265579256366796432549347366010612 : Int) * 6518852411971908103212049 * 645366388785218902217992851 := rfl
  have hBridge23 : ((q11EdgeS000G007082E2LogY ^ 2) * q11EdgeS000G007082E2LogH4) = N3.frac (1015211534992491265579256366796432549347366010612) (467449804459791602743065313265784729808821646562411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (467449804459791602743065313265784729808821646562411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3272148631218541219201457192860493108661751525936877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 467449804459791602743065313265784729808821646562411 + (1015211534992491265579256366796432549347366010612 : Int) * 7) * (3272148631218541219201457192860493108661751525936877 : Int) = (474556285204739041602120107833359757654253208636695 : Int) * 7 * 467449804459791602743065313265784729808821646562411 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G007082E2LogY ^ 2) * q11EdgeS000G007082E2LogH4)) = N3.frac (474556285204739041602120107833359757654253208636695) (3272148631218541219201457192860493108661751525936877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3272148631218541219201457192860493108661751525936877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3272148631218541219201457192860493108661751525936877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (474556285204739041602120107833359757654253208636695 : Int) * 3272148631218541219201457192860493108661751525936877 = (474556285204739041602120107833359757654253208636695 : Int) * 3272148631218541219201457192860493108661751525936877 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G007082E2LogY ^ 2) * q11EdgeS000G007082E2LogH4)) = q11EdgeS000G007082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082E2LogY ^ 2) 3 2 q11EdgeS000G007082E2LogH4 q11EdgeS000G007082E2LogH3 q11EdgeS000G007082E2LogH4_exact hBridge32
theorem q11EdgeS000G007082E2LogH2_exact : hsum (q11EdgeS000G007082E2LogY ^ 2) 2 4 = q11EdgeS000G007082E2LogH2 := by
  have hBridge1 : q11EdgeS000G007082E2LogY = N3.frac (354181086441) (2553204341993) := rfl
  have hInt2 : (2553204341993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2553204341993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6518852411971908103212049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (354181086441 : Int) * (354181086441 : Int) * (6518852411971908103212049 : Int) = (125444241992527114046481 : Int) * 2553204341993 * 2553204341993 := rfl
  have hBridge6 : (q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogY) = N3.frac (125444241992527114046481) (6518852411971908103212049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082E2LogY ^ 2) = (q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogY) := pow_two q11EdgeS000G007082E2LogY
  have hBridge8 : (q11EdgeS000G007082E2LogY ^ 2) = N3.frac (125444241992527114046481) (6518852411971908103212049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082E2LogH2 = N3.frac (3089757966335865008386918913535705946870250982286891873893133386190297276064) (15236181426392546474492723954481838121562671939649592973349805837241228450695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082E2LogH3 = N3.frac (474556285204739041602120107833359757654253208636695) (3272148631218541219201457192860493108661751525936877) := rfl
  have hInt19 : (6518852411971908103212049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3272148631218541219201457192860493108661751525936877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3047236285278509294898544790896367624312534387929918594669961167448245690139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125444241992527114046481 : Int) * (474556285204739041602120107833359757654253208636695 : Int) * (3047236285278509294898544790896367624312534387929918594669961167448245690139 : Int) = (8504336211471142697674824527867664511543318871394655844634443748410317185 : Int) * 6518852411971908103212049 * 3272148631218541219201457192860493108661751525936877 := rfl
  have hBridge23 : ((q11EdgeS000G007082E2LogY ^ 2) * q11EdgeS000G007082E2LogH3) = N3.frac (8504336211471142697674824527867664511543318871394655844634443748410317185) (3047236285278509294898544790896367624312534387929918594669961167448245690139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3047236285278509294898544790896367624312534387929918594669961167448245690139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15236181426392546474492723954481838121562671939649592973349805837241228450695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3047236285278509294898544790896367624312534387929918594669961167448245690139 + (8504336211471142697674824527867664511543318871394655844634443748410317185 : Int) * 5) * (15236181426392546474492723954481838121562671939649592973349805837241228450695 : Int) = (3089757966335865008386918913535705946870250982286891873893133386190297276064 : Int) * 5 * 3047236285278509294898544790896367624312534387929918594669961167448245690139 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G007082E2LogY ^ 2) * q11EdgeS000G007082E2LogH3)) = N3.frac (3089757966335865008386918913535705946870250982286891873893133386190297276064) (15236181426392546474492723954481838121562671939649592973349805837241228450695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15236181426392546474492723954481838121562671939649592973349805837241228450695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15236181426392546474492723954481838121562671939649592973349805837241228450695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3089757966335865008386918913535705946870250982286891873893133386190297276064 : Int) * 15236181426392546474492723954481838121562671939649592973349805837241228450695 = (3089757966335865008386918913535705946870250982286891873893133386190297276064 : Int) * 15236181426392546474492723954481838121562671939649592973349805837241228450695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G007082E2LogY ^ 2) * q11EdgeS000G007082E2LogH3)) = q11EdgeS000G007082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082E2LogY ^ 2) 2 3 q11EdgeS000G007082E2LogH3 q11EdgeS000G007082E2LogH2 q11EdgeS000G007082E2LogH3_exact hBridge32
theorem q11EdgeS000G007082E2LogH1_exact : hsum (q11EdgeS000G007082E2LogY ^ 2) 1 5 = q11EdgeS000G007082E2LogH1 := by
  have hBridge1 : q11EdgeS000G007082E2LogY = N3.frac (354181086441) (2553204341993) := rfl
  have hInt2 : (2553204341993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2553204341993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6518852411971908103212049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (354181086441 : Int) * (354181086441 : Int) * (6518852411971908103212049 : Int) = (125444241992527114046481 : Int) * 2553204341993 * 2553204341993 := rfl
  have hBridge6 : (q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogY) = N3.frac (125444241992527114046481) (6518852411971908103212049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082E2LogY ^ 2) = (q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogY) := pow_two q11EdgeS000G007082E2LogY
  have hBridge8 : (q11EdgeS000G007082E2LogY ^ 2) = N3.frac (125444241992527114046481) (6518852411971908103212049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082E2LogH1 = N3.frac (100485195078762762891451322472094488082621645612008687671978275582888998667801635122214894954280616407) (297967254122041916423988823695840177023200032959675324465416349826189454684536592351592315199979272165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082E2LogH2 = N3.frac (3089757966335865008386918913535705946870250982286891873893133386190297276064) (15236181426392546474492723954481838121562671939649592973349805837241228450695) := rfl
  have hInt19 : (6518852411971908103212049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15236181426392546474492723954481838121562671939649592973349805837241228450695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (99322418040680638807996274565280059007733344319891774821805449942063151561512197450530771733326424055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125444241992527114046481 : Int) * (3089757966335865008386918913535705946870250982286891873893133386190297276064 : Int) * (99322418040680638807996274565280059007733344319891774821805449942063151561512197450530771733326424055 : Int) = (387592346027374694485015968938143024962767097372304283390941880275282368763145890561374406984730784 : Int) * 6518852411971908103212049 * 15236181426392546474492723954481838121562671939649592973349805837241228450695 := rfl
  have hBridge23 : ((q11EdgeS000G007082E2LogY ^ 2) * q11EdgeS000G007082E2LogH2) = N3.frac (387592346027374694485015968938143024962767097372304283390941880275282368763145890561374406984730784) (99322418040680638807996274565280059007733344319891774821805449942063151561512197450530771733326424055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (99322418040680638807996274565280059007733344319891774821805449942063151561512197450530771733326424055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (297967254122041916423988823695840177023200032959675324465416349826189454684536592351592315199979272165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 99322418040680638807996274565280059007733344319891774821805449942063151561512197450530771733326424055 + (387592346027374694485015968938143024962767097372304283390941880275282368763145890561374406984730784 : Int) * 3) * (297967254122041916423988823695840177023200032959675324465416349826189454684536592351592315199979272165 : Int) = (100485195078762762891451322472094488082621645612008687671978275582888998667801635122214894954280616407 : Int) * 3 * 99322418040680638807996274565280059007733344319891774821805449942063151561512197450530771733326424055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G007082E2LogY ^ 2) * q11EdgeS000G007082E2LogH2)) = N3.frac (100485195078762762891451322472094488082621645612008687671978275582888998667801635122214894954280616407) (297967254122041916423988823695840177023200032959675324465416349826189454684536592351592315199979272165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (297967254122041916423988823695840177023200032959675324465416349826189454684536592351592315199979272165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (297967254122041916423988823695840177023200032959675324465416349826189454684536592351592315199979272165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100485195078762762891451322472094488082621645612008687671978275582888998667801635122214894954280616407 : Int) * 297967254122041916423988823695840177023200032959675324465416349826189454684536592351592315199979272165 = (100485195078762762891451322472094488082621645612008687671978275582888998667801635122214894954280616407 : Int) * 297967254122041916423988823695840177023200032959675324465416349826189454684536592351592315199979272165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G007082E2LogY ^ 2) * q11EdgeS000G007082E2LogH2)) = q11EdgeS000G007082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082E2LogY ^ 2) 1 4 q11EdgeS000G007082E2LogH2 q11EdgeS000G007082E2LogH1 q11EdgeS000G007082E2LogH2_exact hBridge32
theorem q11EdgeS000G007082E2LogH0_exact : hsum (q11EdgeS000G007082E2LogY ^ 2) 0 6 = q11EdgeS000G007082E2LogH0 := by
  have hBridge1 : q11EdgeS000G007082E2LogY = N3.frac (354181086441) (2553204341993) := rfl
  have hInt2 : (2553204341993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2553204341993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6518852411971908103212049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (354181086441 : Int) * (354181086441 : Int) * (6518852411971908103212049 : Int) = (125444241992527114046481 : Int) * 2553204341993 * 2553204341993 := rfl
  have hBridge6 : (q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogY) = N3.frac (125444241992527114046481) (6518852411971908103212049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082E2LogY ^ 2) = (q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogY) := pow_two q11EdgeS000G007082E2LogY
  have hBridge8 : (q11EdgeS000G007082E2LogY ^ 2) = N3.frac (125444241992527114046481) (6518852411971908103212049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082E2LogH0 = N3.frac (651669947450082011527513175321954213803349024549295796357919392348701713175728316256061416376408019291625797825998978135843284) (647468184407373141298878796444710018775190073104046899796518240689811014718463284551415931404459507156596052903348752559438695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082E2LogH1 = N3.frac (100485195078762762891451322472094488082621645612008687671978275582888998667801635122214894954280616407) (297967254122041916423988823695840177023200032959675324465416349826189454684536592351592315199979272165) := rfl
  have hInt19 : (6518852411971908103212049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (297967254122041916423988823695840177023200032959675324465416349826189454684536592351592315199979272165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (647468184407373141298878796444710018775190073104046899796518240689811014718463284551415931404459507156596052903348752559438695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125444241992527114046481 : Int) * (100485195078762762891451322472094488082621645612008687671978275582888998667801635122214894954280616407 : Int) * (647468184407373141298878796444710018775190073104046899796518240689811014718463284551415931404459507156596052903348752559438695 : Int) = (4201763042708870228634378877244195028158951445248896561401151658890698457265031704645484971948512135029744922650225576404589 : Int) * 6518852411971908103212049 * 297967254122041916423988823695840177023200032959675324465416349826189454684536592351592315199979272165 := rfl
  have hBridge23 : ((q11EdgeS000G007082E2LogY ^ 2) * q11EdgeS000G007082E2LogH1) = N3.frac (4201763042708870228634378877244195028158951445248896561401151658890698457265031704645484971948512135029744922650225576404589) (647468184407373141298878796444710018775190073104046899796518240689811014718463284551415931404459507156596052903348752559438695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (647468184407373141298878796444710018775190073104046899796518240689811014718463284551415931404459507156596052903348752559438695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (647468184407373141298878796444710018775190073104046899796518240689811014718463284551415931404459507156596052903348752559438695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 647468184407373141298878796444710018775190073104046899796518240689811014718463284551415931404459507156596052903348752559438695 + (4201763042708870228634378877244195028158951445248896561401151658890698457265031704645484971948512135029744922650225576404589 : Int) * 1) * (647468184407373141298878796444710018775190073104046899796518240689811014718463284551415931404459507156596052903348752559438695 : Int) = (651669947450082011527513175321954213803349024549295796357919392348701713175728316256061416376408019291625797825998978135843284 : Int) * 1 * 647468184407373141298878796444710018775190073104046899796518240689811014718463284551415931404459507156596052903348752559438695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G007082E2LogY ^ 2) * q11EdgeS000G007082E2LogH1)) = N3.frac (651669947450082011527513175321954213803349024549295796357919392348701713175728316256061416376408019291625797825998978135843284) (647468184407373141298878796444710018775190073104046899796518240689811014718463284551415931404459507156596052903348752559438695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (647468184407373141298878796444710018775190073104046899796518240689811014718463284551415931404459507156596052903348752559438695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (647468184407373141298878796444710018775190073104046899796518240689811014718463284551415931404459507156596052903348752559438695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (651669947450082011527513175321954213803349024549295796357919392348701713175728316256061416376408019291625797825998978135843284 : Int) * 647468184407373141298878796444710018775190073104046899796518240689811014718463284551415931404459507156596052903348752559438695 = (651669947450082011527513175321954213803349024549295796357919392348701713175728316256061416376408019291625797825998978135843284 : Int) * 647468184407373141298878796444710018775190073104046899796518240689811014718463284551415931404459507156596052903348752559438695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G007082E2LogY ^ 2) * q11EdgeS000G007082E2LogH1)) = q11EdgeS000G007082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082E2LogY ^ 2) 0 5 q11EdgeS000G007082E2LogH1 q11EdgeS000G007082E2LogH0 q11EdgeS000G007082E2LogH1_exact hBridge32
theorem q11EdgeS000G007082E2LogP0_exact : (q11EdgeS000G007082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G007082E2LogP0 := by
  have hBridge1 : q11EdgeS000G007082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G007082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G007082E2LogP1_exact : (q11EdgeS000G007082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G007082E2LogP1 := by
  have hBridge1 : q11EdgeS000G007082E2LogP1 = N3.frac (125444241992527114046481) (6518852411971908103212049) := rfl
  have hBridge2 : q11EdgeS000G007082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G007082E2LogY = N3.frac (354181086441) (2553204341993) := rfl
  have hInt4 : (2553204341993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2553204341993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6518852411971908103212049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (354181086441 : Int) * (354181086441 : Int) * (6518852411971908103212049 : Int) = (125444241992527114046481 : Int) * 2553204341993 * 2553204341993 := rfl
  have hBridge8 : (q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogY) = N3.frac (125444241992527114046481) (6518852411971908103212049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082E2LogY ^ 2) = (q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogY) := pow_two q11EdgeS000G007082E2LogY
  have hBridge10 : (q11EdgeS000G007082E2LogY ^ 2) = N3.frac (125444241992527114046481) (6518852411971908103212049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6518852411971908103212049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6518852411971908103212049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (125444241992527114046481 : Int) * (6518852411971908103212049 : Int) = (125444241992527114046481 : Int) * 1 * 6518852411971908103212049 := rfl
  have hBridge15 : (q11EdgeS000G007082E2LogP0 * (q11EdgeS000G007082E2LogY ^ 2)) = N3.frac (125444241992527114046481) (6518852411971908103212049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6518852411971908103212049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6518852411971908103212049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (125444241992527114046481 : Int) * 6518852411971908103212049 = (125444241992527114046481 : Int) * 6518852411971908103212049 := rfl
  have hBridge19 : (q11EdgeS000G007082E2LogP0 * (q11EdgeS000G007082E2LogY ^ 2)) = q11EdgeS000G007082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082E2LogY ^ 2) 0 q11EdgeS000G007082E2LogP0 q11EdgeS000G007082E2LogP1 q11EdgeS000G007082E2LogP0_exact hBridge19
theorem q11EdgeS000G007082E2LogP2_exact : (q11EdgeS000G007082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G007082E2LogP2 := by
  have hBridge1 : q11EdgeS000G007082E2LogP2 = N3.frac (15736257849079702972072567649278301573828483361) (42495436769071963885733210296889520891711058778401) := rfl
  have hBridge2 : q11EdgeS000G007082E2LogP1 = N3.frac (125444241992527114046481) (6518852411971908103212049) := rfl
  have hBridge3 : q11EdgeS000G007082E2LogY = N3.frac (354181086441) (2553204341993) := rfl
  have hInt4 : (2553204341993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2553204341993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6518852411971908103212049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (354181086441 : Int) * (354181086441 : Int) * (6518852411971908103212049 : Int) = (125444241992527114046481 : Int) * 2553204341993 * 2553204341993 := rfl
  have hBridge8 : (q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogY) = N3.frac (125444241992527114046481) (6518852411971908103212049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082E2LogY ^ 2) = (q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogY) := pow_two q11EdgeS000G007082E2LogY
  have hBridge10 : (q11EdgeS000G007082E2LogY ^ 2) = N3.frac (125444241992527114046481) (6518852411971908103212049) := hBridge9.trans hBridge8
  have hInt11 : (6518852411971908103212049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6518852411971908103212049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42495436769071963885733210296889520891711058778401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (125444241992527114046481 : Int) * (125444241992527114046481 : Int) * (42495436769071963885733210296889520891711058778401 : Int) = (15736257849079702972072567649278301573828483361 : Int) * 6518852411971908103212049 * 6518852411971908103212049 := rfl
  have hBridge15 : (q11EdgeS000G007082E2LogP1 * (q11EdgeS000G007082E2LogY ^ 2)) = N3.frac (15736257849079702972072567649278301573828483361) (42495436769071963885733210296889520891711058778401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42495436769071963885733210296889520891711058778401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42495436769071963885733210296889520891711058778401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15736257849079702972072567649278301573828483361 : Int) * 42495436769071963885733210296889520891711058778401 = (15736257849079702972072567649278301573828483361 : Int) * 42495436769071963885733210296889520891711058778401 := rfl
  have hBridge19 : (q11EdgeS000G007082E2LogP1 * (q11EdgeS000G007082E2LogY ^ 2)) = q11EdgeS000G007082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082E2LogY ^ 2) 1 q11EdgeS000G007082E2LogP1 q11EdgeS000G007082E2LogP2 q11EdgeS000G007082E2LogP1_exact hBridge19
theorem q11EdgeS000G007082E2LogP3_exact : (q11EdgeS000G007082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G007082E2LogP3 := by
  have hBridge1 : q11EdgeS000G007082E2LogP3 = N3.frac (1974022937676758476675449593616352580050881420201521257743471889102641) (277021480479864481354413162808760693119321307993628963151814651586204153649) := rfl
  have hBridge2 : q11EdgeS000G007082E2LogP2 = N3.frac (15736257849079702972072567649278301573828483361) (42495436769071963885733210296889520891711058778401) := rfl
  have hBridge3 : q11EdgeS000G007082E2LogY = N3.frac (354181086441) (2553204341993) := rfl
  have hInt4 : (2553204341993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2553204341993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6518852411971908103212049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (354181086441 : Int) * (354181086441 : Int) * (6518852411971908103212049 : Int) = (125444241992527114046481 : Int) * 2553204341993 * 2553204341993 := rfl
  have hBridge8 : (q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogY) = N3.frac (125444241992527114046481) (6518852411971908103212049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082E2LogY ^ 2) = (q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogY) := pow_two q11EdgeS000G007082E2LogY
  have hBridge10 : (q11EdgeS000G007082E2LogY ^ 2) = N3.frac (125444241992527114046481) (6518852411971908103212049) := hBridge9.trans hBridge8
  have hInt11 : (42495436769071963885733210296889520891711058778401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6518852411971908103212049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (277021480479864481354413162808760693119321307993628963151814651586204153649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15736257849079702972072567649278301573828483361 : Int) * (125444241992527114046481 : Int) * (277021480479864481354413162808760693119321307993628963151814651586204153649 : Int) = (1974022937676758476675449593616352580050881420201521257743471889102641 : Int) * 42495436769071963885733210296889520891711058778401 * 6518852411971908103212049 := rfl
  have hBridge15 : (q11EdgeS000G007082E2LogP2 * (q11EdgeS000G007082E2LogY ^ 2)) = N3.frac (1974022937676758476675449593616352580050881420201521257743471889102641) (277021480479864481354413162808760693119321307993628963151814651586204153649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (277021480479864481354413162808760693119321307993628963151814651586204153649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (277021480479864481354413162808760693119321307993628963151814651586204153649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1974022937676758476675449593616352580050881420201521257743471889102641 : Int) * 277021480479864481354413162808760693119321307993628963151814651586204153649 = (1974022937676758476675449593616352580050881420201521257743471889102641 : Int) * 277021480479864481354413162808760693119321307993628963151814651586204153649 := rfl
  have hBridge19 : (q11EdgeS000G007082E2LogP2 * (q11EdgeS000G007082E2LogY ^ 2)) = q11EdgeS000G007082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082E2LogY ^ 2) 2 q11EdgeS000G007082E2LogP2 q11EdgeS000G007082E2LogP3 q11EdgeS000G007082E2LogP2_exact hBridge19
theorem q11EdgeS000G007082E2LogP4_exact : (q11EdgeS000G007082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G007082E2LogP4 := by
  have hBridge1 : q11EdgeS000G007082E2LogP4 = N3.frac (247629811092722559840737493500835505151737383183418894645177415483482187352827638385453856321) (1805862146194193432872659537550546527413333533088941360396462726219330028391130862736923122424116801) := rfl
  have hBridge2 : q11EdgeS000G007082E2LogP3 = N3.frac (1974022937676758476675449593616352580050881420201521257743471889102641) (277021480479864481354413162808760693119321307993628963151814651586204153649) := rfl
  have hBridge3 : q11EdgeS000G007082E2LogY = N3.frac (354181086441) (2553204341993) := rfl
  have hInt4 : (2553204341993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2553204341993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6518852411971908103212049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (354181086441 : Int) * (354181086441 : Int) * (6518852411971908103212049 : Int) = (125444241992527114046481 : Int) * 2553204341993 * 2553204341993 := rfl
  have hBridge8 : (q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogY) = N3.frac (125444241992527114046481) (6518852411971908103212049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082E2LogY ^ 2) = (q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogY) := pow_two q11EdgeS000G007082E2LogY
  have hBridge10 : (q11EdgeS000G007082E2LogY ^ 2) = N3.frac (125444241992527114046481) (6518852411971908103212049) := hBridge9.trans hBridge8
  have hInt11 : (277021480479864481354413162808760693119321307993628963151814651586204153649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6518852411971908103212049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1805862146194193432872659537550546527413333533088941360396462726219330028391130862736923122424116801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1974022937676758476675449593616352580050881420201521257743471889102641 : Int) * (125444241992527114046481 : Int) * (1805862146194193432872659537550546527413333533088941360396462726219330028391130862736923122424116801 : Int) = (247629811092722559840737493500835505151737383183418894645177415483482187352827638385453856321 : Int) * 277021480479864481354413162808760693119321307993628963151814651586204153649 * 6518852411971908103212049 := rfl
  have hBridge15 : (q11EdgeS000G007082E2LogP3 * (q11EdgeS000G007082E2LogY ^ 2)) = N3.frac (247629811092722559840737493500835505151737383183418894645177415483482187352827638385453856321) (1805862146194193432872659537550546527413333533088941360396462726219330028391130862736923122424116801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1805862146194193432872659537550546527413333533088941360396462726219330028391130862736923122424116801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1805862146194193432872659537550546527413333533088941360396462726219330028391130862736923122424116801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (247629811092722559840737493500835505151737383183418894645177415483482187352827638385453856321 : Int) * 1805862146194193432872659537550546527413333533088941360396462726219330028391130862736923122424116801 = (247629811092722559840737493500835505151737383183418894645177415483482187352827638385453856321 : Int) * 1805862146194193432872659537550546527413333533088941360396462726219330028391130862736923122424116801 := rfl
  have hBridge19 : (q11EdgeS000G007082E2LogP3 * (q11EdgeS000G007082E2LogY ^ 2)) = q11EdgeS000G007082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082E2LogY ^ 2) 3 q11EdgeS000G007082E2LogP3 q11EdgeS000G007082E2LogP4 q11EdgeS000G007082E2LogP3_exact hBridge19
theorem q11EdgeS000G007082E2LogP5_exact : (q11EdgeS000G007082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G007082E2LogP5 := by
  have hBridge1 : q11EdgeS000G007082E2LogP5 = N3.frac (31063733947279263898533585723275064169546625817168519155732038658663558879297243833882775663207814415247068289656401) (11772148807406784387252341753540182159548910420073579996300331648905654813062968810025744207353809221029019143697250046535249) := rfl
  have hBridge2 : q11EdgeS000G007082E2LogP4 = N3.frac (247629811092722559840737493500835505151737383183418894645177415483482187352827638385453856321) (1805862146194193432872659537550546527413333533088941360396462726219330028391130862736923122424116801) := rfl
  have hBridge3 : q11EdgeS000G007082E2LogY = N3.frac (354181086441) (2553204341993) := rfl
  have hInt4 : (2553204341993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2553204341993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6518852411971908103212049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (354181086441 : Int) * (354181086441 : Int) * (6518852411971908103212049 : Int) = (125444241992527114046481 : Int) * 2553204341993 * 2553204341993 := rfl
  have hBridge8 : (q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogY) = N3.frac (125444241992527114046481) (6518852411971908103212049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082E2LogY ^ 2) = (q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogY) := pow_two q11EdgeS000G007082E2LogY
  have hBridge10 : (q11EdgeS000G007082E2LogY ^ 2) = N3.frac (125444241992527114046481) (6518852411971908103212049) := hBridge9.trans hBridge8
  have hInt11 : (1805862146194193432872659537550546527413333533088941360396462726219330028391130862736923122424116801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6518852411971908103212049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11772148807406784387252341753540182159548910420073579996300331648905654813062968810025744207353809221029019143697250046535249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (247629811092722559840737493500835505151737383183418894645177415483482187352827638385453856321 : Int) * (125444241992527114046481 : Int) * (11772148807406784387252341753540182159548910420073579996300331648905654813062968810025744207353809221029019143697250046535249 : Int) = (31063733947279263898533585723275064169546625817168519155732038658663558879297243833882775663207814415247068289656401 : Int) * 1805862146194193432872659537550546527413333533088941360396462726219330028391130862736923122424116801 * 6518852411971908103212049 := rfl
  have hBridge15 : (q11EdgeS000G007082E2LogP4 * (q11EdgeS000G007082E2LogY ^ 2)) = N3.frac (31063733947279263898533585723275064169546625817168519155732038658663558879297243833882775663207814415247068289656401) (11772148807406784387252341753540182159548910420073579996300331648905654813062968810025744207353809221029019143697250046535249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11772148807406784387252341753540182159548910420073579996300331648905654813062968810025744207353809221029019143697250046535249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11772148807406784387252341753540182159548910420073579996300331648905654813062968810025744207353809221029019143697250046535249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31063733947279263898533585723275064169546625817168519155732038658663558879297243833882775663207814415247068289656401 : Int) * 11772148807406784387252341753540182159548910420073579996300331648905654813062968810025744207353809221029019143697250046535249 = (31063733947279263898533585723275064169546625817168519155732038658663558879297243833882775663207814415247068289656401 : Int) * 11772148807406784387252341753540182159548910420073579996300331648905654813062968810025744207353809221029019143697250046535249 := rfl
  have hBridge19 : (q11EdgeS000G007082E2LogP4 * (q11EdgeS000G007082E2LogY ^ 2)) = q11EdgeS000G007082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082E2LogY ^ 2) 4 q11EdgeS000G007082E2LogP4 q11EdgeS000G007082E2LogP5 q11EdgeS000G007082E2LogP4_exact hBridge19
theorem q11EdgeS000G007082E2LogP6_exact : (q11EdgeS000G007082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G007082E2LogP6 := by
  have hBridge1 : q11EdgeS000G007082E2LogP6 = N3.frac (3896766558473979480991036040924092594236613456114177123001625072818955044069607446464663526910957838545320628485448082565323717328233174881) (76740900647255937878733798251067626334678005157777746705124621209857418305463534543209768431333141077468681749115363515337631319581932753340400015201) := rfl
  have hBridge2 : q11EdgeS000G007082E2LogP5 = N3.frac (31063733947279263898533585723275064169546625817168519155732038658663558879297243833882775663207814415247068289656401) (11772148807406784387252341753540182159548910420073579996300331648905654813062968810025744207353809221029019143697250046535249) := rfl
  have hBridge3 : q11EdgeS000G007082E2LogY = N3.frac (354181086441) (2553204341993) := rfl
  have hInt4 : (2553204341993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2553204341993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6518852411971908103212049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (354181086441 : Int) * (354181086441 : Int) * (6518852411971908103212049 : Int) = (125444241992527114046481 : Int) * 2553204341993 * 2553204341993 := rfl
  have hBridge8 : (q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogY) = N3.frac (125444241992527114046481) (6518852411971908103212049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082E2LogY ^ 2) = (q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogY) := pow_two q11EdgeS000G007082E2LogY
  have hBridge10 : (q11EdgeS000G007082E2LogY ^ 2) = N3.frac (125444241992527114046481) (6518852411971908103212049) := hBridge9.trans hBridge8
  have hInt11 : (11772148807406784387252341753540182159548910420073579996300331648905654813062968810025744207353809221029019143697250046535249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6518852411971908103212049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (76740900647255937878733798251067626334678005157777746705124621209857418305463534543209768431333141077468681749115363515337631319581932753340400015201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31063733947279263898533585723275064169546625817168519155732038658663558879297243833882775663207814415247068289656401 : Int) * (125444241992527114046481 : Int) * (76740900647255937878733798251067626334678005157777746705124621209857418305463534543209768431333141077468681749115363515337631319581932753340400015201 : Int) = (3896766558473979480991036040924092594236613456114177123001625072818955044069607446464663526910957838545320628485448082565323717328233174881 : Int) * 11772148807406784387252341753540182159548910420073579996300331648905654813062968810025744207353809221029019143697250046535249 * 6518852411971908103212049 := rfl
  have hBridge15 : (q11EdgeS000G007082E2LogP5 * (q11EdgeS000G007082E2LogY ^ 2)) = N3.frac (3896766558473979480991036040924092594236613456114177123001625072818955044069607446464663526910957838545320628485448082565323717328233174881) (76740900647255937878733798251067626334678005157777746705124621209857418305463534543209768431333141077468681749115363515337631319581932753340400015201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (76740900647255937878733798251067626334678005157777746705124621209857418305463534543209768431333141077468681749115363515337631319581932753340400015201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (76740900647255937878733798251067626334678005157777746705124621209857418305463534543209768431333141077468681749115363515337631319581932753340400015201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3896766558473979480991036040924092594236613456114177123001625072818955044069607446464663526910957838545320628485448082565323717328233174881 : Int) * 76740900647255937878733798251067626334678005157777746705124621209857418305463534543209768431333141077468681749115363515337631319581932753340400015201 = (3896766558473979480991036040924092594236613456114177123001625072818955044069607446464663526910957838545320628485448082565323717328233174881 : Int) * 76740900647255937878733798251067626334678005157777746705124621209857418305463534543209768431333141077468681749115363515337631319581932753340400015201 := rfl
  have hBridge19 : (q11EdgeS000G007082E2LogP5 * (q11EdgeS000G007082E2LogY ^ 2)) = q11EdgeS000G007082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082E2LogY ^ 2) 5 q11EdgeS000G007082E2LogP5 q11EdgeS000G007082E2LogP6 q11EdgeS000G007082E2LogP5_exact hBridge19
def q11EdgeS000G007082E2LogPositive : QI := ⟨((-1979341524593 : Rat) / 1099511627776), ((-123708845285 : Rat) / 68719476736)⟩
theorem q11EdgeS000G007082E2LogPositive_exact : logPos q11EdgeS000G007082E2LogArgument q11EdgeS000G007082E2LogK = q11EdgeS000G007082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G007082E2LogArgument q11EdgeS000G007082E2LogK q11EdgeS000G007082E2LogDown q11EdgeS000G007082E2LogUp q11EdgeS000G007082E2LogY q11EdgeS000G007082E2LogH0 q11EdgeS000G007082E2LogP6 q11EdgeS000G007082E2LogPositive
    q11EdgeS000G007082E2LogDown_exact q11EdgeS000G007082E2LogUp_exact q11EdgeS000G007082E2LogY_exact q11EdgeS000G007082E2LogH0_exact q11EdgeS000G007082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082E2LogDown = N3.frac (1453692714217) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G007082E2LogUp = N3.frac (726846357109) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G007082E2LogY = N3.frac (354181086441) (2553204341993) := rfl
  have hBridge7 : q11EdgeS000G007082E2LogH0 = N3.frac (651669947450082011527513175321954213803349024549295796357919392348701713175728316256061416376408019291625797825998978135843284) (647468184407373141298878796444710018775190073104046899796518240689811014718463284551415931404459507156596052903348752559438695) := rfl
  have hBridge8 : q11EdgeS000G007082E2LogP6 = N3.frac (3896766558473979480991036040924092594236613456114177123001625072818955044069607446464663526910957838545320628485448082565323717328233174881) (76740900647255937878733798251067626334678005157777746705124621209857418305463534543209768431333141077468681749115363515337631319581932753340400015201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1453692714217 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1453692714216 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G007082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2553204341993 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2553204341992 rfl
  have hInt15 : (0 : Int) * 2553204341993 ≤ (354181086441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 354181086441 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G007082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2553204341993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (647468184407373141298878796444710018775190073104046899796518240689811014718463284551415931404459507156596052903348752559438695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1653118579731229523887625250825275631292603846393123631820380960312850930253777688581227435317980260315569899662795569004719047888897619135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (354181086441 : Int) * (651669947450082011527513175321954213803349024549295796357919392348701713175728316256061416376408019291625797825998978135843284 : Int) * (1653118579731229523887625250825275631292603846393123631820380960312850930253777688581227435317980260315569899662795569004719047888897619135 : Int) = (230809169988819424457365302398471453404128156239187165515522181276365715488417419403019474003817461673812912287235733952308779210833312244 : Int) * 2553204341993 * 647468184407373141298878796444710018775190073104046899796518240689811014718463284551415931404459507156596052903348752559438695 := rfl
  have hBridge21 : (q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogH0) = N3.frac (230809169988819424457365302398471453404128156239187165515522181276365715488417419403019474003817461673812912287235733952308779210833312244) (1653118579731229523887625250825275631292603846393123631820380960312850930253777688581227435317980260315569899662795569004719047888897619135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1653118579731229523887625250825275631292603846393123631820380960312850930253777688581227435317980260315569899662795569004719047888897619135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1653118579731229523887625250825275631292603846393123631820380960312850930253777688581227435317980260315569899662795569004719047888897619135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (230809169988819424457365302398471453404128156239187165515522181276365715488417419403019474003817461673812912287235733952308779210833312244 : Int) * (1653118579731229523887625250825275631292603846393123631820380960312850930253777688581227435317980260315569899662795569004719047888897619135 : Int) = (461618339977638848914730604796942906808256312478374331031044362552731430976834838806038948007634923347625824574471467904617558421666624488 : Int) * 1 * 1653118579731229523887625250825275631292603846393123631820380960312850930253777688581227435317980260315569899662795569004719047888897619135 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogH0)) = N3.frac (461618339977638848914730604796942906808256312478374331031044362552731430976834838806038948007634923347625824574471467904617558421666624488) (1653118579731229523887625250825275631292603846393123631820380960312850930253777688581227435317980260315569899662795569004719047888897619135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2553204341993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (76740900647255937878733798251067626334678005157777746705124621209857418305463534543209768431333141077468681749115363515337631319581932753340400015201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (195935200741027284672734611591626733105575954556393791922395932297177381269950776790251922633891836268472264623315220014024616336544416911343650793554676402635593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (354181086441 : Int) * (3896766558473979480991036040924092594236613456114177123001625072818955044069607446464663526910957838545320628485448082565323717328233174881 : Int) * (195935200741027284672734611591626733105575954556393791922395932297177381269950776790251922633891836268472264623315220014024616336544416911343650793554676402635593 : Int) = (1380161013287270607606146452356682452638805928907079127567423259299563236006910599417238272476829887923926727213664934241686624556178403682331330888521 : Int) * 2553204341993 * 76740900647255937878733798251067626334678005157777746705124621209857418305463534543209768431333141077468681749115363515337631319581932753340400015201 := rfl
  have hBridge31 : (q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogP6) = N3.frac (1380161013287270607606146452356682452638805928907079127567423259299563236006910599417238272476829887923926727213664934241686624556178403682331330888521) (195935200741027284672734611591626733105575954556393791922395932297177381269950776790251922633891836268472264623315220014024616336544416911343650793554676402635593) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2553204341993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2553204341993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6518852411971908103212049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (354181086441 : Int) * (354181086441 : Int) * (6518852411971908103212049 : Int) = (125444241992527114046481 : Int) * 2553204341993 * 2553204341993 := rfl
  have hBridge36 : (q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogY) = N3.frac (125444241992527114046481) (6518852411971908103212049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G007082E2LogY ^ 2) = (q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogY) := pow_two q11EdgeS000G007082E2LogY
  have hBridge38 : (q11EdgeS000G007082E2LogY ^ 2) = N3.frac (125444241992527114046481) (6518852411971908103212049) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6518852411971908103212049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6518852411971908103212049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6518852411971908103212049 - (125444241992527114046481 : Int) * 1) * (6518852411971908103212049 : Int) = (6393408169979380989165568 : Int) * 1 * 6518852411971908103212049 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G007082E2LogY ^ 2)) = N3.frac (6393408169979380989165568) (6518852411971908103212049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (195935200741027284672734611591626733105575954556393791922395932297177381269950776790251922633891836268472264623315220014024616336544416911343650793554676402635593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6518852411971908103212049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (192164760610879155859314079617036235738334969314767395496271405660497803670999237192795462208326692830199723913376276225856031424487444838907271808800920463998976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6393408169979380989165568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1380161013287270607606146452356682452638805928907079127567423259299563236006910599417238272476829887923926727213664934241686624556178403682331330888521 : Int) * 6518852411971908103212049 * (192164760610879155859314079617036235738334969314767395496271405660497803670999237192795462208326692830199723913376276225856031424487444838907271808800920463998976 : Int) = (1380161013287270607606146452356682452638805928907079127567423259299563236006910599417238272476829887923926727213664934241686624556178403682331330888521 : Int) * 195935200741027284672734611591626733105575954556393791922395932297177381269950776790251922633891836268472264623315220014024616336544416911343650793554676402635593 * (6393408169979380989165568 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogP6) / ((1 : Rat) - (q11EdgeS000G007082E2LogY ^ 2))) = N3.frac (1380161013287270607606146452356682452638805928907079127567423259299563236006910599417238272476829887923926727213664934241686624556178403682331330888521) (192164760610879155859314079617036235738334969314767395496271405660497803670999237192795462208326692830199723913376276225856031424487444838907271808800920463998976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (192164760610879155859314079617036235738334969314767395496271405660497803670999237192795462208326692830199723913376276225856031424487444838907271808800920463998976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (96082380305439577929657039808518117869167484657383697748135702830248901835499618596397731104163346415099861956688138112928015712243722419453635904400460231999488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1380161013287270607606146452356682452638805928907079127567423259299563236006910599417238272476829887923926727213664934241686624556178403682331330888521 : Int) * (96082380305439577929657039808518117869167484657383697748135702830248901835499618596397731104163346415099861956688138112928015712243722419453635904400460231999488 : Int) = (1380161013287270607606146452356682452638805928907079127567423259299563236006910599417238272476829887923926727213664934241686624556178403682331330888521 : Int) * 1 * 192164760610879155859314079617036235738334969314767395496271405660497803670999237192795462208326692830199723913376276225856031424487444838907271808800920463998976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogP6) / ((1 : Rat) - (q11EdgeS000G007082E2LogY ^ 2)))) = N3.frac (1380161013287270607606146452356682452638805928907079127567423259299563236006910599417238272476829887923926727213664934241686624556178403682331330888521) (96082380305439577929657039808518117869167484657383697748135702830248901835499618596397731104163346415099861956688138112928015712243722419453635904400460231999488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-3 : Rat) = N3.frac (-3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-3 : Int)
  have hBridge60 : (q11EdgeS000G007082E2LogK : Rat) = (-3 : Rat) := by simp only [q11EdgeS000G007082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS000G007082E2LogK : Rat) = N3.frac (-3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-3 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hBridge65 : (q11EdgeS000G007082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((726846357109 : Int) * 1099511627776 - (1453692714217 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G007082E2LogUp - q11EdgeS000G007082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1453692714217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1453692714217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1453692714217 : Int) = (1 : Int) * 1099511627776 * (1453692714217 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G007082E2LogUp - q11EdgeS000G007082E2LogDown) / q11EdgeS000G007082E2LogDown) = N3.frac (1) (1453692714217) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1653118579731229523887625250825275631292603846393123631820380960312850930253777688581227435317980260315569899662795569004719047888897619135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (96082380305439577929657039808518117869167484657383697748135702830248901835499618596397731104163346415099861956688138112928015712243722419453635904400460231999488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5284530916799176786131137189468496482804211656156103376147463655663689600952479022801875210728984052830492407617847596211040864173404733069949974742025312759971840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((461618339977638848914730604796942906808256312478374331031044362552731430976834838806038948007634923347625824574471467904617558421666624488 : Int) * 96082380305439577929657039808518117869167484657383697748135702830248901835499618596397731104163346415099861956688138112928015712243722419453635904400460231999488 - (1380161013287270607606146452356682452638805928907079127567423259299563236006910599417238272476829887923926727213664934241686624556178403682331330888521 : Int) * 1653118579731229523887625250825275631292603846393123631820380960312850930253777688581227435317980260315569899662795569004719047888897619135) * (5284530916799176786131137189468496482804211656156103376147463655663689600952479022801875210728984052830492407617847596211040864173404733069949974742025312759971840 : Int) = (1475657233036769004472931532677378701093494380038105787774501595347715682143660089383087914435884888995811906620509980813903075489592404463431937849525555958745937 : Int) * 1653118579731229523887625250825275631292603846393123631820380960312850930253777688581227435317980260315569899662795569004719047888897619135 * 96082380305439577929657039808518117869167484657383697748135702830248901835499618596397731104163346415099861956688138112928015712243722419453635904400460231999488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogP6) / ((1 : Rat) - (q11EdgeS000G007082E2LogY ^ 2))))) = N3.frac (1475657233036769004472931532677378701093494380038105787774501595347715682143660089383087914435884888995811906620509980813903075489592404463431937849525555958745937) (5284530916799176786131137189468496482804211656156103376147463655663689600952479022801875210728984052830492407617847596211040864173404733069949974742025312759971840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G007082E2LogK : Rat) * L2.hi) = N3.frac (-1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (5284530916799176786131137189468496482804211656156103376147463655663689600952479022801875210728984052830492407617847596211040864173404733069949974742025312759971840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (503972140960614851582635611483430527000828900924311006178614011350983581633804228096187134812258153231667748224053153630355917374935601527209279512598544384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1475657233036769004472931532677378701093494380038105787774501595347715682143660089383087914435884888995811906620509980813903075489592404463431937849525555958745937 : Int) * 500000000000000000000 + (-1039720770839917964127 : Int) * 5284530916799176786131137189468496482804211656156103376147463655663689600952479022801875210728984052830492407617847596211040864173404733069949974742025312759971840) * (503972140960614851582635611483430527000828900924311006178614011350983581633804228096187134812258153231667748224053153630355917374935601527209279512598544384000000000000000000000 : Int) = (-907250965466200632135406284864035671294871472054122861240430267741954295744179783045604041143519316578317963680603785114584757021785694510182517771452824598307180573496395734911 : Int) * 5284530916799176786131137189468496482804211656156103376147463655663689600952479022801875210728984052830492407617847596211040864173404733069949974742025312759971840 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogP6) / ((1 : Rat) - (q11EdgeS000G007082E2LogY ^ 2))))) + ((q11EdgeS000G007082E2LogK : Rat) * L2.hi)) = N3.frac (-907250965466200632135406284864035671294871472054122861240430267741954295744179783045604041143519316578317963680603785114584757021785694510182517771452824598307180573496395734911) (503972140960614851582635611483430527000828900924311006178614011350983581633804228096187134812258153231667748224053153630355917374935601527209279512598544384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1653118579731229523887625250825275631292603846393123631820380960312850930253777688581227435317980260315569899662795569004719047888897619135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (96082380305439577929657039808518117869167484657383697748135702830248901835499618596397731104163346415099861956688138112928015712243722419453635904400460231999488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5284530916799176786131137189468496482804211656156103376147463655663689600952479022801875210728984052830492407617847596211040864173404733069949974742025312759971840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((461618339977638848914730604796942906808256312478374331031044362552731430976834838806038948007634923347625824574471467904617558421666624488 : Int) * 96082380305439577929657039808518117869167484657383697748135702830248901835499618596397731104163346415099861956688138112928015712243722419453635904400460231999488 + (1380161013287270607606146452356682452638805928907079127567423259299563236006910599417238272476829887923926727213664934241686624556178403682331330888521 : Int) * 1653118579731229523887625250825275631292603846393123631820380960312850930253777688581227435317980260315569899662795569004719047888897619135) * (5284530916799176786131137189468496482804211656156103376147463655663689600952479022801875210728984052830492407617847596211040864173404733069949974742025312759971840 : Int) = (1475657233188586715934531299514054810852729449828374439954280299380132240666612045343848080371781098968263194292141920807406218256177933164611562254582002356483247 : Int) * 1653118579731229523887625250825275631292603846393123631820380960312850930253777688581227435317980260315569899662795569004719047888897619135 * 96082380305439577929657039808518117869167484657383697748135702830248901835499618596397731104163346415099861956688138112928015712243722419453635904400460231999488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogP6) / ((1 : Rat) - (q11EdgeS000G007082E2LogY ^ 2))))) = N3.frac (1475657233188586715934531299514054810852729449828374439954280299380132240666612045343848080371781098968263194292141920807406218256177933164611562254582002356483247) (5284530916799176786131137189468496482804211656156103376147463655663689600952479022801875210728984052830492407617847596211040864173404733069949974742025312759971840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (5284530916799176786131137189468496482804211656156103376147463655663689600952479022801875210728984052830492407617847596211040864173404733069949974742025312759971840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1453692714217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (5284530916799176786131137189468496482804211656156103376147463655663689600952479022801875210728984052830492407617847596211040864173404733069949974742025312759971840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1475657233188586715934531299514054810852729449828374439954280299380132240666612045343848080371781098968263194292141920807406218256177933164611562254582002356483247 : Int) * 1453692714217 + (1 : Int) * 5284530916799176786131137189468496482804211656156103376147463655663689600952479022801875210728984052830492407617847596211040864173404733069949974742025312759971840) * (5284530916799176786131137189468496482804211656156103376147463655663689600952479022801875210728984052830492407617847596211040864173404733069949974742025312759971840 : Int) = (1475657233192221962135545366342837915483205408021827233670474743441804320626064086904917214274071451339068278748502337759036916955344130709751311689808671826670767 : Int) * 5284530916799176786131137189468496482804211656156103376147463655663689600952479022801875210728984052830492407617847596211040864173404733069949974742025312759971840 * 1453692714217 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogP6) / ((1 : Rat) - (q11EdgeS000G007082E2LogY ^ 2))))) + ((q11EdgeS000G007082E2LogUp - q11EdgeS000G007082E2LogDown) / q11EdgeS000G007082E2LogDown)) = N3.frac (1475657233192221962135545366342837915483205408021827233670474743441804320626064086904917214274071451339068278748502337759036916955344130709751311689808671826670767) (5284530916799176786131137189468496482804211656156103376147463655663689600952479022801875210728984052830492407617847596211040864173404733069949974742025312759971840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G007082E2LogK : Rat) * L2.lo) = N3.frac (-2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (5284530916799176786131137189468496482804211656156103376147463655663689600952479022801875210728984052830492407617847596211040864173404733069949974742025312759971840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (503972140960614851582635611483430527000828900924311006178614011350983581633804228096187134812258153231667748224053153630355917374935601527209279512598544384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1475657233192221962135545366342837915483205408021827233670474743441804320626064086904917214274071451339068278748502337759036916955344130709751311689808671826670767 : Int) * 1000000000000000000000 + (-2079441541679835928251 : Int) * 5284530916799176786131137189468496482804211656156103376147463655663689600952479022801875210728984052830492407617847596211040864173404733069949974742025312759971840) * (503972140960614851582635611483430527000828900924311006178614011350983581633804228096187134812258153231667748224053153630355917374935601527209279512598544384000000000000000000000 : Int) = (-907250965451375482820672071376805680836563782430087318242651777383357784989513799035973802740099440535793435390791762990902227697387151244367498504103263854294855293857525883009 : Int) * 5284530916799176786131137189468496482804211656156103376147463655663689600952479022801875210728984052830492407617847596211040864173404733069949974742025312759971840 * 1000000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogP6) / ((1 : Rat) - (q11EdgeS000G007082E2LogY ^ 2))))) + ((q11EdgeS000G007082E2LogUp - q11EdgeS000G007082E2LogDown) / q11EdgeS000G007082E2LogDown)) + ((q11EdgeS000G007082E2LogK : Rat) * L2.lo)) = N3.frac (-907250965451375482820672071376805680836563782430087318242651777383357784989513799035973802740099440535793435390791762990902227697387151244367498504103263854294855293857525883009) (503972140960614851582635611483430527000828900924311006178614011350983581633804228096187134812258153231667748224053153630355917374935601527209279512598544384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (503972140960614851582635611483430527000828900924311006178614011350983581633804228096187134812258153231667748224053153630355917374935601527209279512598544384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-1979341524593 : Int) * 503972140960614851582635611483430527000828900924311006178614011350983581633804228096187134812258153231667748224053153630355917374935601527209279512598544384000000000000000000000 ≤ (-907250965466200632135406284864035671294871472054122861240430267741954295744179783045604041143519316578317963680603785114584757021785694510182517771452824598307180573496395734911 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 291884148851651044831585885665118611328372333307637911551578460086912131933943150652877638338403863262321330734329390783137066938507361295739673701396589277812721838942599512064 rfl
  have hInt114 : (-907250965466200632135406284864035671294871472054122861240430267741954295744179783045604041143519316578317963680603785114584757021785694510182517771452824598307180573496395734911 : Int) * 1099511627776 < ((-1979341524593 : Int)+1) * 503972140960614851582635611483430527000828900924311006178614011350983581633804228096187134812258153231667748224053153630355917374935601527209279512598544384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212087992108963806751049725818311915672456567616673094627035551264071449699861077443309496473854289969346417489723762847218850436428240231469605811201955106187278161057400487935 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogP6) / ((1 : Rat) - (q11EdgeS000G007082E2LogY ^ 2))))) + ((q11EdgeS000G007082E2LogK : Rat) * L2.hi))) = N3.frac (-1979341524593) 1099511627776 := root129_rdn_cert (-1979341524593 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (503972140960614851582635611483430527000828900924311006178614011350983581633804228096187134812258153231667748224053153630355917374935601527209279512598544384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-1979341524560 : Int)-1) * 503972140960614851582635611483430527000828900924311006178614011350983581633804228096187134812258153231667748224053153630355917374935601527209279512598544384000000000000000000000 < (-907250965451375482820672071376805680836563782430087318242651777383357784989513799035973802740099440535793435390791762990902227697387151244367498504103263854294855293857525883009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 465199693177641806330586516294177828082952839297152399896301591512123785257538538390024597054432056186731309828930691534043569300003002377361192145824582612340902144722669142015 rfl
  have hInt118 : (-907250965451375482820672071376805680836563782430087318242651777383357784989513799035973802740099440535793435390791762990902227697387151244367498504103263854294855293857525883009 : Int) * 1099511627776 ≤ (-1979341524560 : Int) * 503972140960614851582635611483430527000828900924311006178614011350983581633804228096187134812258153231667748224053153630355917374935601527209279512598544384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38772447782973045252049095189252698917876061627158606282312419838859796376265689706162537757826097044936438395122462096312348074932599149848087366773961771659097855277330857984 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogP6) / ((1 : Rat) - (q11EdgeS000G007082E2LogY ^ 2))))) + ((q11EdgeS000G007082E2LogUp - q11EdgeS000G007082E2LogDown) / q11EdgeS000G007082E2LogDown)) + ((q11EdgeS000G007082E2LogK : Rat) * L2.lo))) = N3.frac (-1979341524560) 1099511627776 := root129_rup_cert (-1979341524560 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G007082E2LogPositive.lo = N3.frac (-1979341524593) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G007082E2LogPositive.hi = N3.frac (-123708845285) (68719476736) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-1979341524593 : Int) * 1099511627776 = (-1979341524593 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogP6) / ((1 : Rat) - (q11EdgeS000G007082E2LogY ^ 2))))) + ((q11EdgeS000G007082E2LogK : Rat) * L2.hi))) = q11EdgeS000G007082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-1979341524560 : Int) * 68719476736 = (-123708845285 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G007082E2LogY * q11EdgeS000G007082E2LogP6) / ((1 : Rat) - (q11EdgeS000G007082E2LogY ^ 2))))) + ((q11EdgeS000G007082E2LogUp - q11EdgeS000G007082E2LogDown) / q11EdgeS000G007082E2LogDown)) + ((q11EdgeS000G007082E2LogK : Rat) * L2.lo))) = q11EdgeS000G007082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G007082E2LogValue : QI := ⟨((-1979341524593 : Rat) / 1099511627776), ((-123708845285 : Rat) / 68719476736)⟩
theorem q11EdgeS000G007082E2LogValue_exact : logI q11EdgeS000G007082E2LogArgument = q11EdgeS000G007082E2LogValue := by
  refine q11LogI082_exact q11EdgeS000G007082E2LogArgument q11EdgeS000G007082E2LogK q11EdgeS000G007082E2LogPositive q11EdgeS000G007082E2LogValue q11EdgeS000G007082E2LogK_exact q11EdgeS000G007082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082E2LogArgument = N3.frac (4131916638652993592226483400677206749840561) (25001654585010863733774739594080414025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25001654585010863733774739594080414025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25001654585010863733774739594080414024999999 rfl
  have hInt7 : (0 : Int) * 25001654585010863733774739594080414025000000 < (4131916638652993592226483400677206749840561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4131916638652993592226483400677206749840560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G007082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G007082E2LogPositive.lo = N3.frac (-1979341524593) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G007082E2LogPositive.hi = N3.frac (-123708845285) (68719476736) := rfl
  have hBridge11 : q11EdgeS000G007082E2LogValue.lo = N3.frac (-1979341524593) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G007082E2LogValue.hi = N3.frac (-123708845285) (68719476736) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1979341524593 : Int) * 1099511627776 = (-1979341524593 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G007082E2LogPositive.lo = q11EdgeS000G007082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-123708845285 : Int) * 68719476736 = (-123708845285 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS000G007082E2LogPositive.hi = q11EdgeS000G007082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G007082E2AtanMagnitude : Rat := ((2031644237017267674169 : Rat) / 65866021950000000000)
def q11EdgeS000G007082E2AtanReduced : Rat := ((65866021950000000000 : Rat) / 2031644237017267674169)
def q11EdgeS000G007082E2AtanRatio : Rat := ((65866021950000000000 : Rat) / 2031644237017267674169)
def q11EdgeS000G007082E2AtanDown : Rat := ((35646229635 : Rat) / 1099511627776)
def q11EdgeS000G007082E2AtanUp : Rat := ((8911557409 : Rat) / 274877906944)
def q11EdgeS000G007082E2AtanIndex : Nat := 0
theorem q11EdgeS000G007082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G007082E2AtanArgument = q11EdgeS000G007082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS000G007082E2AtanArgument = N3.frac (2031644237017267674169) (65866021950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (65866021950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65866021949999999999 rfl
  have hInt5 : (0 : Int) * 65866021950000000000 ≤ (2031644237017267674169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2031644237017267674169 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G007082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G007082E2AtanMagnitude = N3.frac (2031644237017267674169) (65866021950000000000) := rfl
  have hInt8 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2031644237017267674169 : Int) * 65866021950000000000 = (2031644237017267674169 : Int) * 65866021950000000000 := rfl
  have hBridge11 : q11EdgeS000G007082E2AtanArgument = q11EdgeS000G007082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G007082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS000G007082E2AtanMagnitude = q11EdgeS000G007082E2AtanReduced := by
  have hBridge1 : q11EdgeS000G007082E2AtanMagnitude = N3.frac (2031644237017267674169) (65866021950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (65866021950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65866021949999999999 rfl
  have hInt5 : (1 : Int) * 65866021950000000000 < (2031644237017267674169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1965778215067267674168 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G007082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (65866021950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2031644237017267674169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2031644237017267674169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 65866021950000000000 * (2031644237017267674169 : Int) = (65866021950000000000 : Int) * 1 * (2031644237017267674169 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G007082E2AtanMagnitude) = N3.frac (65866021950000000000) (2031644237017267674169) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G007082E2AtanReduced = N3.frac (65866021950000000000) (2031644237017267674169) := rfl
  have hInt14 : (2031644237017267674169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2031644237017267674169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (65866021950000000000 : Int) * 2031644237017267674169 = (65866021950000000000 : Int) * 2031644237017267674169 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G007082E2AtanMagnitude) = q11EdgeS000G007082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G007082E2AtanIndex_exact : atIdx q11EdgeS000G007082E2AtanReduced = q11EdgeS000G007082E2AtanIndex := by
  have hBridge1 : q11EdgeS000G007082E2AtanReduced = N3.frac (65866021950000000000) (2031644237017267674169) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2031644237017267674169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2031644237017267674168 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (65866021950000000000 : Int) * 8 < (1 : Int) * 2031644237017267674169 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1504716061417267674168 rfl
  have hBridge13 : q11EdgeS000G007082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G007082E2AtanIndex]
theorem q11EdgeS000G007082E2AtanRatio_exact : (q11EdgeS000G007082E2AtanReduced - (q11EdgeS000G007082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS000G007082E2AtanReduced * ((q11EdgeS000G007082E2AtanIndex : Rat) / 4)) = q11EdgeS000G007082E2AtanRatio := by
  have hBridge1 : q11EdgeS000G007082E2AtanReduced = N3.frac (65866021950000000000) (2031644237017267674169) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G007082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G007082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G007082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G007082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2031644237017267674169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2031644237017267674169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((65866021950000000000 : Int) * 1 - (0 : Int) * 2031644237017267674169) * (2031644237017267674169 : Int) = (65866021950000000000 : Int) * 2031644237017267674169 * 1 := rfl
  have hBridge16 : (q11EdgeS000G007082E2AtanReduced - ((q11EdgeS000G007082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (65866021950000000000) (2031644237017267674169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2031644237017267674169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65866021950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2031644237017267674169 * 1 := rfl
  have hBridge22 : (q11EdgeS000G007082E2AtanReduced * ((q11EdgeS000G007082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G007082E2AtanReduced * ((q11EdgeS000G007082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2031644237017267674169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2031644237017267674169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (65866021950000000000 : Int) * 1 * (2031644237017267674169 : Int) = (65866021950000000000 : Int) * 2031644237017267674169 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G007082E2AtanReduced - ((q11EdgeS000G007082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G007082E2AtanReduced * ((q11EdgeS000G007082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (65866021950000000000) (2031644237017267674169) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G007082E2AtanRatio = N3.frac (65866021950000000000) (2031644237017267674169) := rfl
  have hInt35 : (2031644237017267674169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2031644237017267674169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (65866021950000000000 : Int) * 2031644237017267674169 = (65866021950000000000 : Int) * 2031644237017267674169 := rfl
  have hBridge38 : ((q11EdgeS000G007082E2AtanReduced - ((q11EdgeS000G007082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G007082E2AtanReduced * ((q11EdgeS000G007082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G007082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G007082E2AtanDown_exact : rdn q11EdgeS000G007082E2AtanRatio = q11EdgeS000G007082E2AtanDown := by
  have hBridge1 : q11EdgeS000G007082E2AtanRatio = N3.frac (65866021950000000000) (2031644237017267674169) := rfl
  have hInt2 : 0 < (2031644237017267674169 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (35646229635 : Int) * 2031644237017267674169 ≤ (65866021950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32354709509468201685 rfl
  have hInt4 : (65866021950000000000 : Int) * 1099511627776 < ((35646229635 : Int)+1) * 2031644237017267674169 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1999289527507799472483 rfl
  have hBridge5 : (rdn q11EdgeS000G007082E2AtanRatio) = N3.frac (35646229635) 1099511627776 := root129_rdn_cert (35646229635 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G007082E2AtanDown = N3.frac (35646229635) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35646229635 : Int) * 1099511627776 = (35646229635 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G007082E2AtanRatio) = q11EdgeS000G007082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G007082E2AtanUp_exact : rup q11EdgeS000G007082E2AtanRatio = q11EdgeS000G007082E2AtanUp := by
  have hBridge1 : q11EdgeS000G007082E2AtanRatio = N3.frac (65866021950000000000) (2031644237017267674169) := rfl
  have hInt2 : 0 < (2031644237017267674169 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((35646229636 : Int)-1) * 2031644237017267674169 < (65866021950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32354709509468201684 rfl
  have hInt4 : (65866021950000000000 : Int) * 1099511627776 ≤ (35646229636 : Int) * 2031644237017267674169 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1999289527507799472484 rfl
  have hBridge5 : (rup q11EdgeS000G007082E2AtanRatio) = N3.frac (35646229636) 1099511627776 := root129_rup_cert (35646229636 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G007082E2AtanUp = N3.frac (8911557409) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35646229636 : Int) * 274877906944 = (8911557409 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G007082E2AtanRatio) = q11EdgeS000G007082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G007082E2AtanH0 : Rat := ((198763622616096629406712744087809796633754650222704417001892942615224100550389347951583679931323645403850708093913235886177 : Rat) / (77 * 2 ^ 400))
def q11EdgeS000G007082E2AtanH1 : Rat := ((164367358227778709294032049468795016747473249992111871620880613179170041610217579442814420017698357 : Rat) / (231 * 2 ^ 320))
def q11EdgeS000G007082E2AtanH2 : Rat := ((135945168978964180448555883840496125783488839878665051632315015337077057877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G007082E2AtanH3 : Rat := ((16063386900802369129204879046088720669063127264311 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G007082E2AtanH4 : Rat := ((13286748132576200551668911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G007082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G007082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G007082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G007082E2AtanP1 : Rat := ((1270653687191152233225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G007082E2AtanP2 : Rat := ((1614560792772470548887799477416904793900625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G007082E2AtanP3 : Rat := ((2051547624530609556259180340016907722562033573575687827473265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G007082E2AtanP4 : Rat := ((2606806553558068587014631235689866038914467791908214947726344937123572608202375390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G007082E2AtanP5 : Rat := ((3312348359072619712987211882700261267334713194270507362102582332871068180122397844104043493042750478515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G007082E2AtanP6 : Rat := ((4208847655717186925111978010691962582446557667929366625665971070503396423168639940513286977785543057094544697724074101806640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G007082E2AtanH6_exact : hsum (-q11EdgeS000G007082E2AtanDown ^ 2) 6 0 = q11EdgeS000G007082E2AtanH6 := by
  have hBridge1 : q11EdgeS000G007082E2AtanDown = N3.frac (35646229635) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35646229635 : Int) * (35646229635 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1270653687191152233225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082E2AtanDown * q11EdgeS000G007082E2AtanDown) = N3.frac (1270653687191152233225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082E2AtanDown ^ 2) = (q11EdgeS000G007082E2AtanDown * q11EdgeS000G007082E2AtanDown) := pow_two q11EdgeS000G007082E2AtanDown
  have hBridge8 : (q11EdgeS000G007082E2AtanDown ^ 2) = N3.frac (1270653687191152233225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082E2AtanDown ^ 2)) = N3.frac (-1270653687191152233225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1270653687191152233225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G007082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G007082E2AtanH5_exact : hsum (-q11EdgeS000G007082E2AtanDown ^ 2) 5 1 = q11EdgeS000G007082E2AtanH5 := by
  have hBridge1 : q11EdgeS000G007082E2AtanDown = N3.frac (35646229635) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35646229635 : Int) * (35646229635 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1270653687191152233225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082E2AtanDown * q11EdgeS000G007082E2AtanDown) = N3.frac (1270653687191152233225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082E2AtanDown ^ 2) = (q11EdgeS000G007082E2AtanDown * q11EdgeS000G007082E2AtanDown) := pow_two q11EdgeS000G007082E2AtanDown
  have hBridge8 : (q11EdgeS000G007082E2AtanDown ^ 2) = N3.frac (1270653687191152233225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082E2AtanDown ^ 2)) = N3.frac (-1270653687191152233225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1270653687191152233225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1270653687191152233225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G007082E2AtanDown ^ 2)) * q11EdgeS000G007082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G007082E2AtanDown ^ 2)) * q11EdgeS000G007082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G007082E2AtanDown ^ 2)) * q11EdgeS000G007082E2AtanH6)) = q11EdgeS000G007082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082E2AtanDown ^ 2) 5 0 q11EdgeS000G007082E2AtanH6 q11EdgeS000G007082E2AtanH5 q11EdgeS000G007082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_397ee23d9e3445d1 : q11EdgeS000G007082E2AtanH4 = N3.frac (13286748132576200551668911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G007082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082E2AtanH4_exact : hsum (-q11EdgeS000G007082E2AtanDown ^ 2) 4 2 = q11EdgeS000G007082E2AtanH4 := by
  have hBridge1 : q11EdgeS000G007082E2AtanDown = N3.frac (35646229635) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35646229635 : Int) * (35646229635 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1270653687191152233225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082E2AtanDown * q11EdgeS000G007082E2AtanDown) = N3.frac (1270653687191152233225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082E2AtanDown ^ 2) = (q11EdgeS000G007082E2AtanDown * q11EdgeS000G007082E2AtanDown) := pow_two q11EdgeS000G007082E2AtanDown
  have hBridge8 : (q11EdgeS000G007082E2AtanDown ^ 2) = N3.frac (1270653687191152233225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082E2AtanDown ^ 2)) = N3.frac (-1270653687191152233225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1270653687191152233225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082E2AtanH4 = N3.frac (13286748132576200551668911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_397ee23d9e3445d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1270653687191152233225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1270653687191152233225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G007082E2AtanDown ^ 2)) * q11EdgeS000G007082E2AtanH5) = N3.frac (-1270653687191152233225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1270653687191152233225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13286748132576200551668911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G007082E2AtanDown ^ 2)) * q11EdgeS000G007082E2AtanH5)) = N3.frac (13286748132576200551668911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13286748132576200551668911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13286748132576200551668911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G007082E2AtanDown ^ 2)) * q11EdgeS000G007082E2AtanH5)) = q11EdgeS000G007082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082E2AtanDown ^ 2) 4 1 q11EdgeS000G007082E2AtanH5 q11EdgeS000G007082E2AtanH4 q11EdgeS000G007082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_39a69335868a74d9 : q11EdgeS000G007082E2AtanH3 = N3.frac (16063386900802369129204879046088720669063127264311) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G007082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082E2AtanH3_exact : hsum (-q11EdgeS000G007082E2AtanDown ^ 2) 3 3 = q11EdgeS000G007082E2AtanH3 := by
  have hBridge1 : q11EdgeS000G007082E2AtanDown = N3.frac (35646229635) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35646229635 : Int) * (35646229635 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1270653687191152233225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082E2AtanDown * q11EdgeS000G007082E2AtanDown) = N3.frac (1270653687191152233225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082E2AtanDown ^ 2) = (q11EdgeS000G007082E2AtanDown * q11EdgeS000G007082E2AtanDown) := pow_two q11EdgeS000G007082E2AtanDown
  have hBridge8 : (q11EdgeS000G007082E2AtanDown ^ 2) = N3.frac (1270653687191152233225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082E2AtanDown ^ 2)) = N3.frac (-1270653687191152233225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1270653687191152233225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082E2AtanH3 = N3.frac (16063386900802369129204879046088720669063127264311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_39a69335868a74d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082E2AtanH4 = N3.frac (13286748132576200551668911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_397ee23d9e3445d1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1270653687191152233225 : Int) * (13286748132576200551668911 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1875872833937567290807730541484649593161529775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082E2AtanDown ^ 2)) * q11EdgeS000G007082E2AtanH4) = N3.frac (-1875872833937567290807730541484649593161529775) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1875872833937567290807730541484649593161529775 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16063386900802369129204879046088720669063127264311 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G007082E2AtanDown ^ 2)) * q11EdgeS000G007082E2AtanH4)) = N3.frac (16063386900802369129204879046088720669063127264311) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16063386900802369129204879046088720669063127264311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16063386900802369129204879046088720669063127264311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G007082E2AtanDown ^ 2)) * q11EdgeS000G007082E2AtanH4)) = q11EdgeS000G007082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082E2AtanDown ^ 2) 3 2 q11EdgeS000G007082E2AtanH4 q11EdgeS000G007082E2AtanH3 q11EdgeS000G007082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fbd47dd9a921c6f0 : q11EdgeS000G007082E2AtanH2 = N3.frac (135945168978964180448555883840496125783488839878665051632315015337077057877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G007082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082E2AtanH2_exact : hsum (-q11EdgeS000G007082E2AtanDown ^ 2) 2 4 = q11EdgeS000G007082E2AtanH2 := by
  have hBridge1 : q11EdgeS000G007082E2AtanDown = N3.frac (35646229635) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35646229635 : Int) * (35646229635 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1270653687191152233225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082E2AtanDown * q11EdgeS000G007082E2AtanDown) = N3.frac (1270653687191152233225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082E2AtanDown ^ 2) = (q11EdgeS000G007082E2AtanDown * q11EdgeS000G007082E2AtanDown) := pow_two q11EdgeS000G007082E2AtanDown
  have hBridge8 : (q11EdgeS000G007082E2AtanDown ^ 2) = N3.frac (1270653687191152233225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082E2AtanDown ^ 2)) = N3.frac (-1270653687191152233225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1270653687191152233225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082E2AtanH2 = N3.frac (135945168978964180448555883840496125783488839878665051632315015337077057877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fbd47dd9a921c6f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082E2AtanH3 = N3.frac (16063386900802369129204879046088720669063127264311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_39a69335868a74d9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1270653687191152233225 : Int) * (16063386900802369129204879046088720669063127264311 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-20411001794282585871604743341719987045484036151521628609732432490932975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082E2AtanDown ^ 2)) * q11EdgeS000G007082E2AtanH3) = N3.frac (-20411001794282585871604743341719987045484036151521628609732432490932975) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-20411001794282585871604743341719987045484036151521628609732432490932975 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135945168978964180448555883840496125783488839878665051632315015337077057877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G007082E2AtanDown ^ 2)) * q11EdgeS000G007082E2AtanH3)) = N3.frac (135945168978964180448555883840496125783488839878665051632315015337077057877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135945168978964180448555883840496125783488839878665051632315015337077057877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135945168978964180448555883840496125783488839878665051632315015337077057877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G007082E2AtanDown ^ 2)) * q11EdgeS000G007082E2AtanH3)) = q11EdgeS000G007082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082E2AtanDown ^ 2) 2 3 q11EdgeS000G007082E2AtanH3 q11EdgeS000G007082E2AtanH2 q11EdgeS000G007082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_470f0899ee9cb49d : q11EdgeS000G007082E2AtanH1 = N3.frac (164367358227778709294032049468795016747473249992111871620880613179170041610217579442814420017698357) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G007082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082E2AtanH1_exact : hsum (-q11EdgeS000G007082E2AtanDown ^ 2) 1 5 = q11EdgeS000G007082E2AtanH1 := by
  have hBridge1 : q11EdgeS000G007082E2AtanDown = N3.frac (35646229635) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35646229635 : Int) * (35646229635 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1270653687191152233225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082E2AtanDown * q11EdgeS000G007082E2AtanDown) = N3.frac (1270653687191152233225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082E2AtanDown ^ 2) = (q11EdgeS000G007082E2AtanDown * q11EdgeS000G007082E2AtanDown) := pow_two q11EdgeS000G007082E2AtanDown
  have hBridge8 : (q11EdgeS000G007082E2AtanDown ^ 2) = N3.frac (1270653687191152233225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082E2AtanDown ^ 2)) = N3.frac (-1270653687191152233225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1270653687191152233225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082E2AtanH1 = N3.frac (164367358227778709294032049468795016747473249992111871620880613179170041610217579442814420017698357) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_470f0899ee9cb49d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082E2AtanH2 = N3.frac (135945168978964180448555883840496125783488839878665051632315015337077057877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fbd47dd9a921c6f0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1270653687191152233225 : Int) * (135945168978964180448555883840496125783488839878665051632315015337077057877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-34547846043789016794873968753498692311666076450130555013863541046959091630580969651220225472665 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082E2AtanDown ^ 2)) * q11EdgeS000G007082E2AtanH2) = N3.frac (-34547846043789016794873968753498692311666076450130555013863541046959091630580969651220225472665) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-34547846043789016794873968753498692311666076450130555013863541046959091630580969651220225472665 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164367358227778709294032049468795016747473249992111871620880613179170041610217579442814420017698357 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G007082E2AtanDown ^ 2)) * q11EdgeS000G007082E2AtanH2)) = N3.frac (164367358227778709294032049468795016747473249992111871620880613179170041610217579442814420017698357) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164367358227778709294032049468795016747473249992111871620880613179170041610217579442814420017698357 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164367358227778709294032049468795016747473249992111871620880613179170041610217579442814420017698357 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G007082E2AtanDown ^ 2)) * q11EdgeS000G007082E2AtanH2)) = q11EdgeS000G007082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082E2AtanDown ^ 2) 1 4 q11EdgeS000G007082E2AtanH2 q11EdgeS000G007082E2AtanH1 q11EdgeS000G007082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c9269e6fab85814c : q11EdgeS000G007082E2AtanH0 = N3.frac (198763622616096629406712744087809796633754650222704417001892942615224100550389347951583679931323645403850708093913235886177) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G007082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082E2AtanH0_exact : hsum (-q11EdgeS000G007082E2AtanDown ^ 2) 0 6 = q11EdgeS000G007082E2AtanH0 := by
  have hBridge1 : q11EdgeS000G007082E2AtanDown = N3.frac (35646229635) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35646229635 : Int) * (35646229635 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1270653687191152233225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082E2AtanDown * q11EdgeS000G007082E2AtanDown) = N3.frac (1270653687191152233225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082E2AtanDown ^ 2) = (q11EdgeS000G007082E2AtanDown * q11EdgeS000G007082E2AtanDown) := pow_two q11EdgeS000G007082E2AtanDown
  have hBridge8 : (q11EdgeS000G007082E2AtanDown ^ 2) = N3.frac (1270653687191152233225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082E2AtanDown ^ 2)) = N3.frac (-1270653687191152233225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1270653687191152233225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082E2AtanH0 = N3.frac (198763622616096629406712744087809796633754650222704417001892942615224100550389347951583679931323645403850708093913235886177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c9269e6fab85814c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082E2AtanH1 = N3.frac (164367358227778709294032049468795016747473249992111871620880613179170041610217579442814420017698357) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_470f0899ee9cb49d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1270653687191152233225 : Int) * (164367358227778709294032049468795016747473249992111871620880613179170041610217579442814420017698357 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-69617996595331996793032156422117689632695825145793486067827838405766344907424034899012271246967616713836147988321103775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082E2AtanDown ^ 2)) * q11EdgeS000G007082E2AtanH1) = N3.frac (-69617996595331996793032156422117689632695825145793486067827838405766344907424034899012271246967616713836147988321103775) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-69617996595331996793032156422117689632695825145793486067827838405766344907424034899012271246967616713836147988321103775 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198763622616096629406712744087809796633754650222704417001892942615224100550389347951583679931323645403850708093913235886177 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G007082E2AtanDown ^ 2)) * q11EdgeS000G007082E2AtanH1)) = N3.frac (198763622616096629406712744087809796633754650222704417001892942615224100550389347951583679931323645403850708093913235886177) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198763622616096629406712744087809796633754650222704417001892942615224100550389347951583679931323645403850708093913235886177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198763622616096629406712744087809796633754650222704417001892942615224100550389347951583679931323645403850708093913235886177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G007082E2AtanDown ^ 2)) * q11EdgeS000G007082E2AtanH1)) = q11EdgeS000G007082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082E2AtanDown ^ 2) 0 5 q11EdgeS000G007082E2AtanH1 q11EdgeS000G007082E2AtanH0 q11EdgeS000G007082E2AtanH1_exact hBridge33
theorem q11EdgeS000G007082E2AtanP0_exact : (q11EdgeS000G007082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G007082E2AtanP0 := by
  have hBridge1 : q11EdgeS000G007082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G007082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_35613ccbe9145b29 : q11EdgeS000G007082E2AtanP1 = N3.frac (1270653687191152233225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G007082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082E2AtanP1_exact : (q11EdgeS000G007082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G007082E2AtanP1 := by
  have hBridge1 : q11EdgeS000G007082E2AtanP1 = N3.frac (1270653687191152233225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_35613ccbe9145b29
  have hBridge2 : q11EdgeS000G007082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G007082E2AtanDown = N3.frac (35646229635) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35646229635 : Int) * (35646229635 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1270653687191152233225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082E2AtanDown * q11EdgeS000G007082E2AtanDown) = N3.frac (1270653687191152233225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082E2AtanDown ^ 2) = (q11EdgeS000G007082E2AtanDown * q11EdgeS000G007082E2AtanDown) := pow_two q11EdgeS000G007082E2AtanDown
  have hBridge10 : (q11EdgeS000G007082E2AtanDown ^ 2) = N3.frac (1270653687191152233225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1270653687191152233225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1270653687191152233225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082E2AtanP0 * (q11EdgeS000G007082E2AtanDown ^ 2)) = N3.frac (1270653687191152233225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1270653687191152233225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1270653687191152233225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082E2AtanP0 * (q11EdgeS000G007082E2AtanDown ^ 2)) = q11EdgeS000G007082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082E2AtanDown ^ 2) 0 q11EdgeS000G007082E2AtanP0 q11EdgeS000G007082E2AtanP1 q11EdgeS000G007082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bc0fe2a9ba0f0d25 : q11EdgeS000G007082E2AtanP2 = N3.frac (1614560792772470548887799477416904793900625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G007082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082E2AtanP2_exact : (q11EdgeS000G007082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G007082E2AtanP2 := by
  have hBridge1 : q11EdgeS000G007082E2AtanP2 = N3.frac (1614560792772470548887799477416904793900625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bc0fe2a9ba0f0d25
  have hBridge2 : q11EdgeS000G007082E2AtanP1 = N3.frac (1270653687191152233225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_35613ccbe9145b29
  have hBridge3 : q11EdgeS000G007082E2AtanDown = N3.frac (35646229635) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35646229635 : Int) * (35646229635 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1270653687191152233225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082E2AtanDown * q11EdgeS000G007082E2AtanDown) = N3.frac (1270653687191152233225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082E2AtanDown ^ 2) = (q11EdgeS000G007082E2AtanDown * q11EdgeS000G007082E2AtanDown) := pow_two q11EdgeS000G007082E2AtanDown
  have hBridge10 : (q11EdgeS000G007082E2AtanDown ^ 2) = N3.frac (1270653687191152233225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1270653687191152233225 : Int) * (1270653687191152233225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1614560792772470548887799477416904793900625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082E2AtanP1 * (q11EdgeS000G007082E2AtanDown ^ 2)) = N3.frac (1614560792772470548887799477416904793900625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1614560792772470548887799477416904793900625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1614560792772470548887799477416904793900625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082E2AtanP1 * (q11EdgeS000G007082E2AtanDown ^ 2)) = q11EdgeS000G007082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082E2AtanDown ^ 2) 1 q11EdgeS000G007082E2AtanP1 q11EdgeS000G007082E2AtanP2 q11EdgeS000G007082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9de0b03e8b0fef9c : q11EdgeS000G007082E2AtanP3 = N3.frac (2051547624530609556259180340016907722562033573575687827473265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G007082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082E2AtanP3_exact : (q11EdgeS000G007082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G007082E2AtanP3 := by
  have hBridge1 : q11EdgeS000G007082E2AtanP3 = N3.frac (2051547624530609556259180340016907722562033573575687827473265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9de0b03e8b0fef9c
  have hBridge2 : q11EdgeS000G007082E2AtanP2 = N3.frac (1614560792772470548887799477416904793900625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bc0fe2a9ba0f0d25
  have hBridge3 : q11EdgeS000G007082E2AtanDown = N3.frac (35646229635) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35646229635 : Int) * (35646229635 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1270653687191152233225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082E2AtanDown * q11EdgeS000G007082E2AtanDown) = N3.frac (1270653687191152233225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082E2AtanDown ^ 2) = (q11EdgeS000G007082E2AtanDown * q11EdgeS000G007082E2AtanDown) := pow_two q11EdgeS000G007082E2AtanDown
  have hBridge10 : (q11EdgeS000G007082E2AtanDown ^ 2) = N3.frac (1270653687191152233225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1614560792772470548887799477416904793900625 : Int) * (1270653687191152233225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2051547624530609556259180340016907722562033573575687827473265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082E2AtanP2 * (q11EdgeS000G007082E2AtanDown ^ 2)) = N3.frac (2051547624530609556259180340016907722562033573575687827473265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2051547624530609556259180340016907722562033573575687827473265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2051547624530609556259180340016907722562033573575687827473265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082E2AtanP2 * (q11EdgeS000G007082E2AtanDown ^ 2)) = q11EdgeS000G007082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082E2AtanDown ^ 2) 2 q11EdgeS000G007082E2AtanP2 q11EdgeS000G007082E2AtanP3 q11EdgeS000G007082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c993fb12c466ffba : q11EdgeS000G007082E2AtanP4 = N3.frac (2606806553558068587014631235689866038914467791908214947726344937123572608202375390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G007082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082E2AtanP4_exact : (q11EdgeS000G007082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G007082E2AtanP4 := by
  have hBridge1 : q11EdgeS000G007082E2AtanP4 = N3.frac (2606806553558068587014631235689866038914467791908214947726344937123572608202375390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c993fb12c466ffba
  have hBridge2 : q11EdgeS000G007082E2AtanP3 = N3.frac (2051547624530609556259180340016907722562033573575687827473265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9de0b03e8b0fef9c
  have hBridge3 : q11EdgeS000G007082E2AtanDown = N3.frac (35646229635) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35646229635 : Int) * (35646229635 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1270653687191152233225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082E2AtanDown * q11EdgeS000G007082E2AtanDown) = N3.frac (1270653687191152233225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082E2AtanDown ^ 2) = (q11EdgeS000G007082E2AtanDown * q11EdgeS000G007082E2AtanDown) := pow_two q11EdgeS000G007082E2AtanDown
  have hBridge10 : (q11EdgeS000G007082E2AtanDown ^ 2) = N3.frac (1270653687191152233225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2051547624530609556259180340016907722562033573575687827473265625 : Int) * (1270653687191152233225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2606806553558068587014631235689866038914467791908214947726344937123572608202375390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082E2AtanP3 * (q11EdgeS000G007082E2AtanDown ^ 2)) = N3.frac (2606806553558068587014631235689866038914467791908214947726344937123572608202375390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2606806553558068587014631235689866038914467791908214947726344937123572608202375390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2606806553558068587014631235689866038914467791908214947726344937123572608202375390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082E2AtanP3 * (q11EdgeS000G007082E2AtanDown ^ 2)) = q11EdgeS000G007082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082E2AtanDown ^ 2) 3 q11EdgeS000G007082E2AtanP3 q11EdgeS000G007082E2AtanP4 q11EdgeS000G007082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e651392f909c56ca : q11EdgeS000G007082E2AtanP5 = N3.frac (3312348359072619712987211882700261267334713194270507362102582332871068180122397844104043493042750478515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G007082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082E2AtanP5_exact : (q11EdgeS000G007082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G007082E2AtanP5 := by
  have hBridge1 : q11EdgeS000G007082E2AtanP5 = N3.frac (3312348359072619712987211882700261267334713194270507362102582332871068180122397844104043493042750478515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e651392f909c56ca
  have hBridge2 : q11EdgeS000G007082E2AtanP4 = N3.frac (2606806553558068587014631235689866038914467791908214947726344937123572608202375390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c993fb12c466ffba
  have hBridge3 : q11EdgeS000G007082E2AtanDown = N3.frac (35646229635) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35646229635 : Int) * (35646229635 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1270653687191152233225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082E2AtanDown * q11EdgeS000G007082E2AtanDown) = N3.frac (1270653687191152233225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082E2AtanDown ^ 2) = (q11EdgeS000G007082E2AtanDown * q11EdgeS000G007082E2AtanDown) := pow_two q11EdgeS000G007082E2AtanDown
  have hBridge10 : (q11EdgeS000G007082E2AtanDown ^ 2) = N3.frac (1270653687191152233225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2606806553558068587014631235689866038914467791908214947726344937123572608202375390625 : Int) * (1270653687191152233225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3312348359072619712987211882700261267334713194270507362102582332871068180122397844104043493042750478515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082E2AtanP4 * (q11EdgeS000G007082E2AtanDown ^ 2)) = N3.frac (3312348359072619712987211882700261267334713194270507362102582332871068180122397844104043493042750478515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3312348359072619712987211882700261267334713194270507362102582332871068180122397844104043493042750478515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3312348359072619712987211882700261267334713194270507362102582332871068180122397844104043493042750478515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082E2AtanP4 * (q11EdgeS000G007082E2AtanDown ^ 2)) = q11EdgeS000G007082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082E2AtanDown ^ 2) 4 q11EdgeS000G007082E2AtanP4 q11EdgeS000G007082E2AtanP5 q11EdgeS000G007082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_21a7c899c577c8ca : q11EdgeS000G007082E2AtanP6 = N3.frac (4208847655717186925111978010691962582446557667929366625665971070503396423168639940513286977785543057094544697724074101806640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G007082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082E2AtanP6_exact : (q11EdgeS000G007082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G007082E2AtanP6 := by
  have hBridge1 : q11EdgeS000G007082E2AtanP6 = N3.frac (4208847655717186925111978010691962582446557667929366625665971070503396423168639940513286977785543057094544697724074101806640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_21a7c899c577c8ca
  have hBridge2 : q11EdgeS000G007082E2AtanP5 = N3.frac (3312348359072619712987211882700261267334713194270507362102582332871068180122397844104043493042750478515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e651392f909c56ca
  have hBridge3 : q11EdgeS000G007082E2AtanDown = N3.frac (35646229635) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35646229635 : Int) * (35646229635 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1270653687191152233225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082E2AtanDown * q11EdgeS000G007082E2AtanDown) = N3.frac (1270653687191152233225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082E2AtanDown ^ 2) = (q11EdgeS000G007082E2AtanDown * q11EdgeS000G007082E2AtanDown) := pow_two q11EdgeS000G007082E2AtanDown
  have hBridge10 : (q11EdgeS000G007082E2AtanDown ^ 2) = N3.frac (1270653687191152233225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3312348359072619712987211882700261267334713194270507362102582332871068180122397844104043493042750478515625 : Int) * (1270653687191152233225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4208847655717186925111978010691962582446557667929366625665971070503396423168639940513286977785543057094544697724074101806640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082E2AtanP5 * (q11EdgeS000G007082E2AtanDown ^ 2)) = N3.frac (4208847655717186925111978010691962582446557667929366625665971070503396423168639940513286977785543057094544697724074101806640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4208847655717186925111978010691962582446557667929366625665971070503396423168639940513286977785543057094544697724074101806640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4208847655717186925111978010691962582446557667929366625665971070503396423168639940513286977785543057094544697724074101806640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082E2AtanP5 * (q11EdgeS000G007082E2AtanDown ^ 2)) = q11EdgeS000G007082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082E2AtanDown ^ 2) 5 q11EdgeS000G007082E2AtanP5 q11EdgeS000G007082E2AtanP6 q11EdgeS000G007082E2AtanP5_exact hBridge19
def q11EdgeS000G007082E2AtanSeries : QI := ⟨((111350843038826060951083211373380041201073040280927696908234427526537721165146037866689687172685435861773913662336435560419080544531862704057884665171937669385 : Rat) / (1001 * 2 ^ 520)), ((111350843041950931273054070302294664953405211656744255902300576319474900047314555573250622526372736213066551701802408504312905228980183252029257772110702104311 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS000G007082E2AtanShifted : QI := ⟨((111350843038826060951083211373380041201073040280927696908234427526537721165146037866689687172685435861773913662336435560419080544531862704057884665171937669385 : Rat) / (1001 * 2 ^ 520)), ((111350843041950931273054070302294664953405211656744255902300576319474900047314555573250622526372736213066551701802408504312905228980183252029257772110702104311 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS000G007082E2AtanPositive : QI := ⟨((504077933387192934632080761285829799653856775280552645170495492035239095790724483490119378595281807931554458551182513089813495981417618158964953630908329946746812252321343673 : Rat) / (95462799072265625 * 2 ^ 520)), ((504077933387490945490535467008008399446725807007916016592336437339303445982716114283993428465786180969057638438975220816075064880925665395904314333604944721075708441610295111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G007082E2AtanValue : QI := ⟨((1691475077449 : Rat) / 1099511627776), ((1691475077451 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3641cc0bf04f937f : q11EdgeS000G007082E2AtanSeries.lo = N3.frac (111350843038826060951083211373380041201073040280927696908234427526537721165146037866689687172685435861773913662336435560419080544531862704057884665171937669385) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ce9ad902e8383de9 : q11EdgeS000G007082E2AtanSeries.hi = N3.frac (111350843041950931273054070302294664953405211656744255902300576319474900047314555573250622526372736213066551701802408504312905228980183252029257772110702104311) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082E2AtanSeries_exact : atser q11EdgeS000G007082E2AtanRatio = q11EdgeS000G007082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G007082E2AtanRatio q11EdgeS000G007082E2AtanDown q11EdgeS000G007082E2AtanUp q11EdgeS000G007082E2AtanH0 q11EdgeS000G007082E2AtanP6 q11EdgeS000G007082E2AtanSeries
    q11EdgeS000G007082E2AtanDown_exact q11EdgeS000G007082E2AtanUp_exact q11EdgeS000G007082E2AtanH0_exact q11EdgeS000G007082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082E2AtanDown = N3.frac (35646229635) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G007082E2AtanUp = N3.frac (8911557409) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G007082E2AtanH0 = N3.frac (198763622616096629406712744087809796633754650222704417001892942615224100550389347951583679931323645403850708093913235886177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c9269e6fab85814c
  have hBridge7 : q11EdgeS000G007082E2AtanP6 = N3.frac (4208847655717186925111978010691962582446557667929366625665971070503396423168639940513286977785543057094544697724074101806640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_21a7c899c577c8ca
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (35646229635 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35646229635 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G007082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (35646229635 : Int) * (198763622616096629406712744087809796633754650222704417001892942615224100550389347951583679931323645403850708093913235886177 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (7085173734857859899181176286235056615009468254087625539178274062148155735205508585740068716750303693570974653972984352164588064255395 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G007082E2AtanDown * q11EdgeS000G007082E2AtanH0) = N3.frac (7085173734857859899181176286235056615009468254087625539178274062148155735205508585740068716750303693570974653972984352164588064255395) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (35646229635 : Int) * (4208847655717186925111978010691962582446557667929366625665971070503396423168639940513286977785543057094544697724074101806640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (150029550034426265748761116258196183462717614746280277698594289584430843947706973650169367378798611596372056200844007300755880086669921875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G007082E2AtanDown * q11EdgeS000G007082E2AtanP6) = N3.frac (150029550034426265748761116258196183462717614746280277698594289584430843947706973650169367378798611596372056200844007300755880086669921875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (150029550034426265748761116258196183462717614746280277698594289584430843947706973650169367378798611596372056200844007300755880086669921875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (150029550034426265748761116258196183462717614746280277698594289584430843947706973650169367378798611596372056200844007300755880086669921875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G007082E2AtanDown * q11EdgeS000G007082E2AtanP6) / (13 : Rat)) = N3.frac (150029550034426265748761116258196183462717614746280277698594289584430843947706973650169367378798611596372056200844007300755880086669921875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((7085173734857859899181176286235056615009468254087625539178274062148155735205508585740068716750303693570974653972984352164588064255395 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (150029550034426265748761116258196183462717614746280277698594289584430843947706973650169367378798611596372056200844007300755880086669921875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (111350843038826060951083211373380041201073040280927696908234427526537721165146037866689687172685435861773913662336435560419080544531862704057884665171937669385 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G007082E2AtanDown * q11EdgeS000G007082E2AtanH0) - ((q11EdgeS000G007082E2AtanDown * q11EdgeS000G007082E2AtanP6) / (13 : Rat))) = N3.frac (111350843038826060951083211373380041201073040280927696908234427526537721165146037866689687172685435861773913662336435560419080544531862704057884665171937669385) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((7085173734857859899181176286235056615009468254087625539178274062148155735205508585740068716750303693570974653972984352164588064255395 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (150029550034426265748761116258196183462717614746280277698594289584430843947706973650169367378798611596372056200844007300755880086669921875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (111350843038826060974187762078681686126382252184689909161492940197464883930729558462692037140632309803899996238671421746260377199461839828374290198519105638135 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G007082E2AtanDown * q11EdgeS000G007082E2AtanH0) + ((q11EdgeS000G007082E2AtanDown * q11EdgeS000G007082E2AtanP6) / (13 : Rat))) = N3.frac (111350843038826060974187762078681686126382252184689909161492940197464883930729558462692037140632309803899996238671421746260377199461839828374290198519105638135) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8911557409 : Int) * 1099511627776 - (35646229635 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G007082E2AtanUp - q11EdgeS000G007082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((111350843038826060974187762078681686126382252184689909161492940197464883930729558462692037140632309803899996238671421746260377199461839828374290198519105638135 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (111350843041950931273054070302294664953405211656744255902300576319474900047314555573250622526372736213066551701802408504312905228980183252029257772110702104311 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G007082E2AtanDown * q11EdgeS000G007082E2AtanH0) + ((q11EdgeS000G007082E2AtanDown * q11EdgeS000G007082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G007082E2AtanUp - q11EdgeS000G007082E2AtanDown)) = N3.frac (111350843041950931273054070302294664953405211656744255902300576319474900047314555573250622526372736213066551701802408504312905228980183252029257772110702104311) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G007082E2AtanSeries.lo = N3.frac (111350843038826060951083211373380041201073040280927696908234427526537721165146037866689687172685435861773913662336435560419080544531862704057884665171937669385) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3641cc0bf04f937f
  have hBridge52 : q11EdgeS000G007082E2AtanSeries.hi = N3.frac (111350843041950931273054070302294664953405211656744255902300576319474900047314555573250622526372736213066551701802408504312905228980183252029257772110702104311) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce9ad902e8383de9
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (111350843038826060951083211373380041201073040280927696908234427526537721165146037866689687172685435861773913662336435560419080544531862704057884665171937669385 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (111350843038826060951083211373380041201073040280927696908234427526537721165146037866689687172685435861773913662336435560419080544531862704057884665171937669385 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G007082E2AtanDown * q11EdgeS000G007082E2AtanH0) - ((q11EdgeS000G007082E2AtanDown * q11EdgeS000G007082E2AtanP6) / (13 : Rat))) = q11EdgeS000G007082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (111350843041950931273054070302294664953405211656744255902300576319474900047314555573250622526372736213066551701802408504312905228980183252029257772110702104311 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (111350843041950931273054070302294664953405211656744255902300576319474900047314555573250622526372736213066551701802408504312905228980183252029257772110702104311 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G007082E2AtanDown * q11EdgeS000G007082E2AtanH0) + ((q11EdgeS000G007082E2AtanDown * q11EdgeS000G007082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G007082E2AtanUp - q11EdgeS000G007082E2AtanDown)) = q11EdgeS000G007082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b1dc9b2b4e9f52fd : q11EdgeS000G007082E2AtanShifted.lo = N3.frac (111350843038826060951083211373380041201073040280927696908234427526537721165146037866689687172685435861773913662336435560419080544531862704057884665171937669385) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_593750b37006e439 : q11EdgeS000G007082E2AtanShifted.hi = N3.frac (111350843041950931273054070302294664953405211656744255902300576319474900047314555573250622526372736213066551701802408504312905228980183252029257772110702104311) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082E2AtanShifted_exact : atanS q11EdgeS000G007082E2AtanReduced = q11EdgeS000G007082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G007082E2AtanReduced q11EdgeS000G007082E2AtanRatio q11EdgeS000G007082E2AtanIndex q11EdgeS000G007082E2AtanSeries q11EdgeS000G007082E2AtanShifted
    q11EdgeS000G007082E2AtanIndex_exact q11EdgeS000G007082E2AtanRatio_exact q11EdgeS000G007082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082E2AtanSeries.lo = N3.frac (111350843038826060951083211373380041201073040280927696908234427526537721165146037866689687172685435861773913662336435560419080544531862704057884665171937669385) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3641cc0bf04f937f
  have hBridge5 : q11EdgeS000G007082E2AtanSeries.hi = N3.frac (111350843041950931273054070302294664953405211656744255902300576319474900047314555573250622526372736213066551701802408504312905228980183252029257772110702104311) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce9ad902e8383de9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (111350843038826060951083211373380041201073040280927696908234427526537721165146037866689687172685435861773913662336435560419080544531862704057884665171937669385 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (111350843038826060951083211373380041201073040280927696908234427526537721165146037866689687172685435861773913662336435560419080544531862704057884665171937669385 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G007082E2AtanSeries.lo) = N3.frac (111350843038826060951083211373380041201073040280927696908234427526537721165146037866689687172685435861773913662336435560419080544531862704057884665171937669385) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (111350843041950931273054070302294664953405211656744255902300576319474900047314555573250622526372736213066551701802408504312905228980183252029257772110702104311 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (111350843041950931273054070302294664953405211656744255902300576319474900047314555573250622526372736213066551701802408504312905228980183252029257772110702104311 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G007082E2AtanSeries.hi) = N3.frac (111350843041950931273054070302294664953405211656744255902300576319474900047314555573250622526372736213066551701802408504312905228980183252029257772110702104311) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G007082E2AtanShifted.lo = N3.frac (111350843038826060951083211373380041201073040280927696908234427526537721165146037866689687172685435861773913662336435560419080544531862704057884665171937669385) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1dc9b2b4e9f52fd
  have hBridge17 : q11EdgeS000G007082E2AtanShifted.hi = N3.frac (111350843041950931273054070302294664953405211656744255902300576319474900047314555573250622526372736213066551701802408504312905228980183252029257772110702104311) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_593750b37006e439
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (111350843038826060951083211373380041201073040280927696908234427526537721165146037866689687172685435861773913662336435560419080544531862704057884665171937669385 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (111350843038826060951083211373380041201073040280927696908234427526537721165146037866689687172685435861773913662336435560419080544531862704057884665171937669385 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G007082E2AtanSeries.lo) = q11EdgeS000G007082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (111350843041950931273054070302294664953405211656744255902300576319474900047314555573250622526372736213066551701802408504312905228980183252029257772110702104311 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (111350843041950931273054070302294664953405211656744255902300576319474900047314555573250622526372736213066551701802408504312905228980183252029257772110702104311 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G007082E2AtanSeries.hi) = q11EdgeS000G007082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G007082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d47617fa100bb986 : q11EdgeS000G007082E2AtanPositive.lo = N3.frac (504077933387192934632080761285829799653856775280552645170495492035239095790724483490119378595281807931554458551182513089813495981417618158964953630908329946746812252321343673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c53a5b128c3bdadd : q11EdgeS000G007082E2AtanPositive.hi = N3.frac (504077933387490945490535467008008399446725807007916016592336437339303445982716114283993428465786180969057638438975220816075064880925665395904314333604944721075708441610295111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082E2AtanPositive_exact : atanP q11EdgeS000G007082E2AtanMagnitude = q11EdgeS000G007082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G007082E2AtanMagnitude q11EdgeS000G007082E2AtanReduced q11EdgeS000G007082E2AtanShifted q11EdgeS000G007082E2AtanPositive
    q11EdgeS000G007082E2AtanReduced_exact q11EdgeS000G007082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082E2AtanMagnitude = N3.frac (2031644237017267674169) (65866021950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (65866021950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65866021949999999999 rfl
  have hInt7 : (1 : Int) * 65866021950000000000 < (2031644237017267674169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1965778215067267674168 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G007082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G007082E2AtanShifted.lo = N3.frac (111350843038826060951083211373380041201073040280927696908234427526537721165146037866689687172685435861773913662336435560419080544531862704057884665171937669385) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1dc9b2b4e9f52fd
  have hBridge24 : q11EdgeS000G007082E2AtanShifted.hi = N3.frac (111350843041950931273054070302294664953405211656744255902300576319474900047314555573250622526372736213066551701802408504312905228980183252029257772110702104311) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_593750b37006e439
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (111350843041950931273054070302294664953405211656744255902300576319474900047314555573250622526372736213066551701802408504312905228980183252029257772110702104311 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (504077933387192934632080761285829799653856775280552645170495492035239095790724483490119378595281807931554458551182513089813495981417618158964953630908329946746812252321343673 : Int) * 100000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G007082E2AtanShifted.hi) = N3.frac (504077933387192934632080761285829799653856775280552645170495492035239095790724483490119378595281807931554458551182513089813495981417618158964953630908329946746812252321343673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (111350843038826060951083211373380041201073040280927696908234427526537721165146037866689687172685435861773913662336435560419080544531862704057884665171937669385 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (504077933387490945490535467008008399446725807007916016592336437339303445982716114283993428465786180969057638438975220816075064880925665395904314333604944721075708441610295111 : Int) * 200000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G007082E2AtanShifted.lo) = N3.frac (504077933387490945490535467008008399446725807007916016592336437339303445982716114283993428465786180969057638438975220816075064880925665395904314333604944721075708441610295111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G007082E2AtanPositive.lo = N3.frac (504077933387192934632080761285829799653856775280552645170495492035239095790724483490119378595281807931554458551182513089813495981417618158964953630908329946746812252321343673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d47617fa100bb986
  have hBridge46 : q11EdgeS000G007082E2AtanPositive.hi = N3.frac (504077933387490945490535467008008399446725807007916016592336437339303445982716114283993428465786180969057638438975220816075064880925665395904314333604944721075708441610295111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c53a5b128c3bdadd
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (504077933387192934632080761285829799653856775280552645170495492035239095790724483490119378595281807931554458551182513089813495981417618158964953630908329946746812252321343673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (504077933387192934632080761285829799653856775280552645170495492035239095790724483490119378595281807931554458551182513089813495981417618158964953630908329946746812252321343673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G007082E2AtanShifted.hi) = q11EdgeS000G007082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (504077933387490945490535467008008399446725807007916016592336437339303445982716114283993428465786180969057638438975220816075064880925665395904314333604944721075708441610295111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (504077933387490945490535467008008399446725807007916016592336437339303445982716114283993428465786180969057638438975220816075064880925665395904314333604944721075708441610295111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G007082E2AtanShifted.lo) = q11EdgeS000G007082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G007082E2AtanValue_exact : atanI q11EdgeS000G007082E2AtanArgument = q11EdgeS000G007082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G007082E2AtanArgument q11EdgeS000G007082E2AtanMagnitude q11EdgeS000G007082E2AtanPositive q11EdgeS000G007082E2AtanValue
    q11EdgeS000G007082E2AtanMagnitude_exact q11EdgeS000G007082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082E2AtanArgument = N3.frac (2031644237017267674169) (65866021950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (65866021950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65866021949999999999 rfl
  have hInt7 : (0 : Int) * 65866021950000000000 ≤ (2031644237017267674169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2031644237017267674169 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G007082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G007082E2AtanPositive.lo = N3.frac (504077933387192934632080761285829799653856775280552645170495492035239095790724483490119378595281807931554458551182513089813495981417618158964953630908329946746812252321343673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d47617fa100bb986
  have hBridge10 : q11EdgeS000G007082E2AtanPositive.hi = N3.frac (504077933387490945490535467008008399446725807007916016592336437339303445982716114283993428465786180969057638438975220816075064880925665395904314333604944721075708441610295111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c53a5b128c3bdadd
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1691475077449 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (504077933387192934632080761285829799653856775280552645170495492035239095790724483490119378595281807931554458551182513089813495981417618158964953630908329946746812252321343673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 117829199747423028667496050103252724860653806338471227197489163012431308829425626668367064212343482110891819465122820038958366548989047129140987940134352888901416527748661248 rfl
  have hInt13 : (504077933387192934632080761285829799653856775280552645170495492035239095790724483490119378595281807931554458551182513089813495981417618158964953630908329946746812252321343673 : Int) * 1099511627776 < ((1691475077449 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 209837200102980772520824238549189950276232062470439558229788302933991684190682296275448272029479524019911937616045943069064280831254080715497197671562184711098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G007082E2AtanPositive.lo) = N3.frac (1691475077449) 1099511627776 := root129_rdn_cert (1691475077449 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1691475077451 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (504077933387490945490535467008008399446725807007916016592336437339303445982716114283993428465786180969057638438975220816075064880925665395904314333604944721075708441610295111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 117829203971475848038829644700695561458057490197177771608588645314424409350581405968216936561967289183193166148423500780605702267041561711264905535613362367319828135344603135 rfl
  have hInt17 : (504077933387490945490535467008008399446725807007916016592336437339303445982716114283993428465786180969057638438975220816075064880925665395904314333604944721075708441610295111 : Int) * 1099511627776 ≤ (1691475077451 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 209837195878927953149490643951747113678828378611733013818688820631998583669526516975598399679855716947610590932745262327416945113201566133373280076083175232680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G007082E2AtanPositive.hi) = N3.frac (1691475077451) 1099511627776 := root129_rup_cert (1691475077451 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G007082E2AtanValue.lo = N3.frac (1691475077449) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G007082E2AtanValue.hi = N3.frac (1691475077451) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1691475077449 : Int) * 1099511627776 = (1691475077449 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G007082E2AtanPositive.lo) = q11EdgeS000G007082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1691475077451 : Int) * 1099511627776 = (1691475077451 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G007082E2AtanPositive.hi) = q11EdgeS000G007082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G007082E2 : EV := ⟨⟨((-826585572989 : Rat) / 1099511627776), ((-826585572981 : Rat) / 1099511627776)⟩, ⟨((-1979341524593 : Rat) / 2199023255552), ((-123708845285 : Rat) / 137438953472)⟩, ⟨((1691475077449 : Rat) / 1099511627776), ((1691475077451 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G007082E2AtU_exact : edge q11EdgeS000G007082E2U q11EdgeS000G007082Y = q11EdgeS000G007082E2 := by
  refine q11Edge082_exact q11EdgeS000G007082E2U q11EdgeS000G007082Y q11EdgeS000G007082E2LogArgument q11EdgeS000G007082E2AtanArgument q11EdgeS000G007082E2LogValue q11EdgeS000G007082E2AtanValue q11EdgeS000G007082E2
    q11EdgeS000G007082E2LogArgument_exact q11EdgeS000G007082E2AtanArgument_exact q11EdgeS000G007082E2LogValue_exact q11EdgeS000G007082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082E2U = N3.frac (2031644237017267674169) (5000165455763525405000) := rfl
  have hBridge5 : q11EdgeS000G007082Y = N3.frac (13173204390000000) (1000033091152705081) := rfl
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
  have hInt17 : 0 < (5000165455763525405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000165455763525404999 rfl
  have hInt18 : (0 : Int) * 5000165455763525405000 ≤ (2031644237017267674169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2031644237017267674169 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G007082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000033091152705081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000033091152705080 rfl
  have hInt22 : (0 : Int) * 1000033091152705081 ≤ (13173204390000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13173204390000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G007082E2LogValue.lo = N3.frac (-1979341524593) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G007082E2LogValue.hi = N3.frac (-123708845285) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1979341524593 : Int) * (2199023255552 : Int) = (-1979341524593 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082E2LogValue.lo) = N3.frac (-1979341524593) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-123708845285 : Int) * (137438953472 : Int) = (-123708845285 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082E2LogValue.hi) = N3.frac (-123708845285) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G007082E2AtanValue.lo = N3.frac (1691475077449) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G007082E2AtanValue.hi = N3.frac (1691475077451) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1979341524593 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4178364780145 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4178364780145) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2199096023766351495591951859712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2031644237017267674169 : Int) * (-4178364780145 : Int) * (2199096023766351495591951859712000 : Int) = (-1697790145147502383189553836114901 : Int) * 5000165455763525405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G007082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082E2LogValue.lo) - (1 : Rat))) = N3.frac (-1697790145147502383189553836114901) (2199096023766351495591951859712000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8590218842837310529656061952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (13173204390000000 : Int) * (1691475077449 : Int) * (8590218842837310529656061952 : Int) = (174079272779896537508671875 : Int) * 1000033091152705081 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G007082Y * q11EdgeS000G007082E2AtanValue.lo) = N3.frac (174079272779896537508671875) (8590218842837310529656061952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2199096023766351495591951859712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8590218842837310529656061952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2199096023766351495591951859712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1697790145147502383189553836114901 : Int) * 8590218842837310529656061952 + (174079272779896537508671875 : Int) * 2199096023766351495591951859712000) * (2199096023766351495591951859712000 : Int) = (-1653225851315848869587333836114901 : Int) * 2199096023766351495591951859712000 * 8590218842837310529656061952 := rfl
  have hBridge57 : ((q11EdgeS000G007082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082E2AtanValue.lo)) = N3.frac (-1653225851315848869587333836114901) (2199096023766351495591951859712000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-123708845285 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-261147798757 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082E2LogValue.hi) - (1 : Rat)) = N3.frac (-261147798757) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687217507426984842372484956160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2031644237017267674169 : Int) * (-261147798757 : Int) * (687217507426984842372484956160000 : Int) = (-530559420354404228507887459207933 : Int) * 5000165455763525405000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS000G007082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082E2LogValue.hi) - (1 : Rat))) = N3.frac (-530559420354404228507887459207933) (687217507426984842372484956160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8590218842837310529656061952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (13173204390000000 : Int) * (1691475077451 : Int) * (8590218842837310529656061952 : Int) = (174079272780102368827265625 : Int) * 1000033091152705081 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G007082Y * q11EdgeS000G007082E2AtanValue.hi) = N3.frac (174079272780102368827265625) (8590218842837310529656061952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687217507426984842372484956160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8590218842837310529656061952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687217507426984842372484956160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-530559420354404228507887459207933 : Int) * 8590218842837310529656061952 + (174079272780102368827265625 : Int) * 687217507426984842372484956160000) * (687217507426984842372484956160000 : Int) = (-516633078531996039001706209207933 : Int) * 687217507426984842372484956160000 * 8590218842837310529656061952 := rfl
  have hBridge77 : ((q11EdgeS000G007082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082E2AtanValue.hi)) = N3.frac (-516633078531996039001706209207933) (687217507426984842372484956160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2199096023766351495591951859712000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-826585572989 : Int) * 2199096023766351495591951859712000 ≤ (-1653225851315848869587333836114901 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1088870734671668158330450240077824 rfl
  have hInt80 : (-1653225851315848869587333836114901 : Int) * 1099511627776 < ((-826585572989 : Int)+1) * 2199096023766351495591951859712000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1110225289094683337261501619634175 rfl
  have hBridge81 : (rdn ((q11EdgeS000G007082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082E2AtanValue.lo))) = N3.frac (-826585572989) 1099511627776 := root129_rdn_cert (-826585572989 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687217507426984842372484956160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-826585572981 : Int)-1) * 687217507426984842372484956160000 < (-516633078531996039001706209207933 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155101119939053631147937986772991 rfl
  have hInt84 : (-516633078531996039001706209207933 : Int) * 1099511627776 ≤ (-826585572981 : Int) * 687217507426984842372484956160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 532116387487931211224546969387008 rfl
  have hBridge85 : (rup ((q11EdgeS000G007082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082E2AtanValue.hi))) = N3.frac (-826585572981) 1099511627776 := root129_rup_cert (-826585572981 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G007082E2.g.lo = N3.frac (-826585572989) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-826585572989 : Int) * 1099511627776 = (-826585572989 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G007082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082E2AtanValue.lo))) = q11EdgeS000G007082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G007082E2.g.hi = N3.frac (-826585572981) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-826585572981 : Int) * 1099511627776 = (-826585572981 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G007082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082E2AtanValue.hi))) = q11EdgeS000G007082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G007082E2.l.lo = N3.frac (-1979341524593) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1979341524593 : Int) * 2199023255552 = (-1979341524593 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082E2LogValue.lo) = q11EdgeS000G007082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G007082E2.l.hi = N3.frac (-123708845285) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-123708845285 : Int) * 137438953472 = (-123708845285 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082E2LogValue.hi) = q11EdgeS000G007082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G007082E2.a.lo = N3.frac (1691475077449) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1691475077449 : Int) * 1099511627776 = (1691475077449 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G007082E2AtanValue.lo = q11EdgeS000G007082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G007082E2.a.hi = N3.frac (1691475077451) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1691475077451 : Int) * 1099511627776 = (1691475077451 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G007082E2AtanValue.hi = q11EdgeS000G007082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G007082E2_exact : edge (q11EdgeS000G007082X - 2) q11EdgeS000G007082Y = q11EdgeS000G007082E2 := by
  rw [q11EdgeS000G007082E2U_exact]
  exact q11EdgeS000G007082E2AtU_exact

end Li2Lean.P0.Q11Data
end
