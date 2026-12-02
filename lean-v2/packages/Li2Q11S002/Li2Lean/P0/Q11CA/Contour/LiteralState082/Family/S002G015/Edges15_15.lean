/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G015.Coordinates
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
def q11EdgeS002G015082E2U : Rat := ((1974111700194942141929 : Rat) / 5026922286208286605000)
def q11EdgeS002G015082E2LogArgument : Rat := ((4603032810370944052850701377299866379841041 : Rat) / 25269947671577546949142941369822426025000000)
def q11EdgeS002G015082E2AtanArgument : Rat := ((1974111700194942141929 : Rat) / 840187958450000000000)
theorem q11EdgeS002G015082E2U_exact : q11EdgeS002G015082X - 2 = q11EdgeS002G015082E2U := by
  have hBridge1 : q11EdgeS002G015082X = N3.frac (12027956272611515351929) (5026922286208286605000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027956272611515351929 : Int) * 1 - (2 : Int) * 5026922286208286605000) * (5026922286208286605000 : Int) = (1974111700194942141929 : Int) * 5026922286208286605000 * 1 := rfl
  have hBridge7 : (q11EdgeS002G015082X - (2 : Rat)) = N3.frac (1974111700194942141929) (5026922286208286605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G015082E2U = N3.frac (1974111700194942141929) (5026922286208286605000) := rfl
  have hInt9 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1974111700194942141929 : Int) * 5026922286208286605000 = (1974111700194942141929 : Int) * 5026922286208286605000 := rfl
  have hBridge12 : (q11EdgeS002G015082X - (2 : Rat)) = q11EdgeS002G015082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G015082E2LogArgument_exact : q11EdgeS002G015082E2U ^ 2 + q11EdgeS002G015082Y ^ 2 = q11EdgeS002G015082E2LogArgument := by
  have hBridge1 : q11EdgeS002G015082E2U = N3.frac (1974111700194942141929) (5026922286208286605000) := rfl
  have hInt2 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1974111700194942141929 : Int) * (1974111700194942141929 : Int) * (25269947671577546949142941369822426025000000 : Int) = (3897117004846565126448201377299866379841041 : Int) * 5026922286208286605000 * 5026922286208286605000 := rfl
  have hBridge6 : (q11EdgeS002G015082E2U * q11EdgeS002G015082E2U) = N3.frac (3897117004846565126448201377299866379841041) (25269947671577546949142941369822426025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082E2U ^ 2) = (q11EdgeS002G015082E2U * q11EdgeS002G015082E2U) := pow_two q11EdgeS002G015082E2U
  have hBridge8 : (q11EdgeS002G015082E2U ^ 2) = N3.frac (3897117004846565126448201377299866379841041) (25269947671577546949142941369822426025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082Y = N3.frac (168037591690000000) (1005384457241657321) := rfl
  have hInt10 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1010797906863101877965717654792897041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (168037591690000000 : Int) * (168037591690000000 : Int) * (1010797906863101877965717654792897041 : Int) = (28236632220975157056100000000000000 : Int) * 1005384457241657321 * 1005384457241657321 := rfl
  have hBridge14 : (q11EdgeS002G015082Y * q11EdgeS002G015082Y) = N3.frac (28236632220975157056100000000000000) (1010797906863101877965717654792897041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G015082Y ^ 2) = (q11EdgeS002G015082Y * q11EdgeS002G015082Y) := pow_two q11EdgeS002G015082Y
  have hBridge16 : (q11EdgeS002G015082Y ^ 2) = N3.frac (28236632220975157056100000000000000) (1010797906863101877965717654792897041) := hBridge15.trans hBridge14
  have hInt17 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1010797906863101877965717654792897041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3897117004846565126448201377299866379841041 : Int) * 1010797906863101877965717654792897041 + (28236632220975157056100000000000000 : Int) * 25269947671577546949142941369822426025000000) * (25269947671577546949142941369822426025000000 : Int) = (4603032810370944052850701377299866379841041 : Int) * 25269947671577546949142941369822426025000000 * 1010797906863101877965717654792897041 := rfl
  have hBridge21 : ((q11EdgeS002G015082E2U ^ 2) + (q11EdgeS002G015082Y ^ 2)) = N3.frac (4603032810370944052850701377299866379841041) (25269947671577546949142941369822426025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G015082E2LogArgument = N3.frac (4603032810370944052850701377299866379841041) (25269947671577546949142941369822426025000000) := rfl
  have hInt23 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4603032810370944052850701377299866379841041 : Int) * 25269947671577546949142941369822426025000000 = (4603032810370944052850701377299866379841041 : Int) * 25269947671577546949142941369822426025000000 := rfl
  have hBridge26 : ((q11EdgeS002G015082E2U ^ 2) + (q11EdgeS002G015082Y ^ 2)) = q11EdgeS002G015082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G015082E2AtanArgument_exact : q11EdgeS002G015082E2U / q11EdgeS002G015082Y = q11EdgeS002G015082E2AtanArgument := by
  have hBridge1 : q11EdgeS002G015082E2U = N3.frac (1974111700194942141929) (5026922286208286605000) := rfl
  have hBridge2 : q11EdgeS002G015082Y = N3.frac (168037591690000000) (1005384457241657321) := rfl
  have hInt3 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (168037591690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1974111700194942141929 : Int) * 1005384457241657321 * (840187958450000000000 : Int) = (1974111700194942141929 : Int) * 5026922286208286605000 * (168037591690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G015082E2U / q11EdgeS002G015082Y) = N3.frac (1974111700194942141929) (840187958450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G015082E2AtanArgument = N3.frac (1974111700194942141929) (840187958450000000000) := rfl
  have hInt10 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1974111700194942141929 : Int) * 840187958450000000000 = (1974111700194942141929 : Int) * 840187958450000000000 := rfl
  have hBridge13 : (q11EdgeS002G015082E2U / q11EdgeS002G015082Y) = q11EdgeS002G015082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G015082E2LogK : Int := -2
def q11EdgeS002G015082E2LogDown : Rat := ((50070227329 : Rat) / 68719476736)
def q11EdgeS002G015082E2LogUp : Rat := ((801123637265 : Rat) / 1099511627776)
def q11EdgeS002G015082E2LogY : Rat := ((-18649249407 : Rat) / 118789704065)
theorem q11EdgeS002G015082E2LogK_exact : logRed q11EdgeS002G015082E2LogArgument = q11EdgeS002G015082E2LogK := by
  have hBridge1 : q11EdgeS002G015082E2LogArgument = N3.frac (4603032810370944052850701377299866379841041) (25269947671577546949142941369822426025000000) := rfl
  have hInt2 : (25269947671577546949142941369822426025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11113280976582221344217063007489009358736561 : Int) * 4603032810370944052850701377299866379841041 + (-2024333316036729693365182098856140485871111 : Int) * 25269947671577546949142941369822426025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G015082E2LogArgument.num = (4603032810370944052850701377299866379841041 : Int) ∧ q11EdgeS002G015082E2LogArgument.den = (25269947671577546949142941369822426025000000 : Nat) := N3.canonical hInt2 (11113280976582221344217063007489009358736561) (-2024333316036729693365182098856140485871111) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4603032810370944052850701377299866379841041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4603032810370944052850701377299866379841041 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4603032810370944052850701377299866379841041 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25269947671577546949142941369822426025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25269947671577546949142941369822426025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25269947671577546949142941369822426025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3158743458947193368642867671227803253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4603032810370944052850701377299866379841041 : Int) * 8 * (3158743458947193368642867671227803253125000 : Int) = (4603032810370944052850701377299866379841041 : Int) * 25269947671577546949142941369822426025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G015082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4603032810370944052850701377299866379841041) (3158743458947193368642867671227803253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt41 : 0 < (3158743458947193368642867671227803253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3158743458947193368642867671227803253124999 rfl
  have hInt42 : (4 : Int) * 3158743458947193368642867671227803253125000 < (4603032810370944052850701377299866379841041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1174124595324058683980633446988386127023122 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G015082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS002G015082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G015082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4603032810370944052850701377299866379841041 : Int) - (Nat.log2 25269947671577546949142941369822426025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS002G015082E2LogArgument (-3) he hBridge43
theorem q11EdgeS002G015082E2LogDown_exact : rdn (q11EdgeS002G015082E2LogArgument / pow2z q11EdgeS002G015082E2LogK) = q11EdgeS002G015082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS002G015082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G015082E2LogK]
  have hBridge9 : pow2z q11EdgeS002G015082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G015082E2LogArgument = N3.frac (4603032810370944052850701377299866379841041) (25269947671577546949142941369822426025000000) := rfl
  have hInt11 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6317486917894386737285735342455606506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4603032810370944052850701377299866379841041 : Int) * 4 * (6317486917894386737285735342455606506250000 : Int) = (4603032810370944052850701377299866379841041 : Int) * 25269947671577546949142941369822426025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS002G015082E2LogArgument / pow2z q11EdgeS002G015082E2LogK) = N3.frac (4603032810370944052850701377299866379841041) (6317486917894386737285735342455606506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6317486917894386737285735342455606506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (801123637264 : Int) * 6317486917894386737285735342455606506250000 ≤ (4603032810370944052850701377299866379841041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6004598740671340047351093230175953140354816 rfl
  have hInt19 : (4603032810370944052850701377299866379841041 : Int) * 1099511627776 < ((801123637264 : Int)+1) * 6317486917894386737285735342455606506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312888177223046689934642112279653365895183 rfl
  have hBridge20 : (rdn (q11EdgeS002G015082E2LogArgument / pow2z q11EdgeS002G015082E2LogK)) = N3.frac (801123637264) 1099511627776 := root129_rdn_cert (801123637264 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS002G015082E2LogDown = N3.frac (50070227329) (68719476736) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (801123637264 : Int) * 68719476736 = (50070227329 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS002G015082E2LogArgument / pow2z q11EdgeS002G015082E2LogK)) = q11EdgeS002G015082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS002G015082E2LogUp_exact : rup (q11EdgeS002G015082E2LogArgument / pow2z q11EdgeS002G015082E2LogK) = q11EdgeS002G015082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS002G015082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G015082E2LogK]
  have hBridge16 : pow2z q11EdgeS002G015082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS002G015082E2LogArgument = N3.frac (4603032810370944052850701377299866379841041) (25269947671577546949142941369822426025000000) := rfl
  have hInt18 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6317486917894386737285735342455606506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4603032810370944052850701377299866379841041 : Int) * 4 * (6317486917894386737285735342455606506250000 : Int) = (4603032810370944052850701377299866379841041 : Int) * 25269947671577546949142941369822426025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G015082E2LogArgument / pow2z q11EdgeS002G015082E2LogK) = N3.frac (4603032810370944052850701377299866379841041) (6317486917894386737285735342455606506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6317486917894386737285735342455606506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((801123637265 : Int)-1) * 6317486917894386737285735342455606506250000 < (4603032810370944052850701377299866379841041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6004598740671340047351093230175953140354815 rfl
  have hInt26 : (4603032810370944052850701377299866379841041 : Int) * 1099511627776 ≤ (801123637265 : Int) * 6317486917894386737285735342455606506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 312888177223046689934642112279653365895184 rfl
  have hBridge27 : (rup (q11EdgeS002G015082E2LogArgument / pow2z q11EdgeS002G015082E2LogK)) = N3.frac (801123637265) 1099511627776 := root129_rup_cert (801123637265 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS002G015082E2LogUp = N3.frac (801123637265) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (801123637265 : Int) * 1099511627776 = (801123637265 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS002G015082E2LogArgument / pow2z q11EdgeS002G015082E2LogK)) = q11EdgeS002G015082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS002G015082E2LogY_exact : logCoordinate q11EdgeS002G015082E2LogDown = q11EdgeS002G015082E2LogY := by
  have hBridge1 : q11EdgeS002G015082E2LogDown = N3.frac (50070227329) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((50070227329 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-18649249407 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS002G015082E2LogDown - (1 : Rat)) = N3.frac (-18649249407) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((50070227329 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (118789704065 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS002G015082E2LogDown + (1 : Rat)) = N3.frac (118789704065) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (118789704065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (118789704065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-18649249407 : Int) * 68719476736 * (118789704065 : Int) = (-18649249407 : Int) * 68719476736 * (118789704065 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G015082E2LogDown - (1 : Rat)) / (q11EdgeS002G015082E2LogDown + (1 : Rat))) = N3.frac (-18649249407) (118789704065) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G015082E2LogDown = ((q11EdgeS002G015082E2LogDown - (1 : Rat)) / (q11EdgeS002G015082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G015082E2LogDown = N3.frac (-18649249407) (118789704065) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G015082E2LogY = N3.frac (-18649249407) (118789704065) := rfl
  have hInt23 : (118789704065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (118789704065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-18649249407 : Int) * 118789704065 = (-18649249407 : Int) * 118789704065 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G015082E2LogDown = q11EdgeS002G015082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G015082E2LogH0 : Rat := ((43439563268940678972990786701418480741833563088420683582339189394964662944809351595854132058112927536478236416668 : Rat) / 43080301010637608919558292272143507843868308050395748136745655539412296807858141817485595578196164791409892578125)
def q11EdgeS002G015082E2LogH1 : Rat := ((3098918367699941464475000839603384320974464548240815613511383274164803977213336580241719021 : Rat) / 9158880298463114580915807780053677160548251721465791770530652833136145458186492206777734375)
def q11EdgeS002G015082E2LogH2 : Rat := ((44047339982925508674203804149493989545360166946931747969849916473568 : Rat) / 216353301866727786900216338311502205918093308301416340374356204578125)
def q11EdgeS002G015082E2LogH3 : Rat := ((2233156653966252664810230231728527932780343607 : Rat) / 15332251226110054652697406205245719050562498125)
def q11EdgeS002G015082E2LogH4 : Rat := ((158351082241353461431316 : Rat) / 1396988385393177474898275)
def q11EdgeS002G015082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G015082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G015082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G015082E2LogP1 : Rat := ((347794503444489851649 : Rat) / 14110993791850277524225)
def q11EdgeS002G015082E2LogP2 : Rat := ((120961016626199263283186599112950028019201 : Rat) / 199120145793637073411654626042152195461850625)
def q11EdgeS002G015082E2LogP3 : Rat := ((42069576713649653888033564518205399974474079201108045813512449 : Rat) / 2809783141126334894808004393655872804131081925992420004861768890625)
def q11EdgeS002G015082E2LogP4 : Rat := ((14631567543243654602497010828979916685068213456496701693908184604336290975624678401 : Rat) / 39648832460879283900068431948284316712330094032319444894072090186736560425049749812890625)
def q11EdgeS002G015082E2LogP5 : Rat := ((5088778768316941147067805866775180528803936497546532539495739643280447946539113876872940480563824533249 : Rat) / 559484428709579336617640159378487114855432572083061664113579942070289568933222621006306436080469672615712890625)
def q11EdgeS002G015082E2LogP6 : Rat := ((1769849284865653212528475560609191045817474129891012109148923540806933230493196168326864938693447079548764064906914677977601 : Rat) / 7894881300157773196119038859942547056876787326028583504759063604156499075133915634242119295914853641226312294754921745849043212890625)
theorem q11EdgeS002G015082E2LogH6_exact : hsum (q11EdgeS002G015082E2LogY ^ 2) 6 0 = q11EdgeS002G015082E2LogH6 := by
  have hBridge1 : q11EdgeS002G015082E2LogY = N3.frac (-18649249407) (118789704065) := rfl
  have hInt2 : (118789704065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (118789704065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14110993791850277524225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18649249407 : Int) * (-18649249407 : Int) * (14110993791850277524225 : Int) = (347794503444489851649 : Int) * 118789704065 * 118789704065 := rfl
  have hBridge6 : (q11EdgeS002G015082E2LogY * q11EdgeS002G015082E2LogY) = N3.frac (347794503444489851649) (14110993791850277524225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082E2LogY ^ 2) = (q11EdgeS002G015082E2LogY * q11EdgeS002G015082E2LogY) := pow_two q11EdgeS002G015082E2LogY
  have hBridge8 : (q11EdgeS002G015082E2LogY ^ 2) = N3.frac (347794503444489851649) (14110993791850277524225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G015082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G015082E2LogH5_exact : hsum (q11EdgeS002G015082E2LogY ^ 2) 5 1 = q11EdgeS002G015082E2LogH5 := by
  have hBridge1 : q11EdgeS002G015082E2LogY = N3.frac (-18649249407) (118789704065) := rfl
  have hInt2 : (118789704065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (118789704065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14110993791850277524225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18649249407 : Int) * (-18649249407 : Int) * (14110993791850277524225 : Int) = (347794503444489851649 : Int) * 118789704065 * 118789704065 := rfl
  have hBridge6 : (q11EdgeS002G015082E2LogY * q11EdgeS002G015082E2LogY) = N3.frac (347794503444489851649) (14110993791850277524225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082E2LogY ^ 2) = (q11EdgeS002G015082E2LogY * q11EdgeS002G015082E2LogY) := pow_two q11EdgeS002G015082E2LogY
  have hBridge8 : (q11EdgeS002G015082E2LogY ^ 2) = N3.frac (347794503444489851649) (14110993791850277524225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (14110993791850277524225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (347794503444489851649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14110993791850277524225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G015082E2LogY ^ 2) * q11EdgeS002G015082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G015082E2LogY ^ 2) * q11EdgeS002G015082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G015082E2LogY ^ 2) * q11EdgeS002G015082E2LogH6)) = q11EdgeS002G015082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082E2LogY ^ 2) 5 0 q11EdgeS002G015082E2LogH6 q11EdgeS002G015082E2LogH5 q11EdgeS002G015082E2LogH6_exact hBridge32
theorem q11EdgeS002G015082E2LogH4_exact : hsum (q11EdgeS002G015082E2LogY ^ 2) 4 2 = q11EdgeS002G015082E2LogH4 := by
  have hBridge1 : q11EdgeS002G015082E2LogY = N3.frac (-18649249407) (118789704065) := rfl
  have hInt2 : (118789704065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (118789704065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14110993791850277524225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18649249407 : Int) * (-18649249407 : Int) * (14110993791850277524225 : Int) = (347794503444489851649 : Int) * 118789704065 * 118789704065 := rfl
  have hBridge6 : (q11EdgeS002G015082E2LogY * q11EdgeS002G015082E2LogY) = N3.frac (347794503444489851649) (14110993791850277524225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082E2LogY ^ 2) = (q11EdgeS002G015082E2LogY * q11EdgeS002G015082E2LogY) := pow_two q11EdgeS002G015082E2LogY
  have hBridge8 : (q11EdgeS002G015082E2LogY ^ 2) = N3.frac (347794503444489851649) (14110993791850277524225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082E2LogH4 = N3.frac (158351082241353461431316) (1396988385393177474898275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (14110993791850277524225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (155220931710353052766475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (347794503444489851649 : Int) * (1 : Int) * (155220931710353052766475 : Int) = (347794503444489851649 : Int) * 14110993791850277524225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G015082E2LogY ^ 2) * q11EdgeS002G015082E2LogH5) = N3.frac (347794503444489851649) (155220931710353052766475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (155220931710353052766475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1396988385393177474898275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 155220931710353052766475 + (347794503444489851649 : Int) * 9) * (1396988385393177474898275 : Int) = (158351082241353461431316 : Int) * 9 * 155220931710353052766475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G015082E2LogY ^ 2) * q11EdgeS002G015082E2LogH5)) = N3.frac (158351082241353461431316) (1396988385393177474898275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1396988385393177474898275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1396988385393177474898275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (158351082241353461431316 : Int) * 1396988385393177474898275 = (158351082241353461431316 : Int) * 1396988385393177474898275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G015082E2LogY ^ 2) * q11EdgeS002G015082E2LogH5)) = q11EdgeS002G015082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082E2LogY ^ 2) 4 1 q11EdgeS002G015082E2LogH5 q11EdgeS002G015082E2LogH4 q11EdgeS002G015082E2LogH5_exact hBridge32
theorem q11EdgeS002G015082E2LogH3_exact : hsum (q11EdgeS002G015082E2LogY ^ 2) 3 3 = q11EdgeS002G015082E2LogH3 := by
  have hBridge1 : q11EdgeS002G015082E2LogY = N3.frac (-18649249407) (118789704065) := rfl
  have hInt2 : (118789704065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (118789704065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14110993791850277524225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18649249407 : Int) * (-18649249407 : Int) * (14110993791850277524225 : Int) = (347794503444489851649 : Int) * 118789704065 * 118789704065 := rfl
  have hBridge6 : (q11EdgeS002G015082E2LogY * q11EdgeS002G015082E2LogY) = N3.frac (347794503444489851649) (14110993791850277524225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082E2LogY ^ 2) = (q11EdgeS002G015082E2LogY * q11EdgeS002G015082E2LogY) := pow_two q11EdgeS002G015082E2LogY
  have hBridge8 : (q11EdgeS002G015082E2LogY ^ 2) = N3.frac (347794503444489851649) (14110993791850277524225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082E2LogH3 = N3.frac (2233156653966252664810230231728527932780343607) (15332251226110054652697406205245719050562498125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082E2LogH4 = N3.frac (158351082241353461431316) (1396988385393177474898275) := rfl
  have hInt19 : (14110993791850277524225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1396988385393177474898275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2190321603730007807528200886463674150080356875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (347794503444489851649 : Int) * (158351082241353461431316 : Int) * (2190321603730007807528200886463674150080356875 : Int) = (6119292890892122468861335037836254671426676 : Int) * 14110993791850277524225 * 1396988385393177474898275 := rfl
  have hBridge23 : ((q11EdgeS002G015082E2LogY ^ 2) * q11EdgeS002G015082E2LogH4) = N3.frac (6119292890892122468861335037836254671426676) (2190321603730007807528200886463674150080356875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2190321603730007807528200886463674150080356875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15332251226110054652697406205245719050562498125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2190321603730007807528200886463674150080356875 + (6119292890892122468861335037836254671426676 : Int) * 7) * (15332251226110054652697406205245719050562498125 : Int) = (2233156653966252664810230231728527932780343607 : Int) * 7 * 2190321603730007807528200886463674150080356875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G015082E2LogY ^ 2) * q11EdgeS002G015082E2LogH4)) = N3.frac (2233156653966252664810230231728527932780343607) (15332251226110054652697406205245719050562498125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15332251226110054652697406205245719050562498125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15332251226110054652697406205245719050562498125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2233156653966252664810230231728527932780343607 : Int) * 15332251226110054652697406205245719050562498125 = (2233156653966252664810230231728527932780343607 : Int) * 15332251226110054652697406205245719050562498125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G015082E2LogY ^ 2) * q11EdgeS002G015082E2LogH4)) = q11EdgeS002G015082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082E2LogY ^ 2) 3 2 q11EdgeS002G015082E2LogH4 q11EdgeS002G015082E2LogH3 q11EdgeS002G015082E2LogH4_exact hBridge32
theorem q11EdgeS002G015082E2LogH2_exact : hsum (q11EdgeS002G015082E2LogY ^ 2) 2 4 = q11EdgeS002G015082E2LogH2 := by
  have hBridge1 : q11EdgeS002G015082E2LogY = N3.frac (-18649249407) (118789704065) := rfl
  have hInt2 : (118789704065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (118789704065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14110993791850277524225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18649249407 : Int) * (-18649249407 : Int) * (14110993791850277524225 : Int) = (347794503444489851649 : Int) * 118789704065 * 118789704065 := rfl
  have hBridge6 : (q11EdgeS002G015082E2LogY * q11EdgeS002G015082E2LogY) = N3.frac (347794503444489851649) (14110993791850277524225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082E2LogY ^ 2) = (q11EdgeS002G015082E2LogY * q11EdgeS002G015082E2LogY) := pow_two q11EdgeS002G015082E2LogY
  have hBridge8 : (q11EdgeS002G015082E2LogY ^ 2) = N3.frac (347794503444489851649) (14110993791850277524225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082E2LogH2 = N3.frac (44047339982925508674203804149493989545360166946931747969849916473568) (216353301866727786900216338311502205918093308301416340374356204578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082E2LogH3 = N3.frac (2233156653966252664810230231728527932780343607) (15332251226110054652697406205245719050562498125) := rfl
  have hInt19 : (14110993791850277524225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15332251226110054652697406205245719050562498125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (216353301866727786900216338311502205918093308301416340374356204578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (347794503444489851649 : Int) * (2233156653966252664810230231728527932780343607 : Int) * (216353301866727786900216338311502205918093308301416340374356204578125 : Int) = (776679609579951294160536487193548361741505286648479894978675557943 : Int) * 14110993791850277524225 * 15332251226110054652697406205245719050562498125 := rfl
  have hBridge23 : ((q11EdgeS002G015082E2LogY ^ 2) * q11EdgeS002G015082E2LogH3) = N3.frac (776679609579951294160536487193548361741505286648479894978675557943) (216353301866727786900216338311502205918093308301416340374356204578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (216353301866727786900216338311502205918093308301416340374356204578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (216353301866727786900216338311502205918093308301416340374356204578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 216353301866727786900216338311502205918093308301416340374356204578125 + (776679609579951294160536487193548361741505286648479894978675557943 : Int) * 5) * (216353301866727786900216338311502205918093308301416340374356204578125 : Int) = (44047339982925508674203804149493989545360166946931747969849916473568 : Int) * 5 * 216353301866727786900216338311502205918093308301416340374356204578125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G015082E2LogY ^ 2) * q11EdgeS002G015082E2LogH3)) = N3.frac (44047339982925508674203804149493989545360166946931747969849916473568) (216353301866727786900216338311502205918093308301416340374356204578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (216353301866727786900216338311502205918093308301416340374356204578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (216353301866727786900216338311502205918093308301416340374356204578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44047339982925508674203804149493989545360166946931747969849916473568 : Int) * 216353301866727786900216338311502205918093308301416340374356204578125 = (44047339982925508674203804149493989545360166946931747969849916473568 : Int) * 216353301866727786900216338311502205918093308301416340374356204578125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G015082E2LogY ^ 2) * q11EdgeS002G015082E2LogH3)) = q11EdgeS002G015082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082E2LogY ^ 2) 2 3 q11EdgeS002G015082E2LogH3 q11EdgeS002G015082E2LogH2 q11EdgeS002G015082E2LogH3_exact hBridge32
theorem q11EdgeS002G015082E2LogH1_exact : hsum (q11EdgeS002G015082E2LogY ^ 2) 1 5 = q11EdgeS002G015082E2LogH1 := by
  have hBridge1 : q11EdgeS002G015082E2LogY = N3.frac (-18649249407) (118789704065) := rfl
  have hInt2 : (118789704065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (118789704065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14110993791850277524225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18649249407 : Int) * (-18649249407 : Int) * (14110993791850277524225 : Int) = (347794503444489851649 : Int) * 118789704065 * 118789704065 := rfl
  have hBridge6 : (q11EdgeS002G015082E2LogY * q11EdgeS002G015082E2LogY) = N3.frac (347794503444489851649) (14110993791850277524225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082E2LogY ^ 2) = (q11EdgeS002G015082E2LogY * q11EdgeS002G015082E2LogY) := pow_two q11EdgeS002G015082E2LogY
  have hBridge8 : (q11EdgeS002G015082E2LogY ^ 2) = N3.frac (347794503444489851649) (14110993791850277524225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082E2LogH1 = N3.frac (3098918367699941464475000839603384320974464548240815613511383274164803977213336580241719021) (9158880298463114580915807780053677160548251721465791770530652833136145458186492206777734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082E2LogH2 = N3.frac (44047339982925508674203804149493989545360166946931747969849916473568) (216353301866727786900216338311502205918093308301416340374356204578125) := rfl
  have hInt19 : (14110993791850277524225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (216353301866727786900216338311502205918093308301416340374356204578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3052960099487704860305269260017892386849417240488597256843550944378715152728830735592578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (347794503444489851649 : Int) * (44047339982925508674203804149493989545360166946931747969849916473568 : Int) * (3052960099487704860305269260017892386849417240488597256843550944378715152728830735592578125 : Int) = (15319422737412201389910526528497311375015769250739452222610776595362941494835281549713632 : Int) * 14110993791850277524225 * 216353301866727786900216338311502205918093308301416340374356204578125 := rfl
  have hBridge23 : ((q11EdgeS002G015082E2LogY ^ 2) * q11EdgeS002G015082E2LogH2) = N3.frac (15319422737412201389910526528497311375015769250739452222610776595362941494835281549713632) (3052960099487704860305269260017892386849417240488597256843550944378715152728830735592578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3052960099487704860305269260017892386849417240488597256843550944378715152728830735592578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9158880298463114580915807780053677160548251721465791770530652833136145458186492206777734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3052960099487704860305269260017892386849417240488597256843550944378715152728830735592578125 + (15319422737412201389910526528497311375015769250739452222610776595362941494835281549713632 : Int) * 3) * (9158880298463114580915807780053677160548251721465791770530652833136145458186492206777734375 : Int) = (3098918367699941464475000839603384320974464548240815613511383274164803977213336580241719021 : Int) * 3 * 3052960099487704860305269260017892386849417240488597256843550944378715152728830735592578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G015082E2LogY ^ 2) * q11EdgeS002G015082E2LogH2)) = N3.frac (3098918367699941464475000839603384320974464548240815613511383274164803977213336580241719021) (9158880298463114580915807780053677160548251721465791770530652833136145458186492206777734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9158880298463114580915807780053677160548251721465791770530652833136145458186492206777734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9158880298463114580915807780053677160548251721465791770530652833136145458186492206777734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3098918367699941464475000839603384320974464548240815613511383274164803977213336580241719021 : Int) * 9158880298463114580915807780053677160548251721465791770530652833136145458186492206777734375 = (3098918367699941464475000839603384320974464548240815613511383274164803977213336580241719021 : Int) * 9158880298463114580915807780053677160548251721465791770530652833136145458186492206777734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G015082E2LogY ^ 2) * q11EdgeS002G015082E2LogH2)) = q11EdgeS002G015082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082E2LogY ^ 2) 1 4 q11EdgeS002G015082E2LogH2 q11EdgeS002G015082E2LogH1 q11EdgeS002G015082E2LogH2_exact hBridge32
theorem q11EdgeS002G015082E2LogH0_exact : hsum (q11EdgeS002G015082E2LogY ^ 2) 0 6 = q11EdgeS002G015082E2LogH0 := by
  have hBridge1 : q11EdgeS002G015082E2LogY = N3.frac (-18649249407) (118789704065) := rfl
  have hInt2 : (118789704065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (118789704065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14110993791850277524225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18649249407 : Int) * (-18649249407 : Int) * (14110993791850277524225 : Int) = (347794503444489851649 : Int) * 118789704065 * 118789704065 := rfl
  have hBridge6 : (q11EdgeS002G015082E2LogY * q11EdgeS002G015082E2LogY) = N3.frac (347794503444489851649) (14110993791850277524225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082E2LogY ^ 2) = (q11EdgeS002G015082E2LogY * q11EdgeS002G015082E2LogY) := pow_two q11EdgeS002G015082E2LogY
  have hBridge8 : (q11EdgeS002G015082E2LogY ^ 2) = N3.frac (347794503444489851649) (14110993791850277524225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082E2LogH0 = N3.frac (43439563268940678972990786701418480741833563088420683582339189394964662944809351595854132058112927536478236416668) (43080301010637608919558292272143507843868308050395748136745655539412296807858141817485595578196164791409892578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082E2LogH1 = N3.frac (3098918367699941464475000839603384320974464548240815613511383274164803977213336580241719021) (9158880298463114580915807780053677160548251721465791770530652833136145458186492206777734375) := rfl
  have hInt19 : (14110993791850277524225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9158880298463114580915807780053677160548251721465791770530652833136145458186492206777734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43080301010637608919558292272143507843868308050395748136745655539412296807858141817485595578196164791409892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (347794503444489851649 : Int) * (3098918367699941464475000839603384320974464548240815613511383274164803977213336580241719021 : Int) * (43080301010637608919558292272143507843868308050395748136745655539412296807858141817485595578196164791409892578125 : Int) = (359262258303070053432494429274972897965255038024935445593533855552366136951209778368536479916762745068343838543 : Int) * 14110993791850277524225 * 9158880298463114580915807780053677160548251721465791770530652833136145458186492206777734375 := rfl
  have hBridge23 : ((q11EdgeS002G015082E2LogY ^ 2) * q11EdgeS002G015082E2LogH1) = N3.frac (359262258303070053432494429274972897965255038024935445593533855552366136951209778368536479916762745068343838543) (43080301010637608919558292272143507843868308050395748136745655539412296807858141817485595578196164791409892578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43080301010637608919558292272143507843868308050395748136745655539412296807858141817485595578196164791409892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (43080301010637608919558292272143507843868308050395748136745655539412296807858141817485595578196164791409892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43080301010637608919558292272143507843868308050395748136745655539412296807858141817485595578196164791409892578125 + (359262258303070053432494429274972897965255038024935445593533855552366136951209778368536479916762745068343838543 : Int) * 1) * (43080301010637608919558292272143507843868308050395748136745655539412296807858141817485595578196164791409892578125 : Int) = (43439563268940678972990786701418480741833563088420683582339189394964662944809351595854132058112927536478236416668 : Int) * 1 * 43080301010637608919558292272143507843868308050395748136745655539412296807858141817485595578196164791409892578125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G015082E2LogY ^ 2) * q11EdgeS002G015082E2LogH1)) = N3.frac (43439563268940678972990786701418480741833563088420683582339189394964662944809351595854132058112927536478236416668) (43080301010637608919558292272143507843868308050395748136745655539412296807858141817485595578196164791409892578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43080301010637608919558292272143507843868308050395748136745655539412296807858141817485595578196164791409892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43080301010637608919558292272143507843868308050395748136745655539412296807858141817485595578196164791409892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43439563268940678972990786701418480741833563088420683582339189394964662944809351595854132058112927536478236416668 : Int) * 43080301010637608919558292272143507843868308050395748136745655539412296807858141817485595578196164791409892578125 = (43439563268940678972990786701418480741833563088420683582339189394964662944809351595854132058112927536478236416668 : Int) * 43080301010637608919558292272143507843868308050395748136745655539412296807858141817485595578196164791409892578125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G015082E2LogY ^ 2) * q11EdgeS002G015082E2LogH1)) = q11EdgeS002G015082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082E2LogY ^ 2) 0 5 q11EdgeS002G015082E2LogH1 q11EdgeS002G015082E2LogH0 q11EdgeS002G015082E2LogH1_exact hBridge32
theorem q11EdgeS002G015082E2LogP0_exact : (q11EdgeS002G015082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G015082E2LogP0 := by
  have hBridge1 : q11EdgeS002G015082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G015082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G015082E2LogP1_exact : (q11EdgeS002G015082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G015082E2LogP1 := by
  have hBridge1 : q11EdgeS002G015082E2LogP1 = N3.frac (347794503444489851649) (14110993791850277524225) := rfl
  have hBridge2 : q11EdgeS002G015082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G015082E2LogY = N3.frac (-18649249407) (118789704065) := rfl
  have hInt4 : (118789704065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (118789704065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14110993791850277524225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18649249407 : Int) * (-18649249407 : Int) * (14110993791850277524225 : Int) = (347794503444489851649 : Int) * 118789704065 * 118789704065 := rfl
  have hBridge8 : (q11EdgeS002G015082E2LogY * q11EdgeS002G015082E2LogY) = N3.frac (347794503444489851649) (14110993791850277524225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082E2LogY ^ 2) = (q11EdgeS002G015082E2LogY * q11EdgeS002G015082E2LogY) := pow_two q11EdgeS002G015082E2LogY
  have hBridge10 : (q11EdgeS002G015082E2LogY ^ 2) = N3.frac (347794503444489851649) (14110993791850277524225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14110993791850277524225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14110993791850277524225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (347794503444489851649 : Int) * (14110993791850277524225 : Int) = (347794503444489851649 : Int) * 1 * 14110993791850277524225 := rfl
  have hBridge15 : (q11EdgeS002G015082E2LogP0 * (q11EdgeS002G015082E2LogY ^ 2)) = N3.frac (347794503444489851649) (14110993791850277524225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14110993791850277524225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14110993791850277524225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (347794503444489851649 : Int) * 14110993791850277524225 = (347794503444489851649 : Int) * 14110993791850277524225 := rfl
  have hBridge19 : (q11EdgeS002G015082E2LogP0 * (q11EdgeS002G015082E2LogY ^ 2)) = q11EdgeS002G015082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082E2LogY ^ 2) 0 q11EdgeS002G015082E2LogP0 q11EdgeS002G015082E2LogP1 q11EdgeS002G015082E2LogP0_exact hBridge19
theorem q11EdgeS002G015082E2LogP2_exact : (q11EdgeS002G015082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G015082E2LogP2 := by
  have hBridge1 : q11EdgeS002G015082E2LogP2 = N3.frac (120961016626199263283186599112950028019201) (199120145793637073411654626042152195461850625) := rfl
  have hBridge2 : q11EdgeS002G015082E2LogP1 = N3.frac (347794503444489851649) (14110993791850277524225) := rfl
  have hBridge3 : q11EdgeS002G015082E2LogY = N3.frac (-18649249407) (118789704065) := rfl
  have hInt4 : (118789704065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (118789704065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14110993791850277524225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18649249407 : Int) * (-18649249407 : Int) * (14110993791850277524225 : Int) = (347794503444489851649 : Int) * 118789704065 * 118789704065 := rfl
  have hBridge8 : (q11EdgeS002G015082E2LogY * q11EdgeS002G015082E2LogY) = N3.frac (347794503444489851649) (14110993791850277524225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082E2LogY ^ 2) = (q11EdgeS002G015082E2LogY * q11EdgeS002G015082E2LogY) := pow_two q11EdgeS002G015082E2LogY
  have hBridge10 : (q11EdgeS002G015082E2LogY ^ 2) = N3.frac (347794503444489851649) (14110993791850277524225) := hBridge9.trans hBridge8
  have hInt11 : (14110993791850277524225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14110993791850277524225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (199120145793637073411654626042152195461850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (347794503444489851649 : Int) * (347794503444489851649 : Int) * (199120145793637073411654626042152195461850625 : Int) = (120961016626199263283186599112950028019201 : Int) * 14110993791850277524225 * 14110993791850277524225 := rfl
  have hBridge15 : (q11EdgeS002G015082E2LogP1 * (q11EdgeS002G015082E2LogY ^ 2)) = N3.frac (120961016626199263283186599112950028019201) (199120145793637073411654626042152195461850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (199120145793637073411654626042152195461850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (199120145793637073411654626042152195461850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (120961016626199263283186599112950028019201 : Int) * 199120145793637073411654626042152195461850625 = (120961016626199263283186599112950028019201 : Int) * 199120145793637073411654626042152195461850625 := rfl
  have hBridge19 : (q11EdgeS002G015082E2LogP1 * (q11EdgeS002G015082E2LogY ^ 2)) = q11EdgeS002G015082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082E2LogY ^ 2) 1 q11EdgeS002G015082E2LogP1 q11EdgeS002G015082E2LogP2 q11EdgeS002G015082E2LogP1_exact hBridge19
theorem q11EdgeS002G015082E2LogP3_exact : (q11EdgeS002G015082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G015082E2LogP3 := by
  have hBridge1 : q11EdgeS002G015082E2LogP3 = N3.frac (42069576713649653888033564518205399974474079201108045813512449) (2809783141126334894808004393655872804131081925992420004861768890625) := rfl
  have hBridge2 : q11EdgeS002G015082E2LogP2 = N3.frac (120961016626199263283186599112950028019201) (199120145793637073411654626042152195461850625) := rfl
  have hBridge3 : q11EdgeS002G015082E2LogY = N3.frac (-18649249407) (118789704065) := rfl
  have hInt4 : (118789704065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (118789704065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14110993791850277524225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18649249407 : Int) * (-18649249407 : Int) * (14110993791850277524225 : Int) = (347794503444489851649 : Int) * 118789704065 * 118789704065 := rfl
  have hBridge8 : (q11EdgeS002G015082E2LogY * q11EdgeS002G015082E2LogY) = N3.frac (347794503444489851649) (14110993791850277524225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082E2LogY ^ 2) = (q11EdgeS002G015082E2LogY * q11EdgeS002G015082E2LogY) := pow_two q11EdgeS002G015082E2LogY
  have hBridge10 : (q11EdgeS002G015082E2LogY ^ 2) = N3.frac (347794503444489851649) (14110993791850277524225) := hBridge9.trans hBridge8
  have hInt11 : (199120145793637073411654626042152195461850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14110993791850277524225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2809783141126334894808004393655872804131081925992420004861768890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120961016626199263283186599112950028019201 : Int) * (347794503444489851649 : Int) * (2809783141126334894808004393655872804131081925992420004861768890625 : Int) = (42069576713649653888033564518205399974474079201108045813512449 : Int) * 199120145793637073411654626042152195461850625 * 14110993791850277524225 := rfl
  have hBridge15 : (q11EdgeS002G015082E2LogP2 * (q11EdgeS002G015082E2LogY ^ 2)) = N3.frac (42069576713649653888033564518205399974474079201108045813512449) (2809783141126334894808004393655872804131081925992420004861768890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2809783141126334894808004393655872804131081925992420004861768890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2809783141126334894808004393655872804131081925992420004861768890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42069576713649653888033564518205399974474079201108045813512449 : Int) * 2809783141126334894808004393655872804131081925992420004861768890625 = (42069576713649653888033564518205399974474079201108045813512449 : Int) * 2809783141126334894808004393655872804131081925992420004861768890625 := rfl
  have hBridge19 : (q11EdgeS002G015082E2LogP2 * (q11EdgeS002G015082E2LogY ^ 2)) = q11EdgeS002G015082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082E2LogY ^ 2) 2 q11EdgeS002G015082E2LogP2 q11EdgeS002G015082E2LogP3 q11EdgeS002G015082E2LogP2_exact hBridge19
theorem q11EdgeS002G015082E2LogP4_exact : (q11EdgeS002G015082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G015082E2LogP4 := by
  have hBridge1 : q11EdgeS002G015082E2LogP4 = N3.frac (14631567543243654602497010828979916685068213456496701693908184604336290975624678401) (39648832460879283900068431948284316712330094032319444894072090186736560425049749812890625) := rfl
  have hBridge2 : q11EdgeS002G015082E2LogP3 = N3.frac (42069576713649653888033564518205399974474079201108045813512449) (2809783141126334894808004393655872804131081925992420004861768890625) := rfl
  have hBridge3 : q11EdgeS002G015082E2LogY = N3.frac (-18649249407) (118789704065) := rfl
  have hInt4 : (118789704065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (118789704065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14110993791850277524225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18649249407 : Int) * (-18649249407 : Int) * (14110993791850277524225 : Int) = (347794503444489851649 : Int) * 118789704065 * 118789704065 := rfl
  have hBridge8 : (q11EdgeS002G015082E2LogY * q11EdgeS002G015082E2LogY) = N3.frac (347794503444489851649) (14110993791850277524225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082E2LogY ^ 2) = (q11EdgeS002G015082E2LogY * q11EdgeS002G015082E2LogY) := pow_two q11EdgeS002G015082E2LogY
  have hBridge10 : (q11EdgeS002G015082E2LogY ^ 2) = N3.frac (347794503444489851649) (14110993791850277524225) := hBridge9.trans hBridge8
  have hInt11 : (2809783141126334894808004393655872804131081925992420004861768890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14110993791850277524225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39648832460879283900068431948284316712330094032319444894072090186736560425049749812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42069576713649653888033564518205399974474079201108045813512449 : Int) * (347794503444489851649 : Int) * (39648832460879283900068431948284316712330094032319444894072090186736560425049749812890625 : Int) = (14631567543243654602497010828979916685068213456496701693908184604336290975624678401 : Int) * 2809783141126334894808004393655872804131081925992420004861768890625 * 14110993791850277524225 := rfl
  have hBridge15 : (q11EdgeS002G015082E2LogP3 * (q11EdgeS002G015082E2LogY ^ 2)) = N3.frac (14631567543243654602497010828979916685068213456496701693908184604336290975624678401) (39648832460879283900068431948284316712330094032319444894072090186736560425049749812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39648832460879283900068431948284316712330094032319444894072090186736560425049749812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (39648832460879283900068431948284316712330094032319444894072090186736560425049749812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14631567543243654602497010828979916685068213456496701693908184604336290975624678401 : Int) * 39648832460879283900068431948284316712330094032319444894072090186736560425049749812890625 = (14631567543243654602497010828979916685068213456496701693908184604336290975624678401 : Int) * 39648832460879283900068431948284316712330094032319444894072090186736560425049749812890625 := rfl
  have hBridge19 : (q11EdgeS002G015082E2LogP3 * (q11EdgeS002G015082E2LogY ^ 2)) = q11EdgeS002G015082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082E2LogY ^ 2) 3 q11EdgeS002G015082E2LogP3 q11EdgeS002G015082E2LogP4 q11EdgeS002G015082E2LogP3_exact hBridge19
theorem q11EdgeS002G015082E2LogP5_exact : (q11EdgeS002G015082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G015082E2LogP5 := by
  have hBridge1 : q11EdgeS002G015082E2LogP5 = N3.frac (5088778768316941147067805866775180528803936497546532539495739643280447946539113876872940480563824533249) (559484428709579336617640159378487114855432572083061664113579942070289568933222621006306436080469672615712890625) := rfl
  have hBridge2 : q11EdgeS002G015082E2LogP4 = N3.frac (14631567543243654602497010828979916685068213456496701693908184604336290975624678401) (39648832460879283900068431948284316712330094032319444894072090186736560425049749812890625) := rfl
  have hBridge3 : q11EdgeS002G015082E2LogY = N3.frac (-18649249407) (118789704065) := rfl
  have hInt4 : (118789704065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (118789704065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14110993791850277524225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18649249407 : Int) * (-18649249407 : Int) * (14110993791850277524225 : Int) = (347794503444489851649 : Int) * 118789704065 * 118789704065 := rfl
  have hBridge8 : (q11EdgeS002G015082E2LogY * q11EdgeS002G015082E2LogY) = N3.frac (347794503444489851649) (14110993791850277524225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082E2LogY ^ 2) = (q11EdgeS002G015082E2LogY * q11EdgeS002G015082E2LogY) := pow_two q11EdgeS002G015082E2LogY
  have hBridge10 : (q11EdgeS002G015082E2LogY ^ 2) = N3.frac (347794503444489851649) (14110993791850277524225) := hBridge9.trans hBridge8
  have hInt11 : (39648832460879283900068431948284316712330094032319444894072090186736560425049749812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14110993791850277524225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (559484428709579336617640159378487114855432572083061664113579942070289568933222621006306436080469672615712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14631567543243654602497010828979916685068213456496701693908184604336290975624678401 : Int) * (347794503444489851649 : Int) * (559484428709579336617640159378487114855432572083061664113579942070289568933222621006306436080469672615712890625 : Int) = (5088778768316941147067805866775180528803936497546532539495739643280447946539113876872940480563824533249 : Int) * 39648832460879283900068431948284316712330094032319444894072090186736560425049749812890625 * 14110993791850277524225 := rfl
  have hBridge15 : (q11EdgeS002G015082E2LogP4 * (q11EdgeS002G015082E2LogY ^ 2)) = N3.frac (5088778768316941147067805866775180528803936497546532539495739643280447946539113876872940480563824533249) (559484428709579336617640159378487114855432572083061664113579942070289568933222621006306436080469672615712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (559484428709579336617640159378487114855432572083061664113579942070289568933222621006306436080469672615712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (559484428709579336617640159378487114855432572083061664113579942070289568933222621006306436080469672615712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5088778768316941147067805866775180528803936497546532539495739643280447946539113876872940480563824533249 : Int) * 559484428709579336617640159378487114855432572083061664113579942070289568933222621006306436080469672615712890625 = (5088778768316941147067805866775180528803936497546532539495739643280447946539113876872940480563824533249 : Int) * 559484428709579336617640159378487114855432572083061664113579942070289568933222621006306436080469672615712890625 := rfl
  have hBridge19 : (q11EdgeS002G015082E2LogP4 * (q11EdgeS002G015082E2LogY ^ 2)) = q11EdgeS002G015082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082E2LogY ^ 2) 4 q11EdgeS002G015082E2LogP4 q11EdgeS002G015082E2LogP5 q11EdgeS002G015082E2LogP4_exact hBridge19
theorem q11EdgeS002G015082E2LogP6_exact : (q11EdgeS002G015082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G015082E2LogP6 := by
  have hBridge1 : q11EdgeS002G015082E2LogP6 = N3.frac (1769849284865653212528475560609191045817474129891012109148923540806933230493196168326864938693447079548764064906914677977601) (7894881300157773196119038859942547056876787326028583504759063604156499075133915634242119295914853641226312294754921745849043212890625) := rfl
  have hBridge2 : q11EdgeS002G015082E2LogP5 = N3.frac (5088778768316941147067805866775180528803936497546532539495739643280447946539113876872940480563824533249) (559484428709579336617640159378487114855432572083061664113579942070289568933222621006306436080469672615712890625) := rfl
  have hBridge3 : q11EdgeS002G015082E2LogY = N3.frac (-18649249407) (118789704065) := rfl
  have hInt4 : (118789704065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (118789704065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14110993791850277524225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18649249407 : Int) * (-18649249407 : Int) * (14110993791850277524225 : Int) = (347794503444489851649 : Int) * 118789704065 * 118789704065 := rfl
  have hBridge8 : (q11EdgeS002G015082E2LogY * q11EdgeS002G015082E2LogY) = N3.frac (347794503444489851649) (14110993791850277524225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082E2LogY ^ 2) = (q11EdgeS002G015082E2LogY * q11EdgeS002G015082E2LogY) := pow_two q11EdgeS002G015082E2LogY
  have hBridge10 : (q11EdgeS002G015082E2LogY ^ 2) = N3.frac (347794503444489851649) (14110993791850277524225) := hBridge9.trans hBridge8
  have hInt11 : (559484428709579336617640159378487114855432572083061664113579942070289568933222621006306436080469672615712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14110993791850277524225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7894881300157773196119038859942547056876787326028583504759063604156499075133915634242119295914853641226312294754921745849043212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5088778768316941147067805866775180528803936497546532539495739643280447946539113876872940480563824533249 : Int) * (347794503444489851649 : Int) * (7894881300157773196119038859942547056876787326028583504759063604156499075133915634242119295914853641226312294754921745849043212890625 : Int) = (1769849284865653212528475560609191045817474129891012109148923540806933230493196168326864938693447079548764064906914677977601 : Int) * 559484428709579336617640159378487114855432572083061664113579942070289568933222621006306436080469672615712890625 * 14110993791850277524225 := rfl
  have hBridge15 : (q11EdgeS002G015082E2LogP5 * (q11EdgeS002G015082E2LogY ^ 2)) = N3.frac (1769849284865653212528475560609191045817474129891012109148923540806933230493196168326864938693447079548764064906914677977601) (7894881300157773196119038859942547056876787326028583504759063604156499075133915634242119295914853641226312294754921745849043212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7894881300157773196119038859942547056876787326028583504759063604156499075133915634242119295914853641226312294754921745849043212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7894881300157773196119038859942547056876787326028583504759063604156499075133915634242119295914853641226312294754921745849043212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1769849284865653212528475560609191045817474129891012109148923540806933230493196168326864938693447079548764064906914677977601 : Int) * 7894881300157773196119038859942547056876787326028583504759063604156499075133915634242119295914853641226312294754921745849043212890625 = (1769849284865653212528475560609191045817474129891012109148923540806933230493196168326864938693447079548764064906914677977601 : Int) * 7894881300157773196119038859942547056876787326028583504759063604156499075133915634242119295914853641226312294754921745849043212890625 := rfl
  have hBridge19 : (q11EdgeS002G015082E2LogP5 * (q11EdgeS002G015082E2LogY ^ 2)) = q11EdgeS002G015082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082E2LogY ^ 2) 5 q11EdgeS002G015082E2LogP5 q11EdgeS002G015082E2LogP6 q11EdgeS002G015082E2LogP5_exact hBridge19
def q11EdgeS002G015082E2LogPositive : QI := ⟨((-234044856793 : Rat) / 137438953472), ((-1872358854183 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G015082E2LogPositive_exact : logPos q11EdgeS002G015082E2LogArgument q11EdgeS002G015082E2LogK = q11EdgeS002G015082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G015082E2LogArgument q11EdgeS002G015082E2LogK q11EdgeS002G015082E2LogDown q11EdgeS002G015082E2LogUp q11EdgeS002G015082E2LogY q11EdgeS002G015082E2LogH0 q11EdgeS002G015082E2LogP6 q11EdgeS002G015082E2LogPositive
    q11EdgeS002G015082E2LogDown_exact q11EdgeS002G015082E2LogUp_exact q11EdgeS002G015082E2LogY_exact q11EdgeS002G015082E2LogH0_exact q11EdgeS002G015082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082E2LogDown = N3.frac (50070227329) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G015082E2LogUp = N3.frac (801123637265) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G015082E2LogY = N3.frac (-18649249407) (118789704065) := rfl
  have hBridge7 : q11EdgeS002G015082E2LogH0 = N3.frac (43439563268940678972990786701418480741833563088420683582339189394964662944809351595854132058112927536478236416668) (43080301010637608919558292272143507843868308050395748136745655539412296807858141817485595578196164791409892578125) := rfl
  have hBridge8 : q11EdgeS002G015082E2LogP6 = N3.frac (1769849284865653212528475560609191045817474129891012109148923540806933230493196168326864938693447079548764064906914677977601) (7894881300157773196119038859942547056876787326028583504759063604156499075133915634242119295914853641226312294754921745849043212890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (50070227329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50070227328 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G015082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (118789704065 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118789704064 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-18649249407 : Int) * 1 < (0 : Int) * 118789704065 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18649249406 rfl
  have hBridge16 : q11EdgeS002G015082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G015082E2LogY) = N3.frac (18649249407) (118789704065) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-18649249407) (118789704065))
  have hInt18 : (118789704065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (43080301010637608919558292272143507843868308050395748136745655539412296807858141817485595578196164791409892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5117496208084761980513533929524703739984122538138768027298291573701214681827412832999915141134194982089553593468908642578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-18649249407 : Int) * (43439563268940678972990786701418480741833563088420683582339189394964662944809351595854132058112927536478236416668 : Int) * (5117496208084761980513533929524703739984122538138768027298291573701214681827412832999915141134194982089553593468908642578125 : Int) = (-810115249533630938855225797907892088033480496519426521864473763496905429209440673977037175943262203398700721361951503915876 : Int) * 118789704065 * 43080301010637608919558292272143507843868308050395748136745655539412296807858141817485595578196164791409892578125 := rfl
  have hBridge22 : (q11EdgeS002G015082E2LogY * q11EdgeS002G015082E2LogH0) = N3.frac (-810115249533630938855225797907892088033480496519426521864473763496905429209440673977037175943262203398700721361951503915876) (5117496208084761980513533929524703739984122538138768027298291573701214681827412832999915141134194982089553593468908642578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5117496208084761980513533929524703739984122538138768027298291573701214681827412832999915141134194982089553593468908642578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5117496208084761980513533929524703739984122538138768027298291573701214681827412832999915141134194982089553593468908642578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-810115249533630938855225797907892088033480496519426521864473763496905429209440673977037175943262203398700721361951503915876 : Int) * (5117496208084761980513533929524703739984122538138768027298291573701214681827412832999915141134194982089553593468908642578125 : Int) = (-1620230499067261877710451595815784176066960993038853043728947526993810858418881347954074351886524406797401442723903007831752 : Int) * 1 * 5117496208084761980513533929524703739984122538138768027298291573701214681827412832999915141134194982089553593468908642578125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G015082E2LogY * q11EdgeS002G015082E2LogH0)) = N3.frac (-1620230499067261877710451595815784176066960993038853043728947526993810858418881347954074351886524406797401442723903007831752) (5117496208084761980513533929524703739984122538138768027298291573701214681827412832999915141134194982089553593468908642578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (118789704065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7894881300157773196119038859942547056876787326028583504759063604156499075133915634242119295914853641226312294754921745849043212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (937830613274044315776369832684810147788730289626878106261469684664262829081604038436298131720151627479061321185208205891640985422674136962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18649249407 : Int) * (1769849284865653212528475560609191045817474129891012109148923540806933230493196168326864938693447079548764064906914677977601 : Int) * (937830613274044315776369832684810147788730289626878106261469684664262829081604038436298131720151627479061321185208205891640985422674136962890625 : Int) = (33006360726260157248414317819304948669961239247107798551175381618082039850263832959704458140097859303060670065048188068473371408532607 : Int) * 118789704065 * 7894881300157773196119038859942547056876787326028583504759063604156499075133915634242119295914853641226312294754921745849043212890625 := rfl
  have hBridge32 : ((-q11EdgeS002G015082E2LogY) * q11EdgeS002G015082E2LogP6) = N3.frac (33006360726260157248414317819304948669961239247107798551175381618082039850263832959704458140097859303060670065048188068473371408532607) (937830613274044315776369832684810147788730289626878106261469684664262829081604038436298131720151627479061321185208205891640985422674136962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (118789704065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (118789704065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (14110993791850277524225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-18649249407 : Int) * (-18649249407 : Int) * (14110993791850277524225 : Int) = (347794503444489851649 : Int) * 118789704065 * 118789704065 := rfl
  have hBridge37 : (q11EdgeS002G015082E2LogY * q11EdgeS002G015082E2LogY) = N3.frac (347794503444489851649) (14110993791850277524225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G015082E2LogY ^ 2) = (q11EdgeS002G015082E2LogY * q11EdgeS002G015082E2LogY) := pow_two q11EdgeS002G015082E2LogY
  have hBridge39 : (q11EdgeS002G015082E2LogY ^ 2) = N3.frac (347794503444489851649) (14110993791850277524225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (14110993791850277524225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (14110993791850277524225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 14110993791850277524225 - (347794503444489851649 : Int) * 1) * (14110993791850277524225 : Int) = (13763199288405787672576 : Int) * 1 * 14110993791850277524225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G015082E2LogY ^ 2)) = N3.frac (13763199288405787672576) (14110993791850277524225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (937830613274044315776369832684810147788730289626878106261469684664262829081604038436298131720151627479061321185208205891640985422674136962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14110993791850277524225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (914715846357552114409721571581841089494688955698186035252648410694731090969551209321939755721261324974993043019982114773569638917734400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (13763199288405787672576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (33006360726260157248414317819304948669961239247107798551175381618082039850263832959704458140097859303060670065048188068473371408532607 : Int) * 14110993791850277524225 * (914715846357552114409721571581841089494688955698186035252648410694731090969551209321939755721261324974993043019982114773569638917734400000000000 : Int) = (33006360726260157248414317819304948669961239247107798551175381618082039850263832959704458140097859303060670065048188068473371408532607 : Int) * 937830613274044315776369832684810147788730289626878106261469684664262829081604038436298131720151627479061321185208205891640985422674136962890625 * (13763199288405787672576 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G015082E2LogY) * q11EdgeS002G015082E2LogP6) / ((1 : Rat) - (q11EdgeS002G015082E2LogY ^ 2))) = N3.frac (33006360726260157248414317819304948669961239247107798551175381618082039850263832959704458140097859303060670065048188068473371408532607) (914715846357552114409721571581841089494688955698186035252648410694731090969551209321939755721261324974993043019982114773569638917734400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (914715846357552114409721571581841089494688955698186035252648410694731090969551209321939755721261324974993043019982114773569638917734400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (457357923178776057204860785790920544747344477849093017626324205347365545484775604660969877860630662487496521509991057386784819458867200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (33006360726260157248414317819304948669961239247107798551175381618082039850263832959704458140097859303060670065048188068473371408532607 : Int) * (457357923178776057204860785790920544747344477849093017626324205347365545484775604660969877860630662487496521509991057386784819458867200000000000 : Int) = (33006360726260157248414317819304948669961239247107798551175381618082039850263832959704458140097859303060670065048188068473371408532607 : Int) * 1 * 914715846357552114409721571581841089494688955698186035252648410694731090969551209321939755721261324974993043019982114773569638917734400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G015082E2LogY) * q11EdgeS002G015082E2LogP6) / ((1 : Rat) - (q11EdgeS002G015082E2LogY ^ 2)))) = N3.frac (33006360726260157248414317819304948669961239247107798551175381618082039850263832959704458140097859303060670065048188068473371408532607) (457357923178776057204860785790920544747344477849093017626324205347365545484775604660969877860630662487496521509991057386784819458867200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS002G015082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS002G015082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS002G015082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS002G015082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((801123637265 : Int) * 68719476736 - (50070227329 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS002G015082E2LogUp - q11EdgeS002G015082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (801123637264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (50070227329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (801123637264 : Int) = (1 : Int) * 1099511627776 * (50070227329 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G015082E2LogUp - q11EdgeS002G015082E2LogDown) / q11EdgeS002G015082E2LogDown) = N3.frac (1) (801123637264) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (5117496208084761980513533929524703739984122538138768027298291573701214681827412832999915141134194982089553593468908642578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (457357923178776057204860785790920544747344477849093017626324205347365545484775604660969877860630662487496521509991057386784819458867200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (7043312016953151280954856101180176389109104958876032471445392762349429400465544311778936119053712202307446431253862283756486219666554880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1620230499067261877710451595815784176066960993038853043728947526993810858418881347954074351886524406797401442723903007831752 : Int) * 457357923178776057204860785790920544747344477849093017626324205347365545484775604660969877860630662487496521509991057386784819458867200000000000 - (33006360726260157248414317819304948669961239247107798551175381618082039850263832959704458140097859303060670065048188068473371408532607 : Int) * 5117496208084761980513533929524703739984122538138768027298291573701214681827412832999915141134194982089553593468908642578125) * (7043312016953151280954856101180176389109104958876032471445392762349429400465544311778936119053712202307446431253862283756486219666554880000000000 : Int) = (-2229955525689887245451124982617928518007541839574068791473609835954685032535890015305318116985794217659217660331127441339612568404828774118645463 : Int) * 5117496208084761980513533929524703739984122538138768027298291573701214681827412832999915141134194982089553593468908642578125 * 457357923178776057204860785790920544747344477849093017626324205347365545484775604660969877860630662487496521509991057386784819458867200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G015082E2LogY * q11EdgeS002G015082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G015082E2LogY) * q11EdgeS002G015082E2LogP6) / ((1 : Rat) - (q11EdgeS002G015082E2LogY ^ 2))))) = N3.frac (-2229955525689887245451124982617928518007541839574068791473609835954685032535890015305318116985794217659217660331127441339612568404828774118645463) (7043312016953151280954856101180176389109104958876032471445392762349429400465544311778936119053712202307446431253862283756486219666554880000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G015082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (7043312016953151280954856101180176389109104958876032471445392762349429400465544311778936119053712202307446431253862283756486219666554880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (343911719577790589890373833065438300249468015570118773019794568474093232444606655848580865188169541128293282776067494324047178694656000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2229955525689887245451124982617928518007541839574068791473609835954685032535890015305318116985794217659217660331127441339612568404828774118645463 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 7043312016953151280954856101180176389109104958876032471445392762349429400465544311778936119053712202307446431253862283756486219666554880000000000) * (343911719577790589890373833065438300249468015570118773019794568474093232444606655848580865188169541128293282776067494324047178694656000000000000000000000 : Int) = (-585647424726562710145816275466037904793196163820653126412742929972652869122462570391278794504098460702049978659453860574011552369016917390840168024187291 : Int) * 7043312016953151280954856101180176389109104958876032471445392762349429400465544311778936119053712202307446431253862283756486219666554880000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G015082E2LogY * q11EdgeS002G015082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G015082E2LogY) * q11EdgeS002G015082E2LogP6) / ((1 : Rat) - (q11EdgeS002G015082E2LogY ^ 2))))) + ((q11EdgeS002G015082E2LogK : Rat) * L2.hi)) = N3.frac (-585647424726562710145816275466037904793196163820653126412742929972652869122462570391278794504098460702049978659453860574011552369016917390840168024187291) (343911719577790589890373833065438300249468015570118773019794568474093232444606655848580865188169541128293282776067494324047178694656000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (5117496208084761980513533929524703739984122538138768027298291573701214681827412832999915141134194982089553593468908642578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (457357923178776057204860785790920544747344477849093017626324205347365545484775604660969877860630662487496521509991057386784819458867200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (35216560084765756404774280505900881945545524794380162357226963811747147002327721558894680595268561011537232156269311418782431098332774400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1620230499067261877710451595815784176066960993038853043728947526993810858418881347954074351886524406797401442723903007831752 : Int) * 457357923178776057204860785790920544747344477849093017626324205347365545484775604660969877860630662487496521509991057386784819458867200000000000 + (33006360726260157248414317819304948669961239247107798551175381618082039850263832959704458140097859303060670065048188068473371408532607 : Int) * 5117496208084761980513533929524703739984122538138768027298291573701214681827412832999915141134194982089553593468908642578125) * (35216560084765756404774280505900881945545524794380162357226963811747147002327721558894680595268561011537232156269311418782431098332774400000000000 : Int) = (-11149777623366456675411560696833837645864747102696313113313448202892416393494815939585960309134484534721017968984294016680641879479244673679205837 : Int) * 5117496208084761980513533929524703739984122538138768027298291573701214681827412832999915141134194982089553593468908642578125 * 457357923178776057204860785790920544747344477849093017626324205347365545484775604660969877860630662487496521509991057386784819458867200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G015082E2LogY * q11EdgeS002G015082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082E2LogY) * q11EdgeS002G015082E2LogP6) / ((1 : Rat) - (q11EdgeS002G015082E2LogY ^ 2))))) = N3.frac (-11149777623366456675411560696833837645864747102696313113313448202892416393494815939585960309134484534721017968984294016680641879479244673679205837) (35216560084765756404774280505900881945545524794380162357226963811747147002327721558894680595268561011537232156269311418782431098332774400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (35216560084765756404774280505900881945545524794380162357226963811747147002327721558894680595268561011537232156269311418782431098332774400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (801123637264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (35216560084765756404774280505900881945545524794380162357226963811747147002327721558894680595268561011537232156269311418782431098332774400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-11149777623366456675411560696833837645864747102696313113313448202892416393494815939585960309134484534721017968984294016680641879479244673679205837 : Int) * 801123637264 + (1 : Int) * 35216560084765756404774280505900881945545524794380162357226963811747147002327721558894680595268561011537232156269311418782431098332774400000000000) * (35216560084765756404774280505900881945545524794380162357226963811747147002327721558894680595268561011537232156269311418782431098332774400000000000 : Int) = (-11149777623322497717709304569829338010839357159921671725592323160118463198403377758118112741866433844517124785393570139826265395853875073679205837 : Int) * 35216560084765756404774280505900881945545524794380162357226963811747147002327721558894680595268561011537232156269311418782431098332774400000000000 * 801123637264 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G015082E2LogY * q11EdgeS002G015082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082E2LogY) * q11EdgeS002G015082E2LogP6) / ((1 : Rat) - (q11EdgeS002G015082E2LogY ^ 2))))) + ((q11EdgeS002G015082E2LogUp - q11EdgeS002G015082E2LogDown) / q11EdgeS002G015082E2LogDown)) = N3.frac (-11149777623322497717709304569829338010839357159921671725592323160118463198403377758118112741866433844517124785393570139826265395853875073679205837) (35216560084765756404774280505900881945545524794380162357226963811747147002327721558894680595268561011537232156269311418782431098332774400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G015082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (35216560084765756404774280505900881945545524794380162357226963811747147002327721558894680595268561011537232156269311418782431098332774400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (343911719577790589890373833065438300249468015570118773019794568474093232444606655848580865188169541128293282776067494324047178694656000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-11149777623322497717709304569829338010839357159921671725592323160118463198403377758118112741866433844517124785393570139826265395853875073679205837 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 35216560084765756404774280505900881945545524794380162357226963811747147002327721558894680595268561011537232156269311418782431098332774400000000000) * (343911719577790589890373833065438300249468015570118773019794568474093232444606655848580865188169541128293282776067494324047178694656000000000000000000000 : Int) = (-585647424676494951262840167424730911707181509533929747548809169530819643644039462519872816603051657119073876340580772791835068868208251182328582670704229 : Int) * 35216560084765756404774280505900881945545524794380162357226963811747147002327721558894680595268561011537232156269311418782431098332774400000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G015082E2LogY * q11EdgeS002G015082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082E2LogY) * q11EdgeS002G015082E2LogP6) / ((1 : Rat) - (q11EdgeS002G015082E2LogY ^ 2))))) + ((q11EdgeS002G015082E2LogUp - q11EdgeS002G015082E2LogDown) / q11EdgeS002G015082E2LogDown)) + ((q11EdgeS002G015082E2LogK : Rat) * L2.lo)) = N3.frac (-585647424676494951262840167424730911707181509533929747548809169530819643644039462519872816603051657119073876340580772791835068868208251182328582670704229) (343911719577790589890373833065438300249468015570118773019794568474093232444606655848580865188169541128293282776067494324047178694656000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (343911719577790589890373833065438300249468015570118773019794568474093232444606655848580865188169541128293282776067494324047178694656000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1872358854344 : Int) * 343911719577790589890373833065438300249468015570118773019794568474093232444606655848580865188169541128293282776067494324047178694656000000000000000000000 ≤ (-585647424726562710145816275466037904793196163820653126412742929972652869122462570391278794504098460702049978659453860574011552369016917390840168024187291 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 221587136115775278383011732828996296213661501811056899119929650391899129818027302529132779520460286666384963292906522645093685901268063480485933098205184 rfl
  have hInt115 : (-585647424726562710145816275466037904793196163820653126412742929972652869122462570391278794504098460702049978659453860574011552369016917390840168024187291 : Int) * 1099511627776 < ((-1872358854344 : Int)+1) * 343911719577790589890373833065438300249468015570118773019794568474093232444606655848580865188169541128293282776067494324047178694656000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122324583462015311507362100236442004035806513759061873899864918082194102626579353319448085667709254461908319483160971678953492793387936519514066901794815 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G015082E2LogY * q11EdgeS002G015082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G015082E2LogY) * q11EdgeS002G015082E2LogP6) / ((1 : Rat) - (q11EdgeS002G015082E2LogY ^ 2))))) + ((q11EdgeS002G015082E2LogK : Rat) * L2.hi))) = N3.frac (-1872358854344) 1099511627776 := root129_rdn_cert (-1872358854344 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (343911719577790589890373833065438300249468015570118773019794568474093232444606655848580865188169541128293282776067494324047178694656000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1872358854183 : Int)-1) * 343911719577790589890373833065438300249468015570118773019794568474093232444606655848580865188169541128293282776067494324047178694656000000000000000000000 < (-585647424676494951262840167424730911707181509533929747548809169530819643644039462519872816603051657119073876340580772791835068868208251182328582670704229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 245795072186624943737893456894818371683897530710615777993685405838409640023387614473249211293137049271536672462310524879288690004327501643007783962935295 rfl
  have hInt119 : (-585647424676494951262840167424730911707181509533929747548809169530819643644039462519872816603051657119073876340580772791835068868208251182328582670704229 : Int) * 1099511627776 ≤ (-1872358854183 : Int) * 343911719577790589890373833065438300249468015570118773019794568474093232444606655848580865188169541128293282776067494324047178694656000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98116647391165646152480376170619928565570484859502995026109162635683592421219041375331653895032491856756610313756969444758488690328498356992216037064704 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G015082E2LogY * q11EdgeS002G015082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082E2LogY) * q11EdgeS002G015082E2LogP6) / ((1 : Rat) - (q11EdgeS002G015082E2LogY ^ 2))))) + ((q11EdgeS002G015082E2LogUp - q11EdgeS002G015082E2LogDown) / q11EdgeS002G015082E2LogDown)) + ((q11EdgeS002G015082E2LogK : Rat) * L2.lo))) = N3.frac (-1872358854183) 1099511627776 := root129_rup_cert (-1872358854183 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G015082E2LogPositive.lo = N3.frac (-234044856793) (137438953472) := rfl
  have hBridge122 : q11EdgeS002G015082E2LogPositive.hi = N3.frac (-1872358854183) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1872358854344 : Int) * 137438953472 = (-234044856793 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G015082E2LogY * q11EdgeS002G015082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G015082E2LogY) * q11EdgeS002G015082E2LogP6) / ((1 : Rat) - (q11EdgeS002G015082E2LogY ^ 2))))) + ((q11EdgeS002G015082E2LogK : Rat) * L2.hi))) = q11EdgeS002G015082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1872358854183 : Int) * 1099511627776 = (-1872358854183 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G015082E2LogY * q11EdgeS002G015082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082E2LogY) * q11EdgeS002G015082E2LogP6) / ((1 : Rat) - (q11EdgeS002G015082E2LogY ^ 2))))) + ((q11EdgeS002G015082E2LogUp - q11EdgeS002G015082E2LogDown) / q11EdgeS002G015082E2LogDown)) + ((q11EdgeS002G015082E2LogK : Rat) * L2.lo))) = q11EdgeS002G015082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G015082E2LogValue : QI := ⟨((-234044856793 : Rat) / 137438953472), ((-1872358854183 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G015082E2LogValue_exact : logI q11EdgeS002G015082E2LogArgument = q11EdgeS002G015082E2LogValue := by
  refine q11LogI082_exact q11EdgeS002G015082E2LogArgument q11EdgeS002G015082E2LogK q11EdgeS002G015082E2LogPositive q11EdgeS002G015082E2LogValue q11EdgeS002G015082E2LogK_exact q11EdgeS002G015082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082E2LogArgument = N3.frac (4603032810370944052850701377299866379841041) (25269947671577546949142941369822426025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25269947671577546949142941369822426025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25269947671577546949142941369822426024999999 rfl
  have hInt7 : (0 : Int) * 25269947671577546949142941369822426025000000 < (4603032810370944052850701377299866379841041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4603032810370944052850701377299866379841040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G015082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G015082E2LogPositive.lo = N3.frac (-234044856793) (137438953472) := rfl
  have hBridge10 : q11EdgeS002G015082E2LogPositive.hi = N3.frac (-1872358854183) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G015082E2LogValue.lo = N3.frac (-234044856793) (137438953472) := rfl
  have hBridge12 : q11EdgeS002G015082E2LogValue.hi = N3.frac (-1872358854183) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-234044856793 : Int) * 137438953472 = (-234044856793 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS002G015082E2LogPositive.lo = q11EdgeS002G015082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1872358854183 : Int) * 1099511627776 = (-1872358854183 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G015082E2LogPositive.hi = q11EdgeS002G015082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G015082E2AtanMagnitude : Rat := ((1974111700194942141929 : Rat) / 840187958450000000000)
def q11EdgeS002G015082E2AtanReduced : Rat := ((840187958450000000000 : Rat) / 1974111700194942141929)
def q11EdgeS002G015082E2AtanRatio : Rat := ((-293735783294942141929 : Rat) / 4788411358839884283858)
def q11EdgeS002G015082E2AtanDown : Rat := ((-67447402703 : Rat) / 1099511627776)
def q11EdgeS002G015082E2AtanUp : Rat := ((-33723701351 : Rat) / 549755813888)
def q11EdgeS002G015082E2AtanIndex : Nat := 2
theorem q11EdgeS002G015082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G015082E2AtanArgument = q11EdgeS002G015082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS002G015082E2AtanArgument = N3.frac (1974111700194942141929) (840187958450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt5 : (0 : Int) * 840187958450000000000 ≤ (1974111700194942141929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1974111700194942141929 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G015082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G015082E2AtanMagnitude = N3.frac (1974111700194942141929) (840187958450000000000) := rfl
  have hInt8 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1974111700194942141929 : Int) * 840187958450000000000 = (1974111700194942141929 : Int) * 840187958450000000000 := rfl
  have hBridge11 : q11EdgeS002G015082E2AtanArgument = q11EdgeS002G015082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G015082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS002G015082E2AtanMagnitude = q11EdgeS002G015082E2AtanReduced := by
  have hBridge1 : q11EdgeS002G015082E2AtanMagnitude = N3.frac (1974111700194942141929) (840187958450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt5 : (1 : Int) * 840187958450000000000 < (1974111700194942141929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1133923741744942141928 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G015082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1974111700194942141929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1974111700194942141929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 840187958450000000000 * (1974111700194942141929 : Int) = (840187958450000000000 : Int) * 1 * (1974111700194942141929 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G015082E2AtanMagnitude) = N3.frac (840187958450000000000) (1974111700194942141929) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G015082E2AtanReduced = N3.frac (840187958450000000000) (1974111700194942141929) := rfl
  have hInt14 : (1974111700194942141929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1974111700194942141929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (840187958450000000000 : Int) * 1974111700194942141929 = (840187958450000000000 : Int) * 1974111700194942141929 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G015082E2AtanMagnitude) = q11EdgeS002G015082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G015082E2AtanIndex_exact : atIdx q11EdgeS002G015082E2AtanReduced = q11EdgeS002G015082E2AtanIndex := by
  have hBridge1 : q11EdgeS002G015082E2AtanReduced = N3.frac (840187958450000000000) (1974111700194942141929) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1974111700194942141929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1974111700194942141928 rfl
  have hInt12 : (1 : Int) * 1974111700194942141929 ≤ (840187958450000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4747391967405057858071 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G015082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1974111700194942141929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1974111700194942141928 rfl
  have hInt24 : (3 : Int) * 1974111700194942141929 ≤ (840187958450000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 799168567015173574213 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS002G015082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (1974111700194942141929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1974111700194942141928 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (840187958450000000000 : Int) * 8 < (5 : Int) * 1974111700194942141929 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3149054833374710709644 rfl
  have hBridge37 : q11EdgeS002G015082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS002G015082E2AtanIndex]
theorem q11EdgeS002G015082E2AtanRatio_exact : (q11EdgeS002G015082E2AtanReduced - (q11EdgeS002G015082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS002G015082E2AtanReduced * ((q11EdgeS002G015082E2AtanIndex : Rat) / 4)) = q11EdgeS002G015082E2AtanRatio := by
  have hBridge1 : q11EdgeS002G015082E2AtanReduced = N3.frac (840187958450000000000) (1974111700194942141929) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS002G015082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS002G015082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS002G015082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G015082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1974111700194942141929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3948223400389884283858 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((840187958450000000000 : Int) * 2 - (1 : Int) * 1974111700194942141929) * (3948223400389884283858 : Int) = (-293735783294942141929 : Int) * 1974111700194942141929 * 2 := rfl
  have hBridge16 : (q11EdgeS002G015082E2AtanReduced - ((q11EdgeS002G015082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-293735783294942141929) (3948223400389884283858) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1974111700194942141929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1974111700194942141929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (840187958450000000000 : Int) * (1 : Int) * (1974111700194942141929 : Int) = (420093979225000000000 : Int) * 1974111700194942141929 * 2 := rfl
  have hBridge22 : (q11EdgeS002G015082E2AtanReduced * ((q11EdgeS002G015082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (420093979225000000000) (1974111700194942141929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1974111700194942141929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1974111700194942141929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1974111700194942141929 + (420093979225000000000 : Int) * 1) * (1974111700194942141929 : Int) = (2394205679419942141929 : Int) * 1 * 1974111700194942141929 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G015082E2AtanReduced * ((q11EdgeS002G015082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2394205679419942141929) (1974111700194942141929) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3948223400389884283858 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1974111700194942141929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4788411358839884283858 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2394205679419942141929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-293735783294942141929 : Int) * 1974111700194942141929 * (4788411358839884283858 : Int) = (-293735783294942141929 : Int) * 3948223400389884283858 * (2394205679419942141929 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G015082E2AtanReduced - ((q11EdgeS002G015082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G015082E2AtanReduced * ((q11EdgeS002G015082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-293735783294942141929) (4788411358839884283858) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G015082E2AtanRatio = N3.frac (-293735783294942141929) (4788411358839884283858) := rfl
  have hInt35 : (4788411358839884283858 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4788411358839884283858 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-293735783294942141929 : Int) * 4788411358839884283858 = (-293735783294942141929 : Int) * 4788411358839884283858 := rfl
  have hBridge38 : ((q11EdgeS002G015082E2AtanReduced - ((q11EdgeS002G015082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G015082E2AtanReduced * ((q11EdgeS002G015082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G015082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G015082E2AtanDown_exact : rdn q11EdgeS002G015082E2AtanRatio = q11EdgeS002G015082E2AtanDown := by
  have hBridge1 : q11EdgeS002G015082E2AtanRatio = N3.frac (-293735783294942141929) (4788411358839884283858) := rfl
  have hInt2 : 0 < (4788411358839884283858 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-67447402703 : Int) * 4788411358839884283858 ≤ (-293735783294942141929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 612891011196477848270 rfl
  have hInt4 : (-293735783294942141929 : Int) * 1099511627776 < ((-67447402703 : Int)+1) * 4788411358839884283858 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4175520347643406435587 rfl
  have hBridge5 : (rdn q11EdgeS002G015082E2AtanRatio) = N3.frac (-67447402703) 1099511627776 := root129_rdn_cert (-67447402703 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G015082E2AtanDown = N3.frac (-67447402703) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-67447402703 : Int) * 1099511627776 = (-67447402703 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G015082E2AtanRatio) = q11EdgeS002G015082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G015082E2AtanUp_exact : rup q11EdgeS002G015082E2AtanRatio = q11EdgeS002G015082E2AtanUp := by
  have hBridge1 : q11EdgeS002G015082E2AtanRatio = N3.frac (-293735783294942141929) (4788411358839884283858) := rfl
  have hInt2 : 0 < (4788411358839884283858 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-67447402702 : Int)-1) * 4788411358839884283858 < (-293735783294942141929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 612891011196477848269 rfl
  have hInt4 : (-293735783294942141929 : Int) * 1099511627776 ≤ (-67447402702 : Int) * 4788411358839884283858 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4175520347643406435588 rfl
  have hBridge5 : (rup q11EdgeS002G015082E2AtanRatio) = N3.frac (-67447402702) 1099511627776 := root129_rup_cert (-67447402702 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G015082E2AtanUp = N3.frac (-33723701351) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-67447402702 : Int) * 549755813888 = (-33723701351 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G015082E2AtanRatio) = q11EdgeS002G015082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G015082E2AtanH0 : Rat := ((8936298044751297391283438938428232587488585780484983810458162823149261208647876414895400879120422975078656772257585547732773 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G015082E2AtanH1 : Rat := ((2461509858638731452610522740206862639133326306224306875916614896582963215323262941563381473790367163 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G015082E2AtanH2 : Rat := ((1221143564665470664232503480179153901677176456677978863413421164671226208613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G015082E2AtanH3 : Rat := ((144266497632110062593085483565418749467846780108159 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G015082E2AtanH4 : Rat := ((13257241646578495056412055 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G015082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G015082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G015082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G015082E2AtanP1 : Rat := ((4549152131380651706209 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G015082E2AtanP2 : Rat := ((20694785114445126202083812284197822849151681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G015082E2AtanP3 : Rat := ((94143725811842630008215663914390038716978036039794924000890487329 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G015082E2AtanP4 : Rat := ((428274130933059575197669005814556442351165418475759137996559837573745296736141345125761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G015082E2AtanP5 : Rat := ((1948284175549324263525276496497578276044530465422010518542168463752530870443254798961063318043800250329550049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G015082E2AtanP6 : Rat := ((8863041109735404264628862307154071094397571001081844278055689861347043322962330729845866646644740692695261439161828959683109554241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G015082E2AtanH6_exact : hsum (-q11EdgeS002G015082E2AtanDown ^ 2) 6 0 = q11EdgeS002G015082E2AtanH6 := by
  have hBridge1 : q11EdgeS002G015082E2AtanDown = N3.frac (-67447402703) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-67447402703 : Int) * (-67447402703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4549152131380651706209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082E2AtanDown * q11EdgeS002G015082E2AtanDown) = N3.frac (4549152131380651706209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082E2AtanDown ^ 2) = (q11EdgeS002G015082E2AtanDown * q11EdgeS002G015082E2AtanDown) := pow_two q11EdgeS002G015082E2AtanDown
  have hBridge8 : (q11EdgeS002G015082E2AtanDown ^ 2) = N3.frac (4549152131380651706209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082E2AtanDown ^ 2)) = N3.frac (-4549152131380651706209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4549152131380651706209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G015082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G015082E2AtanH5_exact : hsum (-q11EdgeS002G015082E2AtanDown ^ 2) 5 1 = q11EdgeS002G015082E2AtanH5 := by
  have hBridge1 : q11EdgeS002G015082E2AtanDown = N3.frac (-67447402703) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-67447402703 : Int) * (-67447402703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4549152131380651706209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082E2AtanDown * q11EdgeS002G015082E2AtanDown) = N3.frac (4549152131380651706209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082E2AtanDown ^ 2) = (q11EdgeS002G015082E2AtanDown * q11EdgeS002G015082E2AtanDown) := pow_two q11EdgeS002G015082E2AtanDown
  have hBridge8 : (q11EdgeS002G015082E2AtanDown ^ 2) = N3.frac (4549152131380651706209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082E2AtanDown ^ 2)) = N3.frac (-4549152131380651706209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4549152131380651706209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4549152131380651706209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G015082E2AtanDown ^ 2)) * q11EdgeS002G015082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G015082E2AtanDown ^ 2)) * q11EdgeS002G015082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G015082E2AtanDown ^ 2)) * q11EdgeS002G015082E2AtanH6)) = q11EdgeS002G015082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082E2AtanDown ^ 2) 5 0 q11EdgeS002G015082E2AtanH6 q11EdgeS002G015082E2AtanH5 q11EdgeS002G015082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_525eb857d8e3d51e : q11EdgeS002G015082E2AtanH4 = N3.frac (13257241646578495056412055) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G015082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082E2AtanH4_exact : hsum (-q11EdgeS002G015082E2AtanDown ^ 2) 4 2 = q11EdgeS002G015082E2AtanH4 := by
  have hBridge1 : q11EdgeS002G015082E2AtanDown = N3.frac (-67447402703) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-67447402703 : Int) * (-67447402703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4549152131380651706209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082E2AtanDown * q11EdgeS002G015082E2AtanDown) = N3.frac (4549152131380651706209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082E2AtanDown ^ 2) = (q11EdgeS002G015082E2AtanDown * q11EdgeS002G015082E2AtanDown) := pow_two q11EdgeS002G015082E2AtanDown
  have hBridge8 : (q11EdgeS002G015082E2AtanDown ^ 2) = N3.frac (4549152131380651706209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082E2AtanDown ^ 2)) = N3.frac (-4549152131380651706209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4549152131380651706209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082E2AtanH4 = N3.frac (13257241646578495056412055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_525eb857d8e3d51e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4549152131380651706209 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4549152131380651706209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G015082E2AtanDown ^ 2)) * q11EdgeS002G015082E2AtanH5) = N3.frac (-4549152131380651706209) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4549152131380651706209 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13257241646578495056412055 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G015082E2AtanDown ^ 2)) * q11EdgeS002G015082E2AtanH5)) = N3.frac (13257241646578495056412055) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13257241646578495056412055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13257241646578495056412055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G015082E2AtanDown ^ 2)) * q11EdgeS002G015082E2AtanH5)) = q11EdgeS002G015082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082E2AtanDown ^ 2) 4 1 q11EdgeS002G015082E2AtanH5 q11EdgeS002G015082E2AtanH4 q11EdgeS002G015082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0b3208aed486ef07 : q11EdgeS002G015082E2AtanH3 = N3.frac (144266497632110062593085483565418749467846780108159) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G015082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082E2AtanH3_exact : hsum (-q11EdgeS002G015082E2AtanDown ^ 2) 3 3 = q11EdgeS002G015082E2AtanH3 := by
  have hBridge1 : q11EdgeS002G015082E2AtanDown = N3.frac (-67447402703) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-67447402703 : Int) * (-67447402703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4549152131380651706209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082E2AtanDown * q11EdgeS002G015082E2AtanDown) = N3.frac (4549152131380651706209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082E2AtanDown ^ 2) = (q11EdgeS002G015082E2AtanDown * q11EdgeS002G015082E2AtanDown) := pow_two q11EdgeS002G015082E2AtanDown
  have hBridge8 : (q11EdgeS002G015082E2AtanDown ^ 2) = N3.frac (4549152131380651706209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082E2AtanDown ^ 2)) = N3.frac (-4549152131380651706209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4549152131380651706209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082E2AtanH3 = N3.frac (144266497632110062593085483565418749467846780108159) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0b3208aed486ef07
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082E2AtanH4 = N3.frac (13257241646578495056412055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_525eb857d8e3d51e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4549152131380651706209 : Int) * (13257241646578495056412055 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-60309209092760901297044981927609925441505949495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082E2AtanDown ^ 2)) * q11EdgeS002G015082E2AtanH4) = N3.frac (-60309209092760901297044981927609925441505949495) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-60309209092760901297044981927609925441505949495 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144266497632110062593085483565418749467846780108159 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G015082E2AtanDown ^ 2)) * q11EdgeS002G015082E2AtanH4)) = N3.frac (144266497632110062593085483565418749467846780108159) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144266497632110062593085483565418749467846780108159 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144266497632110062593085483565418749467846780108159 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G015082E2AtanDown ^ 2)) * q11EdgeS002G015082E2AtanH4)) = q11EdgeS002G015082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082E2AtanDown ^ 2) 3 2 q11EdgeS002G015082E2AtanH4 q11EdgeS002G015082E2AtanH3 q11EdgeS002G015082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_63b6ca64204ec6b3 : q11EdgeS002G015082E2AtanH2 = N3.frac (1221143564665470664232503480179153901677176456677978863413421164671226208613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G015082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082E2AtanH2_exact : hsum (-q11EdgeS002G015082E2AtanDown ^ 2) 2 4 = q11EdgeS002G015082E2AtanH2 := by
  have hBridge1 : q11EdgeS002G015082E2AtanDown = N3.frac (-67447402703) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-67447402703 : Int) * (-67447402703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4549152131380651706209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082E2AtanDown * q11EdgeS002G015082E2AtanDown) = N3.frac (4549152131380651706209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082E2AtanDown ^ 2) = (q11EdgeS002G015082E2AtanDown * q11EdgeS002G015082E2AtanDown) := pow_two q11EdgeS002G015082E2AtanDown
  have hBridge8 : (q11EdgeS002G015082E2AtanDown ^ 2) = N3.frac (4549152131380651706209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082E2AtanDown ^ 2)) = N3.frac (-4549152131380651706209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4549152131380651706209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082E2AtanH2 = N3.frac (1221143564665470664232503480179153901677176456677978863413421164671226208613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_63b6ca64204ec6b3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082E2AtanH3 = N3.frac (144266497632110062593085483565418749467846780108159) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0b3208aed486ef07
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4549152131380651706209 : Int) * (144266497632110062593085483565418749467846780108159 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-656290245189935233744337567137725958253976771365014912970386564911859231 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082E2AtanDown ^ 2)) * q11EdgeS002G015082E2AtanH3) = N3.frac (-656290245189935233744337567137725958253976771365014912970386564911859231) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-656290245189935233744337567137725958253976771365014912970386564911859231 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221143564665470664232503480179153901677176456677978863413421164671226208613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G015082E2AtanDown ^ 2)) * q11EdgeS002G015082E2AtanH3)) = N3.frac (1221143564665470664232503480179153901677176456677978863413421164671226208613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221143564665470664232503480179153901677176456677978863413421164671226208613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221143564665470664232503480179153901677176456677978863413421164671226208613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G015082E2AtanDown ^ 2)) * q11EdgeS002G015082E2AtanH3)) = q11EdgeS002G015082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082E2AtanDown ^ 2) 2 3 q11EdgeS002G015082E2AtanH3 q11EdgeS002G015082E2AtanH2 q11EdgeS002G015082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_957f7fc88a0d0769 : q11EdgeS002G015082E2AtanH1 = N3.frac (2461509858638731452610522740206862639133326306224306875916614896582963215323262941563381473790367163) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G015082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082E2AtanH1_exact : hsum (-q11EdgeS002G015082E2AtanDown ^ 2) 1 5 = q11EdgeS002G015082E2AtanH1 := by
  have hBridge1 : q11EdgeS002G015082E2AtanDown = N3.frac (-67447402703) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-67447402703 : Int) * (-67447402703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4549152131380651706209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082E2AtanDown * q11EdgeS002G015082E2AtanDown) = N3.frac (4549152131380651706209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082E2AtanDown ^ 2) = (q11EdgeS002G015082E2AtanDown * q11EdgeS002G015082E2AtanDown) := pow_two q11EdgeS002G015082E2AtanDown
  have hBridge8 : (q11EdgeS002G015082E2AtanDown ^ 2) = N3.frac (4549152131380651706209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082E2AtanDown ^ 2)) = N3.frac (-4549152131380651706209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4549152131380651706209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082E2AtanH1 = N3.frac (2461509858638731452610522740206862639133326306224306875916614896582963215323262941563381473790367163) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_957f7fc88a0d0769
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082E2AtanH2 = N3.frac (1221143564665470664232503480179153901677176456677978863413421164671226208613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_63b6ca64204ec6b3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4549152131380651706209 : Int) * (1221143564665470664232503480179153901677176456677978863413421164671226208613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-5555167849919692555727330418970053232797417097627073372218160451700567953376893713139736621378117 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082E2AtanDown ^ 2)) * q11EdgeS002G015082E2AtanH2) = N3.frac (-5555167849919692555727330418970053232797417097627073372218160451700567953376893713139736621378117) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-5555167849919692555727330418970053232797417097627073372218160451700567953376893713139736621378117 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2461509858638731452610522740206862639133326306224306875916614896582963215323262941563381473790367163 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G015082E2AtanDown ^ 2)) * q11EdgeS002G015082E2AtanH2)) = N3.frac (2461509858638731452610522740206862639133326306224306875916614896582963215323262941563381473790367163) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2461509858638731452610522740206862639133326306224306875916614896582963215323262941563381473790367163 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2461509858638731452610522740206862639133326306224306875916614896582963215323262941563381473790367163 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G015082E2AtanDown ^ 2)) * q11EdgeS002G015082E2AtanH2)) = q11EdgeS002G015082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082E2AtanDown ^ 2) 1 4 q11EdgeS002G015082E2AtanH2 q11EdgeS002G015082E2AtanH1 q11EdgeS002G015082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ae4f84b969233b2d : q11EdgeS002G015082E2AtanH0 = N3.frac (8936298044751297391283438938428232587488585780484983810458162823149261208647876414895400879120422975078656772257585547732773) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G015082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082E2AtanH0_exact : hsum (-q11EdgeS002G015082E2AtanDown ^ 2) 0 6 = q11EdgeS002G015082E2AtanH0 := by
  have hBridge1 : q11EdgeS002G015082E2AtanDown = N3.frac (-67447402703) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-67447402703 : Int) * (-67447402703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4549152131380651706209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082E2AtanDown * q11EdgeS002G015082E2AtanDown) = N3.frac (4549152131380651706209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082E2AtanDown ^ 2) = (q11EdgeS002G015082E2AtanDown * q11EdgeS002G015082E2AtanDown) := pow_two q11EdgeS002G015082E2AtanDown
  have hBridge8 : (q11EdgeS002G015082E2AtanDown ^ 2) = N3.frac (4549152131380651706209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082E2AtanDown ^ 2)) = N3.frac (-4549152131380651706209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4549152131380651706209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082E2AtanH0 = N3.frac (8936298044751297391283438938428232587488585780484983810458162823149261208647876414895400879120422975078656772257585547732773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ae4f84b969233b2d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082E2AtanH1 = N3.frac (2461509858638731452610522740206862639133326306224306875916614896582963215323262941563381473790367163) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_957f7fc88a0d0769
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4549152131380651706209 : Int) * (2461509858638731452610522740206862639133326306224306875916614896582963215323262941563381473790367163 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-11197782819840871874320992562203557063844791668275661500071847264082801640478324496320269995254610846747718627984516815067 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082E2AtanDown ^ 2)) * q11EdgeS002G015082E2AtanH1) = N3.frac (-11197782819840871874320992562203557063844791668275661500071847264082801640478324496320269995254610846747718627984516815067) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-11197782819840871874320992562203557063844791668275661500071847264082801640478324496320269995254610846747718627984516815067 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8936298044751297391283438938428232587488585780484983810458162823149261208647876414895400879120422975078656772257585547732773 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G015082E2AtanDown ^ 2)) * q11EdgeS002G015082E2AtanH1)) = N3.frac (8936298044751297391283438938428232587488585780484983810458162823149261208647876414895400879120422975078656772257585547732773) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8936298044751297391283438938428232587488585780484983810458162823149261208647876414895400879120422975078656772257585547732773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8936298044751297391283438938428232587488585780484983810458162823149261208647876414895400879120422975078656772257585547732773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G015082E2AtanDown ^ 2)) * q11EdgeS002G015082E2AtanH1)) = q11EdgeS002G015082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082E2AtanDown ^ 2) 0 5 q11EdgeS002G015082E2AtanH1 q11EdgeS002G015082E2AtanH0 q11EdgeS002G015082E2AtanH1_exact hBridge33
theorem q11EdgeS002G015082E2AtanP0_exact : (q11EdgeS002G015082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G015082E2AtanP0 := by
  have hBridge1 : q11EdgeS002G015082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G015082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_69b4eface7e24971 : q11EdgeS002G015082E2AtanP1 = N3.frac (4549152131380651706209) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G015082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082E2AtanP1_exact : (q11EdgeS002G015082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G015082E2AtanP1 := by
  have hBridge1 : q11EdgeS002G015082E2AtanP1 = N3.frac (4549152131380651706209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_69b4eface7e24971
  have hBridge2 : q11EdgeS002G015082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G015082E2AtanDown = N3.frac (-67447402703) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-67447402703 : Int) * (-67447402703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4549152131380651706209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082E2AtanDown * q11EdgeS002G015082E2AtanDown) = N3.frac (4549152131380651706209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082E2AtanDown ^ 2) = (q11EdgeS002G015082E2AtanDown * q11EdgeS002G015082E2AtanDown) := pow_two q11EdgeS002G015082E2AtanDown
  have hBridge10 : (q11EdgeS002G015082E2AtanDown ^ 2) = N3.frac (4549152131380651706209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4549152131380651706209 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4549152131380651706209 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082E2AtanP0 * (q11EdgeS002G015082E2AtanDown ^ 2)) = N3.frac (4549152131380651706209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4549152131380651706209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4549152131380651706209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082E2AtanP0 * (q11EdgeS002G015082E2AtanDown ^ 2)) = q11EdgeS002G015082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082E2AtanDown ^ 2) 0 q11EdgeS002G015082E2AtanP0 q11EdgeS002G015082E2AtanP1 q11EdgeS002G015082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0af21b3402630998 : q11EdgeS002G015082E2AtanP2 = N3.frac (20694785114445126202083812284197822849151681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G015082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082E2AtanP2_exact : (q11EdgeS002G015082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G015082E2AtanP2 := by
  have hBridge1 : q11EdgeS002G015082E2AtanP2 = N3.frac (20694785114445126202083812284197822849151681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0af21b3402630998
  have hBridge2 : q11EdgeS002G015082E2AtanP1 = N3.frac (4549152131380651706209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_69b4eface7e24971
  have hBridge3 : q11EdgeS002G015082E2AtanDown = N3.frac (-67447402703) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-67447402703 : Int) * (-67447402703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4549152131380651706209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082E2AtanDown * q11EdgeS002G015082E2AtanDown) = N3.frac (4549152131380651706209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082E2AtanDown ^ 2) = (q11EdgeS002G015082E2AtanDown * q11EdgeS002G015082E2AtanDown) := pow_two q11EdgeS002G015082E2AtanDown
  have hBridge10 : (q11EdgeS002G015082E2AtanDown ^ 2) = N3.frac (4549152131380651706209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4549152131380651706209 : Int) * (4549152131380651706209 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (20694785114445126202083812284197822849151681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082E2AtanP1 * (q11EdgeS002G015082E2AtanDown ^ 2)) = N3.frac (20694785114445126202083812284197822849151681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20694785114445126202083812284197822849151681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (20694785114445126202083812284197822849151681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082E2AtanP1 * (q11EdgeS002G015082E2AtanDown ^ 2)) = q11EdgeS002G015082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082E2AtanDown ^ 2) 1 q11EdgeS002G015082E2AtanP1 q11EdgeS002G015082E2AtanP2 q11EdgeS002G015082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2b7d81d988f27206 : q11EdgeS002G015082E2AtanP3 = N3.frac (94143725811842630008215663914390038716978036039794924000890487329) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G015082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082E2AtanP3_exact : (q11EdgeS002G015082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G015082E2AtanP3 := by
  have hBridge1 : q11EdgeS002G015082E2AtanP3 = N3.frac (94143725811842630008215663914390038716978036039794924000890487329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2b7d81d988f27206
  have hBridge2 : q11EdgeS002G015082E2AtanP2 = N3.frac (20694785114445126202083812284197822849151681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0af21b3402630998
  have hBridge3 : q11EdgeS002G015082E2AtanDown = N3.frac (-67447402703) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-67447402703 : Int) * (-67447402703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4549152131380651706209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082E2AtanDown * q11EdgeS002G015082E2AtanDown) = N3.frac (4549152131380651706209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082E2AtanDown ^ 2) = (q11EdgeS002G015082E2AtanDown * q11EdgeS002G015082E2AtanDown) := pow_two q11EdgeS002G015082E2AtanDown
  have hBridge10 : (q11EdgeS002G015082E2AtanDown ^ 2) = N3.frac (4549152131380651706209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20694785114445126202083812284197822849151681 : Int) * (4549152131380651706209 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (94143725811842630008215663914390038716978036039794924000890487329 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082E2AtanP2 * (q11EdgeS002G015082E2AtanDown ^ 2)) = N3.frac (94143725811842630008215663914390038716978036039794924000890487329) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (94143725811842630008215663914390038716978036039794924000890487329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (94143725811842630008215663914390038716978036039794924000890487329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082E2AtanP2 * (q11EdgeS002G015082E2AtanDown ^ 2)) = q11EdgeS002G015082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082E2AtanDown ^ 2) 2 q11EdgeS002G015082E2AtanP2 q11EdgeS002G015082E2AtanP3 q11EdgeS002G015082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_47123d78c99e3e64 : q11EdgeS002G015082E2AtanP4 = N3.frac (428274130933059575197669005814556442351165418475759137996559837573745296736141345125761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G015082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082E2AtanP4_exact : (q11EdgeS002G015082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G015082E2AtanP4 := by
  have hBridge1 : q11EdgeS002G015082E2AtanP4 = N3.frac (428274130933059575197669005814556442351165418475759137996559837573745296736141345125761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_47123d78c99e3e64
  have hBridge2 : q11EdgeS002G015082E2AtanP3 = N3.frac (94143725811842630008215663914390038716978036039794924000890487329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2b7d81d988f27206
  have hBridge3 : q11EdgeS002G015082E2AtanDown = N3.frac (-67447402703) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-67447402703 : Int) * (-67447402703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4549152131380651706209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082E2AtanDown * q11EdgeS002G015082E2AtanDown) = N3.frac (4549152131380651706209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082E2AtanDown ^ 2) = (q11EdgeS002G015082E2AtanDown * q11EdgeS002G015082E2AtanDown) := pow_two q11EdgeS002G015082E2AtanDown
  have hBridge10 : (q11EdgeS002G015082E2AtanDown ^ 2) = N3.frac (4549152131380651706209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (94143725811842630008215663914390038716978036039794924000890487329 : Int) * (4549152131380651706209 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (428274130933059575197669005814556442351165418475759137996559837573745296736141345125761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082E2AtanP3 * (q11EdgeS002G015082E2AtanDown ^ 2)) = N3.frac (428274130933059575197669005814556442351165418475759137996559837573745296736141345125761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (428274130933059575197669005814556442351165418475759137996559837573745296736141345125761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (428274130933059575197669005814556442351165418475759137996559837573745296736141345125761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082E2AtanP3 * (q11EdgeS002G015082E2AtanDown ^ 2)) = q11EdgeS002G015082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082E2AtanDown ^ 2) 3 q11EdgeS002G015082E2AtanP3 q11EdgeS002G015082E2AtanP4 q11EdgeS002G015082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bbe1f392c63cab22 : q11EdgeS002G015082E2AtanP5 = N3.frac (1948284175549324263525276496497578276044530465422010518542168463752530870443254798961063318043800250329550049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G015082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082E2AtanP5_exact : (q11EdgeS002G015082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G015082E2AtanP5 := by
  have hBridge1 : q11EdgeS002G015082E2AtanP5 = N3.frac (1948284175549324263525276496497578276044530465422010518542168463752530870443254798961063318043800250329550049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bbe1f392c63cab22
  have hBridge2 : q11EdgeS002G015082E2AtanP4 = N3.frac (428274130933059575197669005814556442351165418475759137996559837573745296736141345125761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_47123d78c99e3e64
  have hBridge3 : q11EdgeS002G015082E2AtanDown = N3.frac (-67447402703) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-67447402703 : Int) * (-67447402703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4549152131380651706209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082E2AtanDown * q11EdgeS002G015082E2AtanDown) = N3.frac (4549152131380651706209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082E2AtanDown ^ 2) = (q11EdgeS002G015082E2AtanDown * q11EdgeS002G015082E2AtanDown) := pow_two q11EdgeS002G015082E2AtanDown
  have hBridge10 : (q11EdgeS002G015082E2AtanDown ^ 2) = N3.frac (4549152131380651706209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (428274130933059575197669005814556442351165418475759137996559837573745296736141345125761 : Int) * (4549152131380651706209 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1948284175549324263525276496497578276044530465422010518542168463752530870443254798961063318043800250329550049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082E2AtanP4 * (q11EdgeS002G015082E2AtanDown ^ 2)) = N3.frac (1948284175549324263525276496497578276044530465422010518542168463752530870443254798961063318043800250329550049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1948284175549324263525276496497578276044530465422010518542168463752530870443254798961063318043800250329550049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1948284175549324263525276496497578276044530465422010518542168463752530870443254798961063318043800250329550049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082E2AtanP4 * (q11EdgeS002G015082E2AtanDown ^ 2)) = q11EdgeS002G015082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082E2AtanDown ^ 2) 4 q11EdgeS002G015082E2AtanP4 q11EdgeS002G015082E2AtanP5 q11EdgeS002G015082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c241084f0635114b : q11EdgeS002G015082E2AtanP6 = N3.frac (8863041109735404264628862307154071094397571001081844278055689861347043322962330729845866646644740692695261439161828959683109554241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G015082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082E2AtanP6_exact : (q11EdgeS002G015082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G015082E2AtanP6 := by
  have hBridge1 : q11EdgeS002G015082E2AtanP6 = N3.frac (8863041109735404264628862307154071094397571001081844278055689861347043322962330729845866646644740692695261439161828959683109554241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c241084f0635114b
  have hBridge2 : q11EdgeS002G015082E2AtanP5 = N3.frac (1948284175549324263525276496497578276044530465422010518542168463752530870443254798961063318043800250329550049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bbe1f392c63cab22
  have hBridge3 : q11EdgeS002G015082E2AtanDown = N3.frac (-67447402703) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-67447402703 : Int) * (-67447402703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4549152131380651706209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082E2AtanDown * q11EdgeS002G015082E2AtanDown) = N3.frac (4549152131380651706209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082E2AtanDown ^ 2) = (q11EdgeS002G015082E2AtanDown * q11EdgeS002G015082E2AtanDown) := pow_two q11EdgeS002G015082E2AtanDown
  have hBridge10 : (q11EdgeS002G015082E2AtanDown ^ 2) = N3.frac (4549152131380651706209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1948284175549324263525276496497578276044530465422010518542168463752530870443254798961063318043800250329550049 : Int) * (4549152131380651706209 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (8863041109735404264628862307154071094397571001081844278055689861347043322962330729845866646644740692695261439161828959683109554241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082E2AtanP5 * (q11EdgeS002G015082E2AtanDown ^ 2)) = N3.frac (8863041109735404264628862307154071094397571001081844278055689861347043322962330729845866646644740692695261439161828959683109554241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8863041109735404264628862307154071094397571001081844278055689861347043322962330729845866646644740692695261439161828959683109554241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (8863041109735404264628862307154071094397571001081844278055689861347043322962330729845866646644740692695261439161828959683109554241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082E2AtanP5 * (q11EdgeS002G015082E2AtanDown ^ 2)) = q11EdgeS002G015082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082E2AtanDown ^ 2) 5 q11EdgeS002G015082E2AtanP5 q11EdgeS002G015082E2AtanP6 q11EdgeS002G015082E2AtanP5_exact hBridge19
def q11EdgeS002G015082E2AtanSeries : QI := ⟨((-9472527630326363719255059156853394682610892994722594761761806296150114975146035038817833459681773175099403512729096986746212059943910803546610404841643146431367 : Rat) / (45045 * 2 ^ 520)), ((-9472527630185740413127592178925781909814527587687054138231916100295806440067859993317220374686133073461451481439879691440559881800161825285244154964350107432057 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G015082E2AtanShifted : QI := ⟨((5933107796575300765988244537541694143631127670292070641841818344648146760475310114676475540706154618286186212668338867510175998064658518573156876101387531983573852624544444713 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1186621559317742329907435883049032196304771014172070197213461040076819181562096588837244408551381715017556044047263638856957080989523645660403686046617545785554085911722751531 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G015082E2AtanPositive : QI := ⟨((3445653036374357056087157842524047495081115548614315114364095425257704249274843741684476780988595755279779321152306980025088762102422773421017068349105443043142898034706450901 : Rat) / (859165191650390625 * 2 ^ 520)), ((17228265181885196164058449030290045168565677208586655517951763302506475320430528967770075580423257015862849063983924403279484062738336548533251991537782115924954658870233288407 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G015082E2AtanValue : QI := ⟨((1284685881231 : Rat) / 1099511627776), ((1284685881233 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c740727f114559ae : q11EdgeS002G015082E2AtanSeries.lo = N3.frac (-9472527630326363719255059156853394682610892994722594761761806296150114975146035038817833459681773175099403512729096986746212059943910803546610404841643146431367) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bb0eb7c3fd2f499c : q11EdgeS002G015082E2AtanSeries.hi = N3.frac (-9472527630185740413127592178925781909814527587687054138231916100295806440067859993317220374686133073461451481439879691440559881800161825285244154964350107432057) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082E2AtanSeries_exact : atser q11EdgeS002G015082E2AtanRatio = q11EdgeS002G015082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G015082E2AtanRatio q11EdgeS002G015082E2AtanDown q11EdgeS002G015082E2AtanUp q11EdgeS002G015082E2AtanH0 q11EdgeS002G015082E2AtanP6 q11EdgeS002G015082E2AtanSeries
    q11EdgeS002G015082E2AtanDown_exact q11EdgeS002G015082E2AtanUp_exact q11EdgeS002G015082E2AtanH0_exact q11EdgeS002G015082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082E2AtanDown = N3.frac (-67447402703) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G015082E2AtanUp = N3.frac (-33723701351) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G015082E2AtanH0 = N3.frac (8936298044751297391283438938428232587488585780484983810458162823149261208647876414895400879120422975078656772257585547732773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ae4f84b969233b2d
  have hBridge7 : q11EdgeS002G015082E2AtanP6 = N3.frac (8863041109735404264628862307154071094397571001081844278055689861347043322962330729845866646644740692695261439161828959683109554241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c241084f0635114b
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-67447402703 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67447402702 rfl
  have hBridge11 : q11EdgeS002G015082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-67447402703 : Int) * (8936298044751297391283438938428232587488585780484983810458162823149261208647876414895400879120422975078656772257585547732773 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-602730092898372270631607468094879825192890324552330261708407130866491591416609826681226010716655392831823496418775530884405169161885419 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G015082E2AtanDown * q11EdgeS002G015082E2AtanH0) = N3.frac (-602730092898372270631607468094879825192890324552330261708407130866491591416609826681226010716655392831823496418775530884405169161885419) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G015082E2AtanDown) = N3.frac (67447402703) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-67447402703) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (67447402703 : Int) * (8863041109735404264628862307154071094397571001081844278055689861347043322962330729845866646644740692695261439161828959683109554241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (597789102901567825212926454867358310969724898495001999683958419938748265042227607635386068836284029277228468747015212629754241372159548513423 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G015082E2AtanDown) * q11EdgeS002G015082E2AtanP6) = N3.frac (597789102901567825212926454867358310969724898495001999683958419938748265042227607635386068836284029277228468747015212629754241372159548513423) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (597789102901567825212926454867358310969724898495001999683958419938748265042227607635386068836284029277228468747015212629754241372159548513423 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (597789102901567825212926454867358310969724898495001999683958419938748265042227607635386068836284029277228468747015212629754241372159548513423 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G015082E2AtanDown) * q11EdgeS002G015082E2AtanP6) / (13 : Rat)) = N3.frac (597789102901567825212926454867358310969724898495001999683958419938748265042227607635386068836284029277228468747015212629754241372159548513423) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-602730092898372270631607468094879825192890324552330261708407130866491591416609826681226010716655392831823496418775530884405169161885419 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (597789102901567825212926454867358310969724898495001999683958419938748265042227607635386068836284029277228468747015212629754241372159548513423 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-9472527630326363719255059156853394682610892994722594761761806296150114975146035038817833459681773175099403512729096986746212059943910803546610404841643146431367 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G015082E2AtanDown * q11EdgeS002G015082E2AtanH0) - (((-q11EdgeS002G015082E2AtanDown) * q11EdgeS002G015082E2AtanP6) / (13 : Rat))) = N3.frac (-9472527630326363719255059156853394682610892994722594761761806296150114975146035038817833459681773175099403512729096986746212059943910803546610404841643146431367) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-602730092898372270631607468094879825192890324552330261708407130866491591416609826681226010716655392831823496418775530884405169161885419 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (597789102901567825212926454867358310969724898495001999683958419938748265042227607635386068836284029277228468747015212629754241372159548513423 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-9472527630326359576576576048988365957030560763929499741568259725786257165314184863292356717044452261873946477280774095552923643128487279349717695775971948409977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G015082E2AtanDown * q11EdgeS002G015082E2AtanH0) + (((-q11EdgeS002G015082E2AtanDown) * q11EdgeS002G015082E2AtanP6) / (13 : Rat))) = N3.frac (-9472527630326359576576576048988365957030560763929499741568259725786257165314184863292356717044452261873946477280774095552923643128487279349717695775971948409977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-33723701351 : Int) * 1099511627776 - (-67447402703 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G015082E2AtanUp - q11EdgeS002G015082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-9472527630326359576576576048988365957030560763929499741568259725786257165314184863292356717044452261873946477280774095552923643128487279349717695775971948409977 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-9472527630185740413127592178925781909814527587687054138231916100295806440067859993317220374686133073461451481439879691440559881800161825285244154964350107432057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G015082E2AtanDown * q11EdgeS002G015082E2AtanH0) + (((-q11EdgeS002G015082E2AtanDown) * q11EdgeS002G015082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G015082E2AtanUp - q11EdgeS002G015082E2AtanDown)) = N3.frac (-9472527630185740413127592178925781909814527587687054138231916100295806440067859993317220374686133073461451481439879691440559881800161825285244154964350107432057) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G015082E2AtanSeries.lo = N3.frac (-9472527630326363719255059156853394682610892994722594761761806296150114975146035038817833459681773175099403512729096986746212059943910803546610404841643146431367) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c740727f114559ae
  have hBridge53 : q11EdgeS002G015082E2AtanSeries.hi = N3.frac (-9472527630185740413127592178925781909814527587687054138231916100295806440067859993317220374686133073461451481439879691440559881800161825285244154964350107432057) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb0eb7c3fd2f499c
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-9472527630326363719255059156853394682610892994722594761761806296150114975146035038817833459681773175099403512729096986746212059943910803546610404841643146431367 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-9472527630326363719255059156853394682610892994722594761761806296150114975146035038817833459681773175099403512729096986746212059943910803546610404841643146431367 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G015082E2AtanDown * q11EdgeS002G015082E2AtanH0) - (((-q11EdgeS002G015082E2AtanDown) * q11EdgeS002G015082E2AtanP6) / (13 : Rat))) = q11EdgeS002G015082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-9472527630185740413127592178925781909814527587687054138231916100295806440067859993317220374686133073461451481439879691440559881800161825285244154964350107432057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-9472527630185740413127592178925781909814527587687054138231916100295806440067859993317220374686133073461451481439879691440559881800161825285244154964350107432057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G015082E2AtanDown * q11EdgeS002G015082E2AtanH0) + (((-q11EdgeS002G015082E2AtanDown) * q11EdgeS002G015082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G015082E2AtanUp - q11EdgeS002G015082E2AtanDown)) = q11EdgeS002G015082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_ab66b2f72ce1ba72 : q11EdgeS002G015082E2AtanShifted.lo = N3.frac (5933107796575300765988244537541694143631127670292070641841818344648146760475310114676475540706154618286186212668338867510175998064658518573156876101387531983573852624544444713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_208b98ac8a93cc04 : q11EdgeS002G015082E2AtanShifted.hi = N3.frac (1186621559317742329907435883049032196304771014172070197213461040076819181562096588837244408551381715017556044047263638856957080989523645660403686046617545785554085911722751531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082E2AtanShifted_exact : atanS q11EdgeS002G015082E2AtanReduced = q11EdgeS002G015082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G015082E2AtanReduced q11EdgeS002G015082E2AtanRatio q11EdgeS002G015082E2AtanIndex q11EdgeS002G015082E2AtanSeries q11EdgeS002G015082E2AtanShifted
    q11EdgeS002G015082E2AtanIndex_exact q11EdgeS002G015082E2AtanRatio_exact q11EdgeS002G015082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G015082E2AtanSeries.lo = N3.frac (-9472527630326363719255059156853394682610892994722594761761806296150114975146035038817833459681773175099403512729096986746212059943910803546610404841643146431367) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c740727f114559ae
  have hBridge9 : q11EdgeS002G015082E2AtanSeries.hi = N3.frac (-9472527630185740413127592178925781909814527587687054138231916100295806440067859993317220374686133073461451481439879691440559881800161825285244154964350107432057) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb0eb7c3fd2f499c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-9472527630326363719255059156853394682610892994722594761761806296150114975146035038817833459681773175099403512729096986746212059943910803546610404841643146431367 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5933107796575300765988244537541694143631127670292070641841818344648146760475310114676475540706154618286186212668338867510175998064658518573156876101387531983573852624544444713 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS002G015082E2AtanSeries.lo) = N3.frac (5933107796575300765988244537541694143631127670292070641841818344648146760475310114676475540706154618286186212668338867510175998064658518573156876101387531983573852624544444713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-9472527630185740413127592178925781909814527587687054138231916100295806440067859993317220374686133073461451481439879691440559881800161825285244154964350107432057 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1186621559317742329907435883049032196304771014172070197213461040076819181562096588837244408551381715017556044047263638856957080989523645660403686046617545785554085911722751531 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS002G015082E2AtanSeries.hi) = N3.frac (1186621559317742329907435883049032196304771014172070197213461040076819181562096588837244408551381715017556044047263638856957080989523645660403686046617545785554085911722751531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G015082E2AtanShifted.lo = N3.frac (5933107796575300765988244537541694143631127670292070641841818344648146760475310114676475540706154618286186212668338867510175998064658518573156876101387531983573852624544444713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab66b2f72ce1ba72
  have hBridge21 : q11EdgeS002G015082E2AtanShifted.hi = N3.frac (1186621559317742329907435883049032196304771014172070197213461040076819181562096588837244408551381715017556044047263638856957080989523645660403686046617545785554085911722751531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_208b98ac8a93cc04
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (5933107796575300765988244537541694143631127670292070641841818344648146760475310114676475540706154618286186212668338867510175998064658518573156876101387531983573852624544444713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5933107796575300765988244537541694143631127670292070641841818344648146760475310114676475540706154618286186212668338867510175998064658518573156876101387531983573852624544444713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS002G015082E2AtanSeries.lo) = q11EdgeS002G015082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1186621559317742329907435883049032196304771014172070197213461040076819181562096588837244408551381715017556044047263638856957080989523645660403686046617545785554085911722751531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1186621559317742329907435883049032196304771014172070197213461040076819181562096588837244408551381715017556044047263638856957080989523645660403686046617545785554085911722751531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS002G015082E2AtanSeries.hi) = q11EdgeS002G015082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G015082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_53e7307ec4b5543b : q11EdgeS002G015082E2AtanPositive.lo = N3.frac (3445653036374357056087157842524047495081115548614315114364095425257704249274843741684476780988595755279779321152306980025088762102422773421017068349105443043142898034706450901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1692d462c0a825ba : q11EdgeS002G015082E2AtanPositive.hi = N3.frac (17228265181885196164058449030290045168565677208586655517951763302506475320430528967770075580423257015862849063983924403279484062738336548533251991537782115924954658870233288407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082E2AtanPositive_exact : atanP q11EdgeS002G015082E2AtanMagnitude = q11EdgeS002G015082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G015082E2AtanMagnitude q11EdgeS002G015082E2AtanReduced q11EdgeS002G015082E2AtanShifted q11EdgeS002G015082E2AtanPositive
    q11EdgeS002G015082E2AtanReduced_exact q11EdgeS002G015082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082E2AtanMagnitude = N3.frac (1974111700194942141929) (840187958450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt7 : (1 : Int) * 840187958450000000000 < (1974111700194942141929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1133923741744942141928 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G015082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G015082E2AtanShifted.lo = N3.frac (5933107796575300765988244537541694143631127670292070641841818344648146760475310114676475540706154618286186212668338867510175998064658518573156876101387531983573852624544444713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab66b2f72ce1ba72
  have hBridge24 : q11EdgeS002G015082E2AtanShifted.hi = N3.frac (1186621559317742329907435883049032196304771014172070197213461040076819181562096588837244408551381715017556044047263638856957080989523645660403686046617545785554085911722751531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_208b98ac8a93cc04
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1186621559317742329907435883049032196304771014172070197213461040076819181562096588837244408551381715017556044047263638856957080989523645660403686046617545785554085911722751531 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3445653036374357056087157842524047495081115548614315114364095425257704249274843741684476780988595755279779321152306980025088762102422773421017068349105443043142898034706450901 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G015082E2AtanShifted.hi) = N3.frac (3445653036374357056087157842524047495081115548614315114364095425257704249274843741684476780988595755279779321152306980025088762102422773421017068349105443043142898034706450901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (5933107796575300765988244537541694143631127670292070641841818344648146760475310114676475540706154618286186212668338867510175998064658518573156876101387531983573852624544444713 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (17228265181885196164058449030290045168565677208586655517951763302506475320430528967770075580423257015862849063983924403279484062738336548533251991537782115924954658870233288407 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G015082E2AtanShifted.lo) = N3.frac (17228265181885196164058449030290045168565677208586655517951763302506475320430528967770075580423257015862849063983924403279484062738336548533251991537782115924954658870233288407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G015082E2AtanPositive.lo = N3.frac (3445653036374357056087157842524047495081115548614315114364095425257704249274843741684476780988595755279779321152306980025088762102422773421017068349105443043142898034706450901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_53e7307ec4b5543b
  have hBridge46 : q11EdgeS002G015082E2AtanPositive.hi = N3.frac (17228265181885196164058449030290045168565677208586655517951763302506475320430528967770075580423257015862849063983924403279484062738336548533251991537782115924954658870233288407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1692d462c0a825ba
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3445653036374357056087157842524047495081115548614315114364095425257704249274843741684476780988595755279779321152306980025088762102422773421017068349105443043142898034706450901 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3445653036374357056087157842524047495081115548614315114364095425257704249274843741684476780988595755279779321152306980025088762102422773421017068349105443043142898034706450901 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G015082E2AtanShifted.hi) = q11EdgeS002G015082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (17228265181885196164058449030290045168565677208586655517951763302506475320430528967770075580423257015862849063983924403279484062738336548533251991537782115924954658870233288407 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (17228265181885196164058449030290045168565677208586655517951763302506475320430528967770075580423257015862849063983924403279484062738336548533251991537782115924954658870233288407 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G015082E2AtanShifted.lo) = q11EdgeS002G015082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G015082E2AtanValue_exact : atanI q11EdgeS002G015082E2AtanArgument = q11EdgeS002G015082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G015082E2AtanArgument q11EdgeS002G015082E2AtanMagnitude q11EdgeS002G015082E2AtanPositive q11EdgeS002G015082E2AtanValue
    q11EdgeS002G015082E2AtanMagnitude_exact q11EdgeS002G015082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082E2AtanArgument = N3.frac (1974111700194942141929) (840187958450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt7 : (0 : Int) * 840187958450000000000 ≤ (1974111700194942141929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1974111700194942141929 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G015082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G015082E2AtanPositive.lo = N3.frac (3445653036374357056087157842524047495081115548614315114364095425257704249274843741684476780988595755279779321152306980025088762102422773421017068349105443043142898034706450901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_53e7307ec4b5543b
  have hBridge10 : q11EdgeS002G015082E2AtanPositive.hi = N3.frac (17228265181885196164058449030290045168565677208586655517951763302506475320430528967770075580423257015862849063983924403279484062738336548533251991537782115924954658870233288407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1692d462c0a825ba
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1284685881231 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3445653036374357056087157842524047495081115548614315114364095425257704249274843741684476780988595755279779321152306980025088762102422773421017068349105443043142898034706450901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 839338936537873653803265440101226700249394112745422314132197422114328219341489185216926238384044816914776165288847377780737530387694721766574025359970742714081172486331826176 rfl
  have hInt13 : (3445653036374357056087157842524047495081115548614315114364095425257704249274843741684476780988595755279779321152306980025088762102422773421017068349105443043142898034706450901 : Int) * 1099511627776 < ((1284685881231 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2109658662115760556891617157770757375982578706534774754713299771403478717839482121277411787792362238262457648441671490191466296034493428835169645145298095685918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS002G015082E2AtanPositive.lo) = N3.frac (1284685881231) 1099511627776 := root129_rdn_cert (1284685881231 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1284685881233 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (17228265181885196164058449030290045168565677208586655517951763302506475320430528967770075580423257015862849063983924403279484062738336548533251991537782115924954658870233288407 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4197129171286393100379538206494717822640236312910983640322964465047150750671783449098414719440077823463829778986326345322376768762530384302869890603424289405000089241839992831 rfl
  have hInt17 : (17228265181885196164058449030290045168565677208586655517951763302506475320430528967770075580423257015862849063983924403279484062738336548533251991537782115924954658870233288407 : Int) * 1099511627776 ≤ (1284685881233 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10547858821981777953094874782865202558519627783490001703904521502541883935233073083373275411441957452422339289666267994538642363348410368705848461922919902594999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS002G015082E2AtanPositive.hi) = N3.frac (1284685881233) 1099511627776 := root129_rup_cert (1284685881233 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G015082E2AtanValue.lo = N3.frac (1284685881231) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G015082E2AtanValue.hi = N3.frac (1284685881233) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1284685881231 : Int) * 1099511627776 = (1284685881231 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G015082E2AtanPositive.lo) = q11EdgeS002G015082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1284685881233 : Int) * 1099511627776 = (1284685881233 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G015082E2AtanPositive.hi) = q11EdgeS002G015082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G015082E2 : EV := ⟨⟨((-584712425299 : Rat) / 1099511627776), ((-292356212633 : Rat) / 549755813888)⟩, ⟨((-234044856793 : Rat) / 274877906944), ((-1872358854183 : Rat) / 2199023255552)⟩, ⟨((1284685881231 : Rat) / 1099511627776), ((1284685881233 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G015082E2AtU_exact : edge q11EdgeS002G015082E2U q11EdgeS002G015082Y = q11EdgeS002G015082E2 := by
  refine q11Edge082_exact q11EdgeS002G015082E2U q11EdgeS002G015082Y q11EdgeS002G015082E2LogArgument q11EdgeS002G015082E2AtanArgument q11EdgeS002G015082E2LogValue q11EdgeS002G015082E2AtanValue q11EdgeS002G015082E2
    q11EdgeS002G015082E2LogArgument_exact q11EdgeS002G015082E2AtanArgument_exact q11EdgeS002G015082E2LogValue_exact q11EdgeS002G015082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082E2U = N3.frac (1974111700194942141929) (5026922286208286605000) := rfl
  have hBridge5 : q11EdgeS002G015082Y = N3.frac (168037591690000000) (1005384457241657321) := rfl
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
  have hInt17 : 0 < (5026922286208286605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5026922286208286604999 rfl
  have hInt18 : (0 : Int) * 5026922286208286605000 ≤ (1974111700194942141929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1974111700194942141929 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G015082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1005384457241657321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1005384457241657320 rfl
  have hInt22 : (0 : Int) * 1005384457241657321 ≤ (168037591690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168037591690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G015082E2LogValue.lo = N3.frac (-234044856793) (137438953472) := rfl
  have hBridge25 : q11EdgeS002G015082E2LogValue.hi = N3.frac (-1872358854183) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-234044856793 : Int) * (274877906944 : Int) = (-234044856793 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082E2LogValue.lo) = N3.frac (-234044856793) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1872358854183 : Int) * (2199023255552 : Int) = (-1872358854183 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082E2LogValue.hi) = N3.frac (-1872358854183) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G015082E2AtanValue.lo = N3.frac (1284685881231) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G015082E2AtanValue.hi = N3.frac (1284685881233) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-234044856793 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-508922763737 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082E2LogValue.lo) - (1 : Rat)) = N3.frac (-508922763737) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1381789876403081140010871685120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1974111700194942141929 : Int) * (-508922763737 : Int) * (1381789876403081140010871685120000 : Int) = (-1004670382388757916539317188428673 : Int) * 5026922286208286605000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS002G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082E2LogValue.lo) - (1 : Rat))) = N3.frac (-1004670382388757916539317188428673) (1381789876403081140010871685120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8636186727519257125067948032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (168037591690000000 : Int) * (1284685881231 : Int) * (8636186727519257125067948032 : Int) = (1686527512189082910706171875 : Int) * 1005384457241657321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G015082Y * q11EdgeS002G015082E2AtanValue.lo) = N3.frac (1686527512189082910706171875) (8636186727519257125067948032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1381789876403081140010871685120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8636186727519257125067948032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1381789876403081140010871685120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1004670382388757916539317188428673 : Int) * 8636186727519257125067948032 + (1686527512189082910706171875 : Int) * 1381789876403081140010871685120000) * (1381789876403081140010871685120000 : Int) = (-734825980438504650826329688428673 : Int) * 1381789876403081140010871685120000 * 8636186727519257125067948032 := rfl
  have hBridge57 : ((q11EdgeS002G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082E2AtanValue.lo)) = N3.frac (-734825980438504650826329688428673) (1381789876403081140010871685120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1872358854183 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4071382109735 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4071382109735) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2210863802244929824017394696192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1974111700194942141929 : Int) * (-4071382109735 : Int) * (2210863802244929824017394696192000 : Int) = (-1607472611758446269716630364515763 : Int) * 5026922286208286605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082E2LogValue.hi) - (1 : Rat))) = N3.frac (-1607472611758446269716630364515763) (2210863802244929824017394696192000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8636186727519257125067948032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (168037591690000000 : Int) * (1284685881233 : Int) * (8636186727519257125067948032 : Int) = (1686527512191708498076328125 : Int) * 1005384457241657321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G015082Y * q11EdgeS002G015082E2AtanValue.hi) = N3.frac (1686527512191708498076328125) (8636186727519257125067948032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2210863802244929824017394696192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8636186727519257125067948032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2210863802244929824017394696192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1607472611758446269716630364515763 : Int) * 8636186727519257125067948032 + (1686527512191708498076328125 : Int) * 2210863802244929824017394696192000) * (2210863802244929824017394696192000 : Int) = (-1175721568637368894209090364515763 : Int) * 2210863802244929824017394696192000 * 8636186727519257125067948032 := rfl
  have hBridge77 : ((q11EdgeS002G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082E2AtanValue.hi)) = N3.frac (-1175721568637368894209090364515763) (2210863802244929824017394696192000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1381789876403081140010871685120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-584712425299 : Int) * 1381789876403081140010871685120000 ≤ (-734825980438504650826329688428673 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1215640994638311029757087949258752 rfl
  have hInt80 : (-734825980438504650826329688428673 : Int) * 1099511627776 < ((-584712425299 : Int)+1) * 1381789876403081140010871685120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 166148881764770110253783735861247 rfl
  have hBridge81 : (rdn ((q11EdgeS002G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082E2AtanValue.lo))) = N3.frac (-584712425299) 1099511627776 := root129_rdn_cert (-584712425299 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2210863802244929824017394696192000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-584712425266 : Int)-1) * 2210863802244929824017394696192000 < (-1175721568637368894209090364515763 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1828413421804271220203203342630911 rfl
  have hInt84 : (-1175721568637368894209090364515763 : Int) * 1099511627776 ≤ (-584712425266 : Int) * 2210863802244929824017394696192000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 382450380440658603814191353561088 rfl
  have hBridge85 : (rup ((q11EdgeS002G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082E2AtanValue.hi))) = N3.frac (-584712425266) 1099511627776 := root129_rup_cert (-584712425266 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G015082E2.g.lo = N3.frac (-584712425299) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-584712425299 : Int) * 1099511627776 = (-584712425299 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082E2AtanValue.lo))) = q11EdgeS002G015082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G015082E2.g.hi = N3.frac (-292356212633) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-584712425266 : Int) * 549755813888 = (-292356212633 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082E2AtanValue.hi))) = q11EdgeS002G015082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G015082E2.l.lo = N3.frac (-234044856793) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-234044856793 : Int) * 274877906944 = (-234044856793 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082E2LogValue.lo) = q11EdgeS002G015082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G015082E2.l.hi = N3.frac (-1872358854183) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1872358854183 : Int) * 2199023255552 = (-1872358854183 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082E2LogValue.hi) = q11EdgeS002G015082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G015082E2.a.lo = N3.frac (1284685881231) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1284685881231 : Int) * 1099511627776 = (1284685881231 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G015082E2AtanValue.lo = q11EdgeS002G015082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G015082E2.a.hi = N3.frac (1284685881233) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1284685881233 : Int) * 1099511627776 = (1284685881233 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G015082E2AtanValue.hi = q11EdgeS002G015082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G015082E2_exact : edge (q11EdgeS002G015082X - 2) q11EdgeS002G015082Y = q11EdgeS002G015082E2 := by
  rw [q11EdgeS002G015082E2U_exact]
  exact q11EdgeS002G015082E2AtU_exact

end Li2Lean.P0.Q11Data
end
