/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G032.Coordinates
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
def q11EdgeS002G032082E2U : Rat := ((1951556092747072056041 : Rat) / 5037412290602236045000)
def q11EdgeS002G032082E2LogArgument : Rat := ((4789540148874148726740174560461327044593681 : Rat) / 25375522585510466609490674353897242025000000)
def q11EdgeS002G032082E2AtanArgument : Rat := ((1951556092747072056041 : Rat) / 990438774350000000000)
theorem q11EdgeS002G032082E2U_exact : q11EdgeS002G032082X - 2 = q11EdgeS002G032082E2U := by
  have hBridge1 : q11EdgeS002G032082X = N3.frac (12026380673951544146041) (5037412290602236045000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026380673951544146041 : Int) * 1 - (2 : Int) * 5037412290602236045000) * (5037412290602236045000 : Int) = (1951556092747072056041 : Int) * 5037412290602236045000 * 1 := rfl
  have hBridge7 : (q11EdgeS002G032082X - (2 : Rat)) = N3.frac (1951556092747072056041) (5037412290602236045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G032082E2U = N3.frac (1951556092747072056041) (5037412290602236045000) := rfl
  have hInt9 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1951556092747072056041 : Int) * 5037412290602236045000 = (1951556092747072056041 : Int) * 5037412290602236045000 := rfl
  have hBridge12 : (q11EdgeS002G032082X - (2 : Rat)) = q11EdgeS002G032082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G032082E2LogArgument_exact : q11EdgeS002G032082E2U ^ 2 + q11EdgeS002G032082Y ^ 2 = q11EdgeS002G032082E2LogArgument := by
  have hBridge1 : q11EdgeS002G032082E2U = N3.frac (1951556092747072056041) (5037412290602236045000) := rfl
  have hInt2 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1951556092747072056041 : Int) * (1951556092747072056041 : Int) * (25375522585510466609490674353897242025000000 : Int) = (3808571183138218508817674560461327044593681 : Int) * 5037412290602236045000 * 5037412290602236045000 := rfl
  have hBridge6 : (q11EdgeS002G032082E2U * q11EdgeS002G032082E2U) = N3.frac (3808571183138218508817674560461327044593681) (25375522585510466609490674353897242025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082E2U ^ 2) = (q11EdgeS002G032082E2U * q11EdgeS002G032082E2U) := pow_two q11EdgeS002G032082E2U
  have hBridge8 : (q11EdgeS002G032082E2U ^ 2) = N3.frac (3808571183138218508817674560461327044593681) (25375522585510466609490674353897242025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082Y = N3.frac (198087754870000000) (1007482458120447209) := rfl
  have hInt10 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1015020903420418664379626974155889681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (198087754870000000 : Int) * (198087754870000000 : Int) * (1015020903420418664379626974155889681 : Int) = (39238758629437208716900000000000000 : Int) * 1007482458120447209 * 1007482458120447209 := rfl
  have hBridge14 : (q11EdgeS002G032082Y * q11EdgeS002G032082Y) = N3.frac (39238758629437208716900000000000000) (1015020903420418664379626974155889681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G032082Y ^ 2) = (q11EdgeS002G032082Y * q11EdgeS002G032082Y) := pow_two q11EdgeS002G032082Y
  have hBridge16 : (q11EdgeS002G032082Y ^ 2) = N3.frac (39238758629437208716900000000000000) (1015020903420418664379626974155889681) := hBridge15.trans hBridge14
  have hInt17 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1015020903420418664379626974155889681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3808571183138218508817674560461327044593681 : Int) * 1015020903420418664379626974155889681 + (39238758629437208716900000000000000 : Int) * 25375522585510466609490674353897242025000000) * (25375522585510466609490674353897242025000000 : Int) = (4789540148874148726740174560461327044593681 : Int) * 25375522585510466609490674353897242025000000 * 1015020903420418664379626974155889681 := rfl
  have hBridge21 : ((q11EdgeS002G032082E2U ^ 2) + (q11EdgeS002G032082Y ^ 2)) = N3.frac (4789540148874148726740174560461327044593681) (25375522585510466609490674353897242025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G032082E2LogArgument = N3.frac (4789540148874148726740174560461327044593681) (25375522585510466609490674353897242025000000) := rfl
  have hInt23 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4789540148874148726740174560461327044593681 : Int) * 25375522585510466609490674353897242025000000 = (4789540148874148726740174560461327044593681 : Int) * 25375522585510466609490674353897242025000000 := rfl
  have hBridge26 : ((q11EdgeS002G032082E2U ^ 2) + (q11EdgeS002G032082Y ^ 2)) = q11EdgeS002G032082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G032082E2AtanArgument_exact : q11EdgeS002G032082E2U / q11EdgeS002G032082Y = q11EdgeS002G032082E2AtanArgument := by
  have hBridge1 : q11EdgeS002G032082E2U = N3.frac (1951556092747072056041) (5037412290602236045000) := rfl
  have hBridge2 : q11EdgeS002G032082Y = N3.frac (198087754870000000) (1007482458120447209) := rfl
  have hInt3 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (198087754870000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1951556092747072056041 : Int) * 1007482458120447209 * (990438774350000000000 : Int) = (1951556092747072056041 : Int) * 5037412290602236045000 * (198087754870000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G032082E2U / q11EdgeS002G032082Y) = N3.frac (1951556092747072056041) (990438774350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G032082E2AtanArgument = N3.frac (1951556092747072056041) (990438774350000000000) := rfl
  have hInt10 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1951556092747072056041 : Int) * 990438774350000000000 = (1951556092747072056041 : Int) * 990438774350000000000 := rfl
  have hBridge13 : (q11EdgeS002G032082E2U / q11EdgeS002G032082Y) = q11EdgeS002G032082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G032082E2LogK : Int := -2
def q11EdgeS002G032082E2LogDown : Rat := ((830115725521 : Rat) / 1099511627776)
def q11EdgeS002G032082E2LogUp : Rat := ((415057862761 : Rat) / 549755813888)
def q11EdgeS002G032082E2LogY : Rat := ((-269395902255 : Rat) / 1929627353297)
theorem q11EdgeS002G032082E2LogK_exact : logRed q11EdgeS002G032082E2LogArgument = q11EdgeS002G032082E2LogK := by
  have hBridge1 : q11EdgeS002G032082E2LogArgument = N3.frac (4789540148874148726740174560461327044593681) (25375522585510466609490674353897242025000000) := rfl
  have hInt2 : (25375522585510466609490674353897242025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3467599713513341124914428649037028832276721 : Int) * 4789540148874148726740174560461327044593681 + (-654497182949840099535739977988061489271584 : Int) * 25375522585510466609490674353897242025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G032082E2LogArgument.num = (4789540148874148726740174560461327044593681 : Int) ∧ q11EdgeS002G032082E2LogArgument.den = (25375522585510466609490674353897242025000000 : Nat) := N3.canonical hInt2 (3467599713513341124914428649037028832276721) (-654497182949840099535739977988061489271584) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4789540148874148726740174560461327044593681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4789540148874148726740174560461327044593681 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4789540148874148726740174560461327044593681 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25375522585510466609490674353897242025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25375522585510466609490674353897242025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25375522585510466609490674353897242025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3171940323188808326186334294237155253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4789540148874148726740174560461327044593681 : Int) * 8 * (3171940323188808326186334294237155253125000 : Int) = (4789540148874148726740174560461327044593681 : Int) * 25375522585510466609490674353897242025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G032082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4789540148874148726740174560461327044593681) (3171940323188808326186334294237155253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt41 : 0 < (3171940323188808326186334294237155253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3171940323188808326186334294237155253124999 rfl
  have hInt42 : (4 : Int) * 3171940323188808326186334294237155253125000 < (4789540148874148726740174560461327044593681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680859153867212875475186504435360121281042 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G032082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS002G032082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G032082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4789540148874148726740174560461327044593681 : Int) - (Nat.log2 25375522585510466609490674353897242025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS002G032082E2LogArgument (-3) he hBridge43
theorem q11EdgeS002G032082E2LogDown_exact : rdn (q11EdgeS002G032082E2LogArgument / pow2z q11EdgeS002G032082E2LogK) = q11EdgeS002G032082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS002G032082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G032082E2LogK]
  have hBridge9 : pow2z q11EdgeS002G032082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G032082E2LogArgument = N3.frac (4789540148874148726740174560461327044593681) (25375522585510466609490674353897242025000000) := rfl
  have hInt11 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6343880646377616652372668588474310506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4789540148874148726740174560461327044593681 : Int) * 4 * (6343880646377616652372668588474310506250000 : Int) = (4789540148874148726740174560461327044593681 : Int) * 25375522585510466609490674353897242025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS002G032082E2LogArgument / pow2z q11EdgeS002G032082E2LogK) = N3.frac (4789540148874148726740174560461327044593681) (6343880646377616652372668588474310506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6343880646377616652372668588474310506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (830115725521 : Int) * 6343880646377616652372668588474310506250000 ≤ (4789540148874148726740174560461327044593681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 734952385258117794979783932337981827433456 rfl
  have hInt19 : (4789540148874148726740174560461327044593681 : Int) * 1099511627776 < ((830115725521 : Int)+1) * 6343880646377616652372668588474310506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5608928261119498857392884656136328678816543 rfl
  have hBridge20 : (rdn (q11EdgeS002G032082E2LogArgument / pow2z q11EdgeS002G032082E2LogK)) = N3.frac (830115725521) 1099511627776 := root129_rdn_cert (830115725521 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS002G032082E2LogDown = N3.frac (830115725521) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (830115725521 : Int) * 1099511627776 = (830115725521 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS002G032082E2LogArgument / pow2z q11EdgeS002G032082E2LogK)) = q11EdgeS002G032082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS002G032082E2LogUp_exact : rup (q11EdgeS002G032082E2LogArgument / pow2z q11EdgeS002G032082E2LogK) = q11EdgeS002G032082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS002G032082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G032082E2LogK]
  have hBridge16 : pow2z q11EdgeS002G032082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS002G032082E2LogArgument = N3.frac (4789540148874148726740174560461327044593681) (25375522585510466609490674353897242025000000) := rfl
  have hInt18 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6343880646377616652372668588474310506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4789540148874148726740174560461327044593681 : Int) * 4 * (6343880646377616652372668588474310506250000 : Int) = (4789540148874148726740174560461327044593681 : Int) * 25375522585510466609490674353897242025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G032082E2LogArgument / pow2z q11EdgeS002G032082E2LogK) = N3.frac (4789540148874148726740174560461327044593681) (6343880646377616652372668588474310506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6343880646377616652372668588474310506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((830115725522 : Int)-1) * 6343880646377616652372668588474310506250000 < (4789540148874148726740174560461327044593681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 734952385258117794979783932337981827433455 rfl
  have hInt26 : (4789540148874148726740174560461327044593681 : Int) * 1099511627776 ≤ (830115725522 : Int) * 6343880646377616652372668588474310506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5608928261119498857392884656136328678816544 rfl
  have hBridge27 : (rup (q11EdgeS002G032082E2LogArgument / pow2z q11EdgeS002G032082E2LogK)) = N3.frac (830115725522) 1099511627776 := root129_rup_cert (830115725522 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS002G032082E2LogUp = N3.frac (415057862761) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (830115725522 : Int) * 549755813888 = (415057862761 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS002G032082E2LogArgument / pow2z q11EdgeS002G032082E2LogK)) = q11EdgeS002G032082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS002G032082E2LogY_exact : logCoordinate q11EdgeS002G032082E2LogDown = q11EdgeS002G032082E2LogY := by
  have hBridge1 : q11EdgeS002G032082E2LogDown = N3.frac (830115725521) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((830115725521 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-269395902255 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G032082E2LogDown - (1 : Rat)) = N3.frac (-269395902255) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((830115725521 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1929627353297 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G032082E2LogDown + (1 : Rat)) = N3.frac (1929627353297) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1929627353297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1929627353297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-269395902255 : Int) * 1099511627776 * (1929627353297 : Int) = (-269395902255 : Int) * 1099511627776 * (1929627353297 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G032082E2LogDown - (1 : Rat)) / (q11EdgeS002G032082E2LogDown + (1 : Rat))) = N3.frac (-269395902255) (1929627353297) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G032082E2LogDown = ((q11EdgeS002G032082E2LogDown - (1 : Rat)) / (q11EdgeS002G032082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G032082E2LogDown = N3.frac (-269395902255) (1929627353297) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G032082E2LogY = N3.frac (-269395902255) (1929627353297) := rfl
  have hInt23 : (1929627353297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1929627353297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-269395902255 : Int) * 1929627353297 = (-269395902255 : Int) * 1929627353297 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G032082E2LogDown = q11EdgeS002G032082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G032082E2LogH0 : Rat := ((7924518637959697315492787447505804821914000584207997203177229246698843234076212756972482683239707940847185612046423101544964 : Rat) / 7872762557234579840411923508824368426077010012345235460334074185644477514650791828817863275232528618699068566199307818770539)
def q11EdgeS002G032082E2LogH1 : Rat := ((2139442729563219845550098583465006851215658952568714850991435308038787146177062578406452044306967531 : Rat) / 6343099360576350841709023738014950050755566068681933651624159410496081980042240679465892003732542113)
def q11EdgeS002G032082E2LogH2 : Rat := ((575877115434608237443316969045509967754602123438295770972377512073919171744 : Rat) / 2839248273584496992601575033284542000098777657374005905401710407717113163095)
def q11EdgeS002G032082E2LogH3 : Rat := ((22122093003359578014066554224725550539184673108113 : Rat) / 152505839195684415886443632338243949087372528940491)
def q11EdgeS002G032082E2LogH4 : Rat := ((41611246317877907451237524 : Rat) / 368622710536606540420250691)
def q11EdgeS002G032082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G032082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G032082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G032082E2LogP1 : Rat := ((72574152151785514085025 : Rat) / 3723461722591985256770209)
def q11EdgeS002G032082E2LogP2 : Rat := ((5267007560550513964248332833655322662929250625 : Rat) / 13864167199607674171494875667113086280670229903681)
def q11EdgeS002G032082E2LogP3 : Rat := ((382248608083997654387354275679710375158136348514953861166005784390625 : Rat) / 51622695883354490774574091514264400001795957406800107370940189231220239329)
def q11EdgeS002G032082E2LogP4 : Rat := ((27741368642896276023466143129350028481130947348027167382494552565095225481343834224062890625 : Rat) / 192215132138677298233606779939846971235017153596422231867398770015032787274007293317148242537349761)
def q11EdgeS002G032082E2LogP5 : Rat := ((2013306308788325957245191012093145093575097883235806861882001082413190958546917179718835116759561526742353525390625 : Rat) / 715705687021325440037447591711306220552455455667748678212188562331316137695526529892533025021138965336278960563573438070049)
def q11EdgeS002G032082E2LogP6 : Rat := ((146113998382153636936718135305412506492683986900927690425348977876830467504769358587704135516151562579345646143129672357396674902587890625 : Rat) / 2664902730265304688587460533893022294859161145521441410416734521956371830679282005685593686238635786639910892047091892099096014111785437360038370241)
theorem q11EdgeS002G032082E2LogH6_exact : hsum (q11EdgeS002G032082E2LogY ^ 2) 6 0 = q11EdgeS002G032082E2LogH6 := by
  have hBridge1 : q11EdgeS002G032082E2LogY = N3.frac (-269395902255) (1929627353297) := rfl
  have hInt2 : (1929627353297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1929627353297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3723461722591985256770209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-269395902255 : Int) * (-269395902255 : Int) * (3723461722591985256770209 : Int) = (72574152151785514085025 : Int) * 1929627353297 * 1929627353297 := rfl
  have hBridge6 : (q11EdgeS002G032082E2LogY * q11EdgeS002G032082E2LogY) = N3.frac (72574152151785514085025) (3723461722591985256770209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082E2LogY ^ 2) = (q11EdgeS002G032082E2LogY * q11EdgeS002G032082E2LogY) := pow_two q11EdgeS002G032082E2LogY
  have hBridge8 : (q11EdgeS002G032082E2LogY ^ 2) = N3.frac (72574152151785514085025) (3723461722591985256770209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G032082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G032082E2LogH5_exact : hsum (q11EdgeS002G032082E2LogY ^ 2) 5 1 = q11EdgeS002G032082E2LogH5 := by
  have hBridge1 : q11EdgeS002G032082E2LogY = N3.frac (-269395902255) (1929627353297) := rfl
  have hInt2 : (1929627353297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1929627353297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3723461722591985256770209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-269395902255 : Int) * (-269395902255 : Int) * (3723461722591985256770209 : Int) = (72574152151785514085025 : Int) * 1929627353297 * 1929627353297 := rfl
  have hBridge6 : (q11EdgeS002G032082E2LogY * q11EdgeS002G032082E2LogY) = N3.frac (72574152151785514085025) (3723461722591985256770209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082E2LogY ^ 2) = (q11EdgeS002G032082E2LogY * q11EdgeS002G032082E2LogY) := pow_two q11EdgeS002G032082E2LogY
  have hBridge8 : (q11EdgeS002G032082E2LogY ^ 2) = N3.frac (72574152151785514085025) (3723461722591985256770209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3723461722591985256770209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (72574152151785514085025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3723461722591985256770209 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G032082E2LogY ^ 2) * q11EdgeS002G032082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G032082E2LogY ^ 2) * q11EdgeS002G032082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G032082E2LogY ^ 2) * q11EdgeS002G032082E2LogH6)) = q11EdgeS002G032082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082E2LogY ^ 2) 5 0 q11EdgeS002G032082E2LogH6 q11EdgeS002G032082E2LogH5 q11EdgeS002G032082E2LogH6_exact hBridge32
theorem q11EdgeS002G032082E2LogH4_exact : hsum (q11EdgeS002G032082E2LogY ^ 2) 4 2 = q11EdgeS002G032082E2LogH4 := by
  have hBridge1 : q11EdgeS002G032082E2LogY = N3.frac (-269395902255) (1929627353297) := rfl
  have hInt2 : (1929627353297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1929627353297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3723461722591985256770209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-269395902255 : Int) * (-269395902255 : Int) * (3723461722591985256770209 : Int) = (72574152151785514085025 : Int) * 1929627353297 * 1929627353297 := rfl
  have hBridge6 : (q11EdgeS002G032082E2LogY * q11EdgeS002G032082E2LogY) = N3.frac (72574152151785514085025) (3723461722591985256770209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082E2LogY ^ 2) = (q11EdgeS002G032082E2LogY * q11EdgeS002G032082E2LogY) := pow_two q11EdgeS002G032082E2LogY
  have hBridge8 : (q11EdgeS002G032082E2LogY ^ 2) = N3.frac (72574152151785514085025) (3723461722591985256770209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082E2LogH4 = N3.frac (41611246317877907451237524) (368622710536606540420250691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3723461722591985256770209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40958078948511837824472299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (72574152151785514085025 : Int) * (1 : Int) * (40958078948511837824472299 : Int) = (72574152151785514085025 : Int) * 3723461722591985256770209 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G032082E2LogY ^ 2) * q11EdgeS002G032082E2LogH5) = N3.frac (72574152151785514085025) (40958078948511837824472299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40958078948511837824472299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (368622710536606540420250691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40958078948511837824472299 + (72574152151785514085025 : Int) * 9) * (368622710536606540420250691 : Int) = (41611246317877907451237524 : Int) * 9 * 40958078948511837824472299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G032082E2LogY ^ 2) * q11EdgeS002G032082E2LogH5)) = N3.frac (41611246317877907451237524) (368622710536606540420250691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (368622710536606540420250691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (368622710536606540420250691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41611246317877907451237524 : Int) * 368622710536606540420250691 = (41611246317877907451237524 : Int) * 368622710536606540420250691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G032082E2LogY ^ 2) * q11EdgeS002G032082E2LogH5)) = q11EdgeS002G032082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082E2LogY ^ 2) 4 1 q11EdgeS002G032082E2LogH5 q11EdgeS002G032082E2LogH4 q11EdgeS002G032082E2LogH5_exact hBridge32
theorem q11EdgeS002G032082E2LogH3_exact : hsum (q11EdgeS002G032082E2LogY ^ 2) 3 3 = q11EdgeS002G032082E2LogH3 := by
  have hBridge1 : q11EdgeS002G032082E2LogY = N3.frac (-269395902255) (1929627353297) := rfl
  have hInt2 : (1929627353297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1929627353297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3723461722591985256770209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-269395902255 : Int) * (-269395902255 : Int) * (3723461722591985256770209 : Int) = (72574152151785514085025 : Int) * 1929627353297 * 1929627353297 := rfl
  have hBridge6 : (q11EdgeS002G032082E2LogY * q11EdgeS002G032082E2LogY) = N3.frac (72574152151785514085025) (3723461722591985256770209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082E2LogY ^ 2) = (q11EdgeS002G032082E2LogY * q11EdgeS002G032082E2LogY) := pow_two q11EdgeS002G032082E2LogY
  have hBridge8 : (q11EdgeS002G032082E2LogY ^ 2) = N3.frac (72574152151785514085025) (3723461722591985256770209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082E2LogH3 = N3.frac (22122093003359578014066554224725550539184673108113) (152505839195684415886443632338243949087372528940491) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082E2LogH4 = N3.frac (41611246317877907451237524) (368622710536606540420250691) := rfl
  have hInt19 : (3723461722591985256770209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (368622710536606540420250691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (152505839195684415886443632338243949087372528940491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (72574152151785514085025 : Int) * (41611246317877907451237524 : Int) * (152505839195684415886443632338243949087372528940491 : Int) = (335544546833232887431749604976414955274311830900 : Int) * 3723461722591985256770209 * 368622710536606540420250691 := rfl
  have hBridge23 : ((q11EdgeS002G032082E2LogY ^ 2) * q11EdgeS002G032082E2LogH4) = N3.frac (335544546833232887431749604976414955274311830900) (152505839195684415886443632338243949087372528940491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (152505839195684415886443632338243949087372528940491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (152505839195684415886443632338243949087372528940491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 152505839195684415886443632338243949087372528940491 + (335544546833232887431749604976414955274311830900 : Int) * 7) * (152505839195684415886443632338243949087372528940491 : Int) = (22122093003359578014066554224725550539184673108113 : Int) * 7 * 152505839195684415886443632338243949087372528940491 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G032082E2LogY ^ 2) * q11EdgeS002G032082E2LogH4)) = N3.frac (22122093003359578014066554224725550539184673108113) (152505839195684415886443632338243949087372528940491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (152505839195684415886443632338243949087372528940491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (152505839195684415886443632338243949087372528940491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22122093003359578014066554224725550539184673108113 : Int) * 152505839195684415886443632338243949087372528940491 = (22122093003359578014066554224725550539184673108113 : Int) * 152505839195684415886443632338243949087372528940491 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G032082E2LogY ^ 2) * q11EdgeS002G032082E2LogH4)) = q11EdgeS002G032082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082E2LogY ^ 2) 3 2 q11EdgeS002G032082E2LogH4 q11EdgeS002G032082E2LogH3 q11EdgeS002G032082E2LogH4_exact hBridge32
theorem q11EdgeS002G032082E2LogH2_exact : hsum (q11EdgeS002G032082E2LogY ^ 2) 2 4 = q11EdgeS002G032082E2LogH2 := by
  have hBridge1 : q11EdgeS002G032082E2LogY = N3.frac (-269395902255) (1929627353297) := rfl
  have hInt2 : (1929627353297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1929627353297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3723461722591985256770209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-269395902255 : Int) * (-269395902255 : Int) * (3723461722591985256770209 : Int) = (72574152151785514085025 : Int) * 1929627353297 * 1929627353297 := rfl
  have hBridge6 : (q11EdgeS002G032082E2LogY * q11EdgeS002G032082E2LogY) = N3.frac (72574152151785514085025) (3723461722591985256770209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082E2LogY ^ 2) = (q11EdgeS002G032082E2LogY * q11EdgeS002G032082E2LogY) := pow_two q11EdgeS002G032082E2LogY
  have hBridge8 : (q11EdgeS002G032082E2LogY ^ 2) = N3.frac (72574152151785514085025) (3723461722591985256770209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082E2LogH2 = N3.frac (575877115434608237443316969045509967754602123438295770972377512073919171744) (2839248273584496992601575033284542000098777657374005905401710407717113163095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082E2LogH3 = N3.frac (22122093003359578014066554224725550539184673108113) (152505839195684415886443632338243949087372528940491) := rfl
  have hInt19 : (3723461722591985256770209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (152505839195684415886443632338243949087372528940491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (567849654716899398520315006656908400019755531474801181080342081543422632619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (72574152151785514085025 : Int) * (22122093003359578014066554224725550539184673108113 : Int) * (567849654716899398520315006656908400019755531474801181080342081543422632619 : Int) = (1605492143541767784600392477720313546969318392698917978407086106099307825 : Int) * 3723461722591985256770209 * 152505839195684415886443632338243949087372528940491 := rfl
  have hBridge23 : ((q11EdgeS002G032082E2LogY ^ 2) * q11EdgeS002G032082E2LogH3) = N3.frac (1605492143541767784600392477720313546969318392698917978407086106099307825) (567849654716899398520315006656908400019755531474801181080342081543422632619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (567849654716899398520315006656908400019755531474801181080342081543422632619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2839248273584496992601575033284542000098777657374005905401710407717113163095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 567849654716899398520315006656908400019755531474801181080342081543422632619 + (1605492143541767784600392477720313546969318392698917978407086106099307825 : Int) * 5) * (2839248273584496992601575033284542000098777657374005905401710407717113163095 : Int) = (575877115434608237443316969045509967754602123438295770972377512073919171744 : Int) * 5 * 567849654716899398520315006656908400019755531474801181080342081543422632619 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G032082E2LogY ^ 2) * q11EdgeS002G032082E2LogH3)) = N3.frac (575877115434608237443316969045509967754602123438295770972377512073919171744) (2839248273584496992601575033284542000098777657374005905401710407717113163095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2839248273584496992601575033284542000098777657374005905401710407717113163095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2839248273584496992601575033284542000098777657374005905401710407717113163095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (575877115434608237443316969045509967754602123438295770972377512073919171744 : Int) * 2839248273584496992601575033284542000098777657374005905401710407717113163095 = (575877115434608237443316969045509967754602123438295770972377512073919171744 : Int) * 2839248273584496992601575033284542000098777657374005905401710407717113163095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G032082E2LogY ^ 2) * q11EdgeS002G032082E2LogH3)) = q11EdgeS002G032082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082E2LogY ^ 2) 2 3 q11EdgeS002G032082E2LogH3 q11EdgeS002G032082E2LogH2 q11EdgeS002G032082E2LogH3_exact hBridge32
theorem q11EdgeS002G032082E2LogH1_exact : hsum (q11EdgeS002G032082E2LogY ^ 2) 1 5 = q11EdgeS002G032082E2LogH1 := by
  have hBridge1 : q11EdgeS002G032082E2LogY = N3.frac (-269395902255) (1929627353297) := rfl
  have hInt2 : (1929627353297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1929627353297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3723461722591985256770209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-269395902255 : Int) * (-269395902255 : Int) * (3723461722591985256770209 : Int) = (72574152151785514085025 : Int) * 1929627353297 * 1929627353297 := rfl
  have hBridge6 : (q11EdgeS002G032082E2LogY * q11EdgeS002G032082E2LogY) = N3.frac (72574152151785514085025) (3723461722591985256770209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082E2LogY ^ 2) = (q11EdgeS002G032082E2LogY * q11EdgeS002G032082E2LogY) := pow_two q11EdgeS002G032082E2LogY
  have hBridge8 : (q11EdgeS002G032082E2LogY ^ 2) = N3.frac (72574152151785514085025) (3723461722591985256770209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082E2LogH1 = N3.frac (2139442729563219845550098583465006851215658952568714850991435308038787146177062578406452044306967531) (6343099360576350841709023738014950050755566068681933651624159410496081980042240679465892003732542113) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082E2LogH2 = N3.frac (575877115434608237443316969045509967754602123438295770972377512073919171744) (2839248273584496992601575033284542000098777657374005905401710407717113163095) := rfl
  have hInt19 : (3723461722591985256770209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2839248273584496992601575033284542000098777657374005905401710407717113163095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2114366453525450280569674579338316683585188689560644550541386470165360660014080226488630667910847371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (72574152151785514085025 : Int) * (575877115434608237443316969045509967754602123438295770972377512073919171744 : Int) * (2114366453525450280569674579338316683585188689560644550541386470165360660014080226488630667910847371 : Int) = (8358758679256521660141334708896722543490087669356766816682945957808828720994117305940458798706720 : Int) * 3723461722591985256770209 * 2839248273584496992601575033284542000098777657374005905401710407717113163095 := rfl
  have hBridge23 : ((q11EdgeS002G032082E2LogY ^ 2) * q11EdgeS002G032082E2LogH2) = N3.frac (8358758679256521660141334708896722543490087669356766816682945957808828720994117305940458798706720) (2114366453525450280569674579338316683585188689560644550541386470165360660014080226488630667910847371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2114366453525450280569674579338316683585188689560644550541386470165360660014080226488630667910847371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6343099360576350841709023738014950050755566068681933651624159410496081980042240679465892003732542113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2114366453525450280569674579338316683585188689560644550541386470165360660014080226488630667910847371 + (8358758679256521660141334708896722543490087669356766816682945957808828720994117305940458798706720 : Int) * 3) * (6343099360576350841709023738014950050755566068681933651624159410496081980042240679465892003732542113 : Int) = (2139442729563219845550098583465006851215658952568714850991435308038787146177062578406452044306967531 : Int) * 3 * 2114366453525450280569674579338316683585188689560644550541386470165360660014080226488630667910847371 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G032082E2LogY ^ 2) * q11EdgeS002G032082E2LogH2)) = N3.frac (2139442729563219845550098583465006851215658952568714850991435308038787146177062578406452044306967531) (6343099360576350841709023738014950050755566068681933651624159410496081980042240679465892003732542113) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6343099360576350841709023738014950050755566068681933651624159410496081980042240679465892003732542113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6343099360576350841709023738014950050755566068681933651624159410496081980042240679465892003732542113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2139442729563219845550098583465006851215658952568714850991435308038787146177062578406452044306967531 : Int) * 6343099360576350841709023738014950050755566068681933651624159410496081980042240679465892003732542113 = (2139442729563219845550098583465006851215658952568714850991435308038787146177062578406452044306967531 : Int) * 6343099360576350841709023738014950050755566068681933651624159410496081980042240679465892003732542113 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G032082E2LogY ^ 2) * q11EdgeS002G032082E2LogH2)) = q11EdgeS002G032082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082E2LogY ^ 2) 1 4 q11EdgeS002G032082E2LogH2 q11EdgeS002G032082E2LogH1 q11EdgeS002G032082E2LogH2_exact hBridge32
theorem q11EdgeS002G032082E2LogH0_exact : hsum (q11EdgeS002G032082E2LogY ^ 2) 0 6 = q11EdgeS002G032082E2LogH0 := by
  have hBridge1 : q11EdgeS002G032082E2LogY = N3.frac (-269395902255) (1929627353297) := rfl
  have hInt2 : (1929627353297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1929627353297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3723461722591985256770209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-269395902255 : Int) * (-269395902255 : Int) * (3723461722591985256770209 : Int) = (72574152151785514085025 : Int) * 1929627353297 * 1929627353297 := rfl
  have hBridge6 : (q11EdgeS002G032082E2LogY * q11EdgeS002G032082E2LogY) = N3.frac (72574152151785514085025) (3723461722591985256770209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082E2LogY ^ 2) = (q11EdgeS002G032082E2LogY * q11EdgeS002G032082E2LogY) := pow_two q11EdgeS002G032082E2LogY
  have hBridge8 : (q11EdgeS002G032082E2LogY ^ 2) = N3.frac (72574152151785514085025) (3723461722591985256770209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082E2LogH0 = N3.frac (7924518637959697315492787447505804821914000584207997203177229246698843234076212756972482683239707940847185612046423101544964) (7872762557234579840411923508824368426077010012345235460334074185644477514650791828817863275232528618699068566199307818770539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082E2LogH1 = N3.frac (2139442729563219845550098583465006851215658952568714850991435308038787146177062578406452044306967531) (6343099360576350841709023738014950050755566068681933651624159410496081980042240679465892003732542113) := rfl
  have hInt19 : (3723461722591985256770209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6343099360576350841709023738014950050755566068681933651624159410496081980042240679465892003732542113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7872762557234579840411923508824368426077010012345235460334074185644477514650791828817863275232528618699068566199307818770539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (72574152151785514085025 : Int) * (2139442729563219845550098583465006851215658952568714850991435308038787146177062578406452044306967531 : Int) * (7872762557234579840411923508824368426077010012345235460334074185644477514650791828817863275232528618699068566199307818770539 : Int) = (51756080725117475080863938681436395836990571862761742843155061054365719425420928154619408007179322148117045847115282774425 : Int) * 3723461722591985256770209 * 6343099360576350841709023738014950050755566068681933651624159410496081980042240679465892003732542113 := rfl
  have hBridge23 : ((q11EdgeS002G032082E2LogY ^ 2) * q11EdgeS002G032082E2LogH1) = N3.frac (51756080725117475080863938681436395836990571862761742843155061054365719425420928154619408007179322148117045847115282774425) (7872762557234579840411923508824368426077010012345235460334074185644477514650791828817863275232528618699068566199307818770539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7872762557234579840411923508824368426077010012345235460334074185644477514650791828817863275232528618699068566199307818770539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7872762557234579840411923508824368426077010012345235460334074185644477514650791828817863275232528618699068566199307818770539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7872762557234579840411923508824368426077010012345235460334074185644477514650791828817863275232528618699068566199307818770539 + (51756080725117475080863938681436395836990571862761742843155061054365719425420928154619408007179322148117045847115282774425 : Int) * 1) * (7872762557234579840411923508824368426077010012345235460334074185644477514650791828817863275232528618699068566199307818770539 : Int) = (7924518637959697315492787447505804821914000584207997203177229246698843234076212756972482683239707940847185612046423101544964 : Int) * 1 * 7872762557234579840411923508824368426077010012345235460334074185644477514650791828817863275232528618699068566199307818770539 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G032082E2LogY ^ 2) * q11EdgeS002G032082E2LogH1)) = N3.frac (7924518637959697315492787447505804821914000584207997203177229246698843234076212756972482683239707940847185612046423101544964) (7872762557234579840411923508824368426077010012345235460334074185644477514650791828817863275232528618699068566199307818770539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7872762557234579840411923508824368426077010012345235460334074185644477514650791828817863275232528618699068566199307818770539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7872762557234579840411923508824368426077010012345235460334074185644477514650791828817863275232528618699068566199307818770539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7924518637959697315492787447505804821914000584207997203177229246698843234076212756972482683239707940847185612046423101544964 : Int) * 7872762557234579840411923508824368426077010012345235460334074185644477514650791828817863275232528618699068566199307818770539 = (7924518637959697315492787447505804821914000584207997203177229246698843234076212756972482683239707940847185612046423101544964 : Int) * 7872762557234579840411923508824368426077010012345235460334074185644477514650791828817863275232528618699068566199307818770539 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G032082E2LogY ^ 2) * q11EdgeS002G032082E2LogH1)) = q11EdgeS002G032082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082E2LogY ^ 2) 0 5 q11EdgeS002G032082E2LogH1 q11EdgeS002G032082E2LogH0 q11EdgeS002G032082E2LogH1_exact hBridge32
theorem q11EdgeS002G032082E2LogP0_exact : (q11EdgeS002G032082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G032082E2LogP0 := by
  have hBridge1 : q11EdgeS002G032082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G032082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G032082E2LogP1_exact : (q11EdgeS002G032082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G032082E2LogP1 := by
  have hBridge1 : q11EdgeS002G032082E2LogP1 = N3.frac (72574152151785514085025) (3723461722591985256770209) := rfl
  have hBridge2 : q11EdgeS002G032082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G032082E2LogY = N3.frac (-269395902255) (1929627353297) := rfl
  have hInt4 : (1929627353297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1929627353297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3723461722591985256770209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-269395902255 : Int) * (-269395902255 : Int) * (3723461722591985256770209 : Int) = (72574152151785514085025 : Int) * 1929627353297 * 1929627353297 := rfl
  have hBridge8 : (q11EdgeS002G032082E2LogY * q11EdgeS002G032082E2LogY) = N3.frac (72574152151785514085025) (3723461722591985256770209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082E2LogY ^ 2) = (q11EdgeS002G032082E2LogY * q11EdgeS002G032082E2LogY) := pow_two q11EdgeS002G032082E2LogY
  have hBridge10 : (q11EdgeS002G032082E2LogY ^ 2) = N3.frac (72574152151785514085025) (3723461722591985256770209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3723461722591985256770209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3723461722591985256770209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (72574152151785514085025 : Int) * (3723461722591985256770209 : Int) = (72574152151785514085025 : Int) * 1 * 3723461722591985256770209 := rfl
  have hBridge15 : (q11EdgeS002G032082E2LogP0 * (q11EdgeS002G032082E2LogY ^ 2)) = N3.frac (72574152151785514085025) (3723461722591985256770209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3723461722591985256770209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3723461722591985256770209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (72574152151785514085025 : Int) * 3723461722591985256770209 = (72574152151785514085025 : Int) * 3723461722591985256770209 := rfl
  have hBridge19 : (q11EdgeS002G032082E2LogP0 * (q11EdgeS002G032082E2LogY ^ 2)) = q11EdgeS002G032082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082E2LogY ^ 2) 0 q11EdgeS002G032082E2LogP0 q11EdgeS002G032082E2LogP1 q11EdgeS002G032082E2LogP0_exact hBridge19
theorem q11EdgeS002G032082E2LogP2_exact : (q11EdgeS002G032082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G032082E2LogP2 := by
  have hBridge1 : q11EdgeS002G032082E2LogP2 = N3.frac (5267007560550513964248332833655322662929250625) (13864167199607674171494875667113086280670229903681) := rfl
  have hBridge2 : q11EdgeS002G032082E2LogP1 = N3.frac (72574152151785514085025) (3723461722591985256770209) := rfl
  have hBridge3 : q11EdgeS002G032082E2LogY = N3.frac (-269395902255) (1929627353297) := rfl
  have hInt4 : (1929627353297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1929627353297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3723461722591985256770209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-269395902255 : Int) * (-269395902255 : Int) * (3723461722591985256770209 : Int) = (72574152151785514085025 : Int) * 1929627353297 * 1929627353297 := rfl
  have hBridge8 : (q11EdgeS002G032082E2LogY * q11EdgeS002G032082E2LogY) = N3.frac (72574152151785514085025) (3723461722591985256770209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082E2LogY ^ 2) = (q11EdgeS002G032082E2LogY * q11EdgeS002G032082E2LogY) := pow_two q11EdgeS002G032082E2LogY
  have hBridge10 : (q11EdgeS002G032082E2LogY ^ 2) = N3.frac (72574152151785514085025) (3723461722591985256770209) := hBridge9.trans hBridge8
  have hInt11 : (3723461722591985256770209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3723461722591985256770209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13864167199607674171494875667113086280670229903681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (72574152151785514085025 : Int) * (72574152151785514085025 : Int) * (13864167199607674171494875667113086280670229903681 : Int) = (5267007560550513964248332833655322662929250625 : Int) * 3723461722591985256770209 * 3723461722591985256770209 := rfl
  have hBridge15 : (q11EdgeS002G032082E2LogP1 * (q11EdgeS002G032082E2LogY ^ 2)) = N3.frac (5267007560550513964248332833655322662929250625) (13864167199607674171494875667113086280670229903681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13864167199607674171494875667113086280670229903681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13864167199607674171494875667113086280670229903681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5267007560550513964248332833655322662929250625 : Int) * 13864167199607674171494875667113086280670229903681 = (5267007560550513964248332833655322662929250625 : Int) * 13864167199607674171494875667113086280670229903681 := rfl
  have hBridge19 : (q11EdgeS002G032082E2LogP1 * (q11EdgeS002G032082E2LogY ^ 2)) = q11EdgeS002G032082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082E2LogY ^ 2) 1 q11EdgeS002G032082E2LogP1 q11EdgeS002G032082E2LogP2 q11EdgeS002G032082E2LogP1_exact hBridge19
theorem q11EdgeS002G032082E2LogP3_exact : (q11EdgeS002G032082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G032082E2LogP3 := by
  have hBridge1 : q11EdgeS002G032082E2LogP3 = N3.frac (382248608083997654387354275679710375158136348514953861166005784390625) (51622695883354490774574091514264400001795957406800107370940189231220239329) := rfl
  have hBridge2 : q11EdgeS002G032082E2LogP2 = N3.frac (5267007560550513964248332833655322662929250625) (13864167199607674171494875667113086280670229903681) := rfl
  have hBridge3 : q11EdgeS002G032082E2LogY = N3.frac (-269395902255) (1929627353297) := rfl
  have hInt4 : (1929627353297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1929627353297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3723461722591985256770209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-269395902255 : Int) * (-269395902255 : Int) * (3723461722591985256770209 : Int) = (72574152151785514085025 : Int) * 1929627353297 * 1929627353297 := rfl
  have hBridge8 : (q11EdgeS002G032082E2LogY * q11EdgeS002G032082E2LogY) = N3.frac (72574152151785514085025) (3723461722591985256770209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082E2LogY ^ 2) = (q11EdgeS002G032082E2LogY * q11EdgeS002G032082E2LogY) := pow_two q11EdgeS002G032082E2LogY
  have hBridge10 : (q11EdgeS002G032082E2LogY ^ 2) = N3.frac (72574152151785514085025) (3723461722591985256770209) := hBridge9.trans hBridge8
  have hInt11 : (13864167199607674171494875667113086280670229903681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3723461722591985256770209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51622695883354490774574091514264400001795957406800107370940189231220239329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5267007560550513964248332833655322662929250625 : Int) * (72574152151785514085025 : Int) * (51622695883354490774574091514264400001795957406800107370940189231220239329 : Int) = (382248608083997654387354275679710375158136348514953861166005784390625 : Int) * 13864167199607674171494875667113086280670229903681 * 3723461722591985256770209 := rfl
  have hBridge15 : (q11EdgeS002G032082E2LogP2 * (q11EdgeS002G032082E2LogY ^ 2)) = N3.frac (382248608083997654387354275679710375158136348514953861166005784390625) (51622695883354490774574091514264400001795957406800107370940189231220239329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51622695883354490774574091514264400001795957406800107370940189231220239329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (51622695883354490774574091514264400001795957406800107370940189231220239329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (382248608083997654387354275679710375158136348514953861166005784390625 : Int) * 51622695883354490774574091514264400001795957406800107370940189231220239329 = (382248608083997654387354275679710375158136348514953861166005784390625 : Int) * 51622695883354490774574091514264400001795957406800107370940189231220239329 := rfl
  have hBridge19 : (q11EdgeS002G032082E2LogP2 * (q11EdgeS002G032082E2LogY ^ 2)) = q11EdgeS002G032082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082E2LogY ^ 2) 2 q11EdgeS002G032082E2LogP2 q11EdgeS002G032082E2LogP3 q11EdgeS002G032082E2LogP2_exact hBridge19
theorem q11EdgeS002G032082E2LogP4_exact : (q11EdgeS002G032082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G032082E2LogP4 := by
  have hBridge1 : q11EdgeS002G032082E2LogP4 = N3.frac (27741368642896276023466143129350028481130947348027167382494552565095225481343834224062890625) (192215132138677298233606779939846971235017153596422231867398770015032787274007293317148242537349761) := rfl
  have hBridge2 : q11EdgeS002G032082E2LogP3 = N3.frac (382248608083997654387354275679710375158136348514953861166005784390625) (51622695883354490774574091514264400001795957406800107370940189231220239329) := rfl
  have hBridge3 : q11EdgeS002G032082E2LogY = N3.frac (-269395902255) (1929627353297) := rfl
  have hInt4 : (1929627353297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1929627353297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3723461722591985256770209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-269395902255 : Int) * (-269395902255 : Int) * (3723461722591985256770209 : Int) = (72574152151785514085025 : Int) * 1929627353297 * 1929627353297 := rfl
  have hBridge8 : (q11EdgeS002G032082E2LogY * q11EdgeS002G032082E2LogY) = N3.frac (72574152151785514085025) (3723461722591985256770209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082E2LogY ^ 2) = (q11EdgeS002G032082E2LogY * q11EdgeS002G032082E2LogY) := pow_two q11EdgeS002G032082E2LogY
  have hBridge10 : (q11EdgeS002G032082E2LogY ^ 2) = N3.frac (72574152151785514085025) (3723461722591985256770209) := hBridge9.trans hBridge8
  have hInt11 : (51622695883354490774574091514264400001795957406800107370940189231220239329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3723461722591985256770209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (192215132138677298233606779939846971235017153596422231867398770015032787274007293317148242537349761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (382248608083997654387354275679710375158136348514953861166005784390625 : Int) * (72574152151785514085025 : Int) * (192215132138677298233606779939846971235017153596422231867398770015032787274007293317148242537349761 : Int) = (27741368642896276023466143129350028481130947348027167382494552565095225481343834224062890625 : Int) * 51622695883354490774574091514264400001795957406800107370940189231220239329 * 3723461722591985256770209 := rfl
  have hBridge15 : (q11EdgeS002G032082E2LogP3 * (q11EdgeS002G032082E2LogY ^ 2)) = N3.frac (27741368642896276023466143129350028481130947348027167382494552565095225481343834224062890625) (192215132138677298233606779939846971235017153596422231867398770015032787274007293317148242537349761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (192215132138677298233606779939846971235017153596422231867398770015032787274007293317148242537349761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (192215132138677298233606779939846971235017153596422231867398770015032787274007293317148242537349761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27741368642896276023466143129350028481130947348027167382494552565095225481343834224062890625 : Int) * 192215132138677298233606779939846971235017153596422231867398770015032787274007293317148242537349761 = (27741368642896276023466143129350028481130947348027167382494552565095225481343834224062890625 : Int) * 192215132138677298233606779939846971235017153596422231867398770015032787274007293317148242537349761 := rfl
  have hBridge19 : (q11EdgeS002G032082E2LogP3 * (q11EdgeS002G032082E2LogY ^ 2)) = q11EdgeS002G032082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082E2LogY ^ 2) 3 q11EdgeS002G032082E2LogP3 q11EdgeS002G032082E2LogP4 q11EdgeS002G032082E2LogP3_exact hBridge19
theorem q11EdgeS002G032082E2LogP5_exact : (q11EdgeS002G032082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G032082E2LogP5 := by
  have hBridge1 : q11EdgeS002G032082E2LogP5 = N3.frac (2013306308788325957245191012093145093575097883235806861882001082413190958546917179718835116759561526742353525390625) (715705687021325440037447591711306220552455455667748678212188562331316137695526529892533025021138965336278960563573438070049) := rfl
  have hBridge2 : q11EdgeS002G032082E2LogP4 = N3.frac (27741368642896276023466143129350028481130947348027167382494552565095225481343834224062890625) (192215132138677298233606779939846971235017153596422231867398770015032787274007293317148242537349761) := rfl
  have hBridge3 : q11EdgeS002G032082E2LogY = N3.frac (-269395902255) (1929627353297) := rfl
  have hInt4 : (1929627353297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1929627353297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3723461722591985256770209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-269395902255 : Int) * (-269395902255 : Int) * (3723461722591985256770209 : Int) = (72574152151785514085025 : Int) * 1929627353297 * 1929627353297 := rfl
  have hBridge8 : (q11EdgeS002G032082E2LogY * q11EdgeS002G032082E2LogY) = N3.frac (72574152151785514085025) (3723461722591985256770209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082E2LogY ^ 2) = (q11EdgeS002G032082E2LogY * q11EdgeS002G032082E2LogY) := pow_two q11EdgeS002G032082E2LogY
  have hBridge10 : (q11EdgeS002G032082E2LogY ^ 2) = N3.frac (72574152151785514085025) (3723461722591985256770209) := hBridge9.trans hBridge8
  have hInt11 : (192215132138677298233606779939846971235017153596422231867398770015032787274007293317148242537349761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3723461722591985256770209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (715705687021325440037447591711306220552455455667748678212188562331316137695526529892533025021138965336278960563573438070049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27741368642896276023466143129350028481130947348027167382494552565095225481343834224062890625 : Int) * (72574152151785514085025 : Int) * (715705687021325440037447591711306220552455455667748678212188562331316137695526529892533025021138965336278960563573438070049 : Int) = (2013306308788325957245191012093145093575097883235806861882001082413190958546917179718835116759561526742353525390625 : Int) * 192215132138677298233606779939846971235017153596422231867398770015032787274007293317148242537349761 * 3723461722591985256770209 := rfl
  have hBridge15 : (q11EdgeS002G032082E2LogP4 * (q11EdgeS002G032082E2LogY ^ 2)) = N3.frac (2013306308788325957245191012093145093575097883235806861882001082413190958546917179718835116759561526742353525390625) (715705687021325440037447591711306220552455455667748678212188562331316137695526529892533025021138965336278960563573438070049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (715705687021325440037447591711306220552455455667748678212188562331316137695526529892533025021138965336278960563573438070049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (715705687021325440037447591711306220552455455667748678212188562331316137695526529892533025021138965336278960563573438070049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2013306308788325957245191012093145093575097883235806861882001082413190958546917179718835116759561526742353525390625 : Int) * 715705687021325440037447591711306220552455455667748678212188562331316137695526529892533025021138965336278960563573438070049 = (2013306308788325957245191012093145093575097883235806861882001082413190958546917179718835116759561526742353525390625 : Int) * 715705687021325440037447591711306220552455455667748678212188562331316137695526529892533025021138965336278960563573438070049 := rfl
  have hBridge19 : (q11EdgeS002G032082E2LogP4 * (q11EdgeS002G032082E2LogY ^ 2)) = q11EdgeS002G032082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082E2LogY ^ 2) 4 q11EdgeS002G032082E2LogP4 q11EdgeS002G032082E2LogP5 q11EdgeS002G032082E2LogP4_exact hBridge19
theorem q11EdgeS002G032082E2LogP6_exact : (q11EdgeS002G032082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G032082E2LogP6 := by
  have hBridge1 : q11EdgeS002G032082E2LogP6 = N3.frac (146113998382153636936718135305412506492683986900927690425348977876830467504769358587704135516151562579345646143129672357396674902587890625) (2664902730265304688587460533893022294859161145521441410416734521956371830679282005685593686238635786639910892047091892099096014111785437360038370241) := rfl
  have hBridge2 : q11EdgeS002G032082E2LogP5 = N3.frac (2013306308788325957245191012093145093575097883235806861882001082413190958546917179718835116759561526742353525390625) (715705687021325440037447591711306220552455455667748678212188562331316137695526529892533025021138965336278960563573438070049) := rfl
  have hBridge3 : q11EdgeS002G032082E2LogY = N3.frac (-269395902255) (1929627353297) := rfl
  have hInt4 : (1929627353297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1929627353297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3723461722591985256770209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-269395902255 : Int) * (-269395902255 : Int) * (3723461722591985256770209 : Int) = (72574152151785514085025 : Int) * 1929627353297 * 1929627353297 := rfl
  have hBridge8 : (q11EdgeS002G032082E2LogY * q11EdgeS002G032082E2LogY) = N3.frac (72574152151785514085025) (3723461722591985256770209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082E2LogY ^ 2) = (q11EdgeS002G032082E2LogY * q11EdgeS002G032082E2LogY) := pow_two q11EdgeS002G032082E2LogY
  have hBridge10 : (q11EdgeS002G032082E2LogY ^ 2) = N3.frac (72574152151785514085025) (3723461722591985256770209) := hBridge9.trans hBridge8
  have hInt11 : (715705687021325440037447591711306220552455455667748678212188562331316137695526529892533025021138965336278960563573438070049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3723461722591985256770209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2664902730265304688587460533893022294859161145521441410416734521956371830679282005685593686238635786639910892047091892099096014111785437360038370241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2013306308788325957245191012093145093575097883235806861882001082413190958546917179718835116759561526742353525390625 : Int) * (72574152151785514085025 : Int) * (2664902730265304688587460533893022294859161145521441410416734521956371830679282005685593686238635786639910892047091892099096014111785437360038370241 : Int) = (146113998382153636936718135305412506492683986900927690425348977876830467504769358587704135516151562579345646143129672357396674902587890625 : Int) * 715705687021325440037447591711306220552455455667748678212188562331316137695526529892533025021138965336278960563573438070049 * 3723461722591985256770209 := rfl
  have hBridge15 : (q11EdgeS002G032082E2LogP5 * (q11EdgeS002G032082E2LogY ^ 2)) = N3.frac (146113998382153636936718135305412506492683986900927690425348977876830467504769358587704135516151562579345646143129672357396674902587890625) (2664902730265304688587460533893022294859161145521441410416734521956371830679282005685593686238635786639910892047091892099096014111785437360038370241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2664902730265304688587460533893022294859161145521441410416734521956371830679282005685593686238635786639910892047091892099096014111785437360038370241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2664902730265304688587460533893022294859161145521441410416734521956371830679282005685593686238635786639910892047091892099096014111785437360038370241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (146113998382153636936718135305412506492683986900927690425348977876830467504769358587704135516151562579345646143129672357396674902587890625 : Int) * 2664902730265304688587460533893022294859161145521441410416734521956371830679282005685593686238635786639910892047091892099096014111785437360038370241 = (146113998382153636936718135305412506492683986900927690425348977876830467504769358587704135516151562579345646143129672357396674902587890625 : Int) * 2664902730265304688587460533893022294859161145521441410416734521956371830679282005685593686238635786639910892047091892099096014111785437360038370241 := rfl
  have hBridge19 : (q11EdgeS002G032082E2LogP5 * (q11EdgeS002G032082E2LogY ^ 2)) = q11EdgeS002G032082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082E2LogY ^ 2) 5 q11EdgeS002G032082E2LogP5 q11EdgeS002G032082E2LogP6 q11EdgeS002G032082E2LogP5_exact hBridge19
def q11EdgeS002G032082E2LogPositive : QI := ⟨((-114579462635 : Rat) / 68719476736), ((-1833271402123 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G032082E2LogPositive_exact : logPos q11EdgeS002G032082E2LogArgument q11EdgeS002G032082E2LogK = q11EdgeS002G032082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G032082E2LogArgument q11EdgeS002G032082E2LogK q11EdgeS002G032082E2LogDown q11EdgeS002G032082E2LogUp q11EdgeS002G032082E2LogY q11EdgeS002G032082E2LogH0 q11EdgeS002G032082E2LogP6 q11EdgeS002G032082E2LogPositive
    q11EdgeS002G032082E2LogDown_exact q11EdgeS002G032082E2LogUp_exact q11EdgeS002G032082E2LogY_exact q11EdgeS002G032082E2LogH0_exact q11EdgeS002G032082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082E2LogDown = N3.frac (830115725521) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G032082E2LogUp = N3.frac (415057862761) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G032082E2LogY = N3.frac (-269395902255) (1929627353297) := rfl
  have hBridge7 : q11EdgeS002G032082E2LogH0 = N3.frac (7924518637959697315492787447505804821914000584207997203177229246698843234076212756972482683239707940847185612046423101544964) (7872762557234579840411923508824368426077010012345235460334074185644477514650791828817863275232528618699068566199307818770539) := rfl
  have hBridge8 : q11EdgeS002G032082E2LogP6 = N3.frac (146113998382153636936718135305412506492683986900927690425348977876830467504769358587704135516151562579345646143129672357396674902587890625) (2664902730265304688587460533893022294859161145521441410416734521956371830679282005685593686238635786639910892047091892099096014111785437360038370241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (830115725521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 830115725520 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G032082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1929627353297 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1929627353296 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-269395902255 : Int) * 1 < (0 : Int) * 1929627353297 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 269395902254 rfl
  have hBridge16 : q11EdgeS002G032082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G032082E2LogY) = N3.frac (269395902255) (1929627353297) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-269395902255) (1929627353297))
  have hInt18 : (1929627353297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7872762557234579840411923508824368426077010012345235460334074185644477514650791828817863275232528618699068566199307818770539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15191497976452283777019892602573579470028594426821105997152710998270003778800035977847127804061760050741090980714298980927593307128117083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-269395902255 : Int) * (7924518637959697315492787447505804821914000584207997203177229246698843234076212756972482683239707940847185612046423101544964 : Int) * (15191497976452283777019892602573579470028594426821105997152710998270003778800035977847127804061760050741090980714298980927593307128117083 : Int) = (-2134832848409716350633880864365764739349451783399310511136446225585408853308763497097943014658724487167215737034700548386181061231493820 : Int) * 1929627353297 * 7872762557234579840411923508824368426077010012345235460334074185644477514650791828817863275232528618699068566199307818770539 := rfl
  have hBridge22 : (q11EdgeS002G032082E2LogY * q11EdgeS002G032082E2LogH0) = N3.frac (-2134832848409716350633880864365764739349451783399310511136446225585408853308763497097943014658724487167215737034700548386181061231493820) (15191497976452283777019892602573579470028594426821105997152710998270003778800035977847127804061760050741090980714298980927593307128117083) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (15191497976452283777019892602573579470028594426821105997152710998270003778800035977847127804061760050741090980714298980927593307128117083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15191497976452283777019892602573579470028594426821105997152710998270003778800035977847127804061760050741090980714298980927593307128117083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2134832848409716350633880864365764739349451783399310511136446225585408853308763497097943014658724487167215737034700548386181061231493820 : Int) * (15191497976452283777019892602573579470028594426821105997152710998270003778800035977847127804061760050741090980714298980927593307128117083 : Int) = (-4269665696819432701267761728731529478698903566798621022272892451170817706617526994195886029317448974334431474069401096772362122462987640 : Int) * 1 * 15191497976452283777019892602573579470028594426821105997152710998270003778800035977847127804061760050741090980714298980927593307128117083 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G032082E2LogY * q11EdgeS002G032082E2LogH0)) = N3.frac (-4269665696819432701267761728731529478698903566798621022272892451170817706617526994195886029317448974334431474069401096772362122462987640) (15191497976452283777019892602573579470028594426821105997152710998270003778800035977847127804061760050741090980714298980927593307128117083) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1929627353297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2664902730265304688587460533893022294859161145521441410416734521956371830679282005685593686238635786639910892047091892099096014111785437360038370241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5142269202195788984866306271518435174565296250606157653746898161400164310138469562283369850698792624117918847408752214036926547356806695788198423242506198034577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (269395902255 : Int) * (146113998382153636936718135305412506492683986900927690425348977876830467504769358587704135516151562579345646143129672357396674902587890625 : Int) * (5142269202195788984866306271518435174565296250606157653746898161400164310138469562283369850698792624117918847408752214036926547356806695788198423242506198034577 : Int) = (39362512426245889312596876399222772171557648207766016458650212618370778053120799872412188136368440326390915370234378954183410058319579029359130859375 : Int) * 1929627353297 * 2664902730265304688587460533893022294859161145521441410416734521956371830679282005685593686238635786639910892047091892099096014111785437360038370241 := rfl
  have hBridge32 : ((-q11EdgeS002G032082E2LogY) * q11EdgeS002G032082E2LogP6) = N3.frac (39362512426245889312596876399222772171557648207766016458650212618370778053120799872412188136368440326390915370234378954183410058319579029359130859375) (5142269202195788984866306271518435174565296250606157653746898161400164310138469562283369850698792624117918847408752214036926547356806695788198423242506198034577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1929627353297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1929627353297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3723461722591985256770209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-269395902255 : Int) * (-269395902255 : Int) * (3723461722591985256770209 : Int) = (72574152151785514085025 : Int) * 1929627353297 * 1929627353297 := rfl
  have hBridge37 : (q11EdgeS002G032082E2LogY * q11EdgeS002G032082E2LogY) = N3.frac (72574152151785514085025) (3723461722591985256770209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G032082E2LogY ^ 2) = (q11EdgeS002G032082E2LogY * q11EdgeS002G032082E2LogY) := pow_two q11EdgeS002G032082E2LogY
  have hBridge39 : (q11EdgeS002G032082E2LogY ^ 2) = N3.frac (72574152151785514085025) (3723461722591985256770209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3723461722591985256770209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3723461722591985256770209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3723461722591985256770209 - (72574152151785514085025 : Int) * 1) * (3723461722591985256770209 : Int) = (3650887570440199742685184 : Int) * 1 * 3723461722591985256770209 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G032082E2LogY ^ 2)) = N3.frac (3650887570440199742685184) (3723461722591985256770209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5142269202195788984866306271518435174565296250606157653746898161400164310138469562283369850698792624117918847408752214036926547356806695788198423242506198034577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3723461722591985256770209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5042041012599735367261033298993023196138979931743391815778059014475865191587834737225482676023892955255221644857212002531651140423106434841452209403060396490752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3650887570440199742685184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (39362512426245889312596876399222772171557648207766016458650212618370778053120799872412188136368440326390915370234378954183410058319579029359130859375 : Int) * 3723461722591985256770209 * (5042041012599735367261033298993023196138979931743391815778059014475865191587834737225482676023892955255221644857212002531651140423106434841452209403060396490752 : Int) = (39362512426245889312596876399222772171557648207766016458650212618370778053120799872412188136368440326390915370234378954183410058319579029359130859375 : Int) * 5142269202195788984866306271518435174565296250606157653746898161400164310138469562283369850698792624117918847408752214036926547356806695788198423242506198034577 * (3650887570440199742685184 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G032082E2LogY) * q11EdgeS002G032082E2LogP6) / ((1 : Rat) - (q11EdgeS002G032082E2LogY ^ 2))) = N3.frac (39362512426245889312596876399222772171557648207766016458650212618370778053120799872412188136368440326390915370234378954183410058319579029359130859375) (5042041012599735367261033298993023196138979931743391815778059014475865191587834737225482676023892955255221644857212002531651140423106434841452209403060396490752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5042041012599735367261033298993023196138979931743391815778059014475865191587834737225482676023892955255221644857212002531651140423106434841452209403060396490752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2521020506299867683630516649496511598069489965871695907889029507237932595793917368612741338011946477627610822428606001265825570211553217420726104701530198245376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (39362512426245889312596876399222772171557648207766016458650212618370778053120799872412188136368440326390915370234378954183410058319579029359130859375 : Int) * (2521020506299867683630516649496511598069489965871695907889029507237932595793917368612741338011946477627610822428606001265825570211553217420726104701530198245376 : Int) = (39362512426245889312596876399222772171557648207766016458650212618370778053120799872412188136368440326390915370234378954183410058319579029359130859375 : Int) * 1 * 5042041012599735367261033298993023196138979931743391815778059014475865191587834737225482676023892955255221644857212002531651140423106434841452209403060396490752 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G032082E2LogY) * q11EdgeS002G032082E2LogP6) / ((1 : Rat) - (q11EdgeS002G032082E2LogY ^ 2)))) = N3.frac (39362512426245889312596876399222772171557648207766016458650212618370778053120799872412188136368440326390915370234378954183410058319579029359130859375) (2521020506299867683630516649496511598069489965871695907889029507237932595793917368612741338011946477627610822428606001265825570211553217420726104701530198245376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS002G032082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS002G032082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS002G032082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS002G032082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((415057862761 : Int) * 1099511627776 - (830115725521 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G032082E2LogUp - q11EdgeS002G032082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (830115725521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (830115725521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (830115725521 : Int) = (1 : Int) * 1099511627776 * (830115725521 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G032082E2LogUp - q11EdgeS002G032082E2LogDown) / q11EdgeS002G032082E2LogDown) = N3.frac (1) (830115725521) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (15191497976452283777019892602573579470028594426821105997152710998270003778800035977847127804061760050741090980714298980927593307128117083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2521020506299867683630516649496511598069489965871695907889029507237932595793917368612741338011946477627610822428606001265825570211553217420726104701530198245376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (27731225569298544519935683144461627578764389624588654986779324579617258553733091054740154718131411253903719046714666013924081272327085391627987151716832180699136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4269665696819432701267761728731529478698903566798621022272892451170817706617526994195886029317448974334431474069401096772362122462987640 : Int) * 2521020506299867683630516649496511598069489965871695907889029507237932595793917368612741338011946477627610822428606001265825570211553217420726104701530198245376 - (39362512426245889312596876399222772171557648207766016458650212618370778053120799872412188136368440326390915370234378954183410058319579029359130859375 : Int) * 15191497976452283777019892602573579470028594426821105997152710998270003778800035977847127804061760050741090980714298980927593307128117083) * (27731225569298544519935683144461627578764389624588654986779324579617258553733091054740154718131411253903719046714666013924081272327085391627987151716832180699136 : Int) = (-7794034711659468198989537609259371041771925554277927292024055420745162423277082129031486340889443163532495013294691117164066738726726870676159635420384741016005 : Int) * 15191497976452283777019892602573579470028594426821105997152710998270003778800035977847127804061760050741090980714298980927593307128117083 * 2521020506299867683630516649496511598069489965871695907889029507237932595793917368612741338011946477627610822428606001265825570211553217420726104701530198245376 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G032082E2LogY * q11EdgeS002G032082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G032082E2LogY) * q11EdgeS002G032082E2LogP6) / ((1 : Rat) - (q11EdgeS002G032082E2LogY ^ 2))))) = N3.frac (-7794034711659468198989537609259371041771925554277927292024055420745162423277082129031486340889443163532495013294691117164066738726726870676159635420384741016005) (27731225569298544519935683144461627578764389624588654986779324579617258553733091054740154718131411253903719046714666013924081272327085391627987151716832180699136) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G032082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (27731225569298544519935683144461627578764389624588654986779324579617258553733091054740154718131411253903719046714666013924081272327085391627987151716832180699136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (13223278793954155216186372349005521573431200802130057805432951249893788601748033072824551924768167139961108706815083510362663875735800453008645606859603968000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7794034711659468198989537609259371041771925554277927292024055420745162423277082129031486340889443163532495013294691117164066738726726870676159635420384741016005 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 27731225569298544519935683144461627578764389624588654986779324579617258553733091054740154718131411253903719046714666013924081272327085391627987151716832180699136) * (13223278793954155216186372349005521573431200802130057805432951249893788601748033072824551924768167139961108706815083510362663875735800453008645606859603968000000000000000000000 : Int) = (-22047842190419086926969402380007962859250546052420574974585778334220473345287656992602434058869598456442985539190320866364416785138075920637878104702174880513638641526067156873 : Int) * 27731225569298544519935683144461627578764389624588654986779324579617258553733091054740154718131411253903719046714666013924081272327085391627987151716832180699136 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G032082E2LogY * q11EdgeS002G032082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G032082E2LogY) * q11EdgeS002G032082E2LogP6) / ((1 : Rat) - (q11EdgeS002G032082E2LogY ^ 2))))) + ((q11EdgeS002G032082E2LogK : Rat) * L2.hi)) = N3.frac (-22047842190419086926969402380007962859250546052420574974585778334220473345287656992602434058869598456442985539190320866364416785138075920637878104702174880513638641526067156873) (13223278793954155216186372349005521573431200802130057805432951249893788601748033072824551924768167139961108706815083510362663875735800453008645606859603968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (15191497976452283777019892602573579470028594426821105997152710998270003778800035977847127804061760050741090980714298980927593307128117083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2521020506299867683630516649496511598069489965871695907889029507237932595793917368612741338011946477627610822428606001265825570211553217420726104701530198245376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (27731225569298544519935683144461627578764389624588654986779324579617258553733091054740154718131411253903719046714666013924081272327085391627987151716832180699136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4269665696819432701267761728731529478698903566798621022272892451170817706617526994195886029317448974334431474069401096772362122462987640 : Int) * 2521020506299867683630516649496511598069489965871695907889029507237932595793917368612741338011946477627610822428606001265825570211553217420726104701530198245376 + (39362512426245889312596876399222772171557648207766016458650212618370778053120799872412188136368440326390915370234378954183410058319579029359130859375 : Int) * 15191497976452283777019892602573579470028594426821105997152710998270003778800035977847127804061760050741090980714298980927593307128117083) * (27731225569298544519935683144461627578764389624588654986779324579617258553733091054740154718131411253903719046714666013924081272327085391627987151716832180699136 : Int) = (-7794034710793492925612128044382239760989024566503659031453203058654857745672925011862828743696375024532389326114090979018910401734691849393128896774483862109755 : Int) * 15191497976452283777019892602573579470028594426821105997152710998270003778800035977847127804061760050741090980714298980927593307128117083 * 2521020506299867683630516649496511598069489965871695907889029507237932595793917368612741338011946477627610822428606001265825570211553217420726104701530198245376 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G032082E2LogY * q11EdgeS002G032082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082E2LogY) * q11EdgeS002G032082E2LogP6) / ((1 : Rat) - (q11EdgeS002G032082E2LogY ^ 2))))) = N3.frac (-7794034710793492925612128044382239760989024566503659031453203058654857745672925011862828743696375024532389326114090979018910401734691849393128896774483862109755) (27731225569298544519935683144461627578764389624588654986779324579617258553733091054740154718131411253903719046714666013924081272327085391627987151716832180699136) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (27731225569298544519935683144461627578764389624588654986779324579617258553733091054740154718131411253903719046714666013924081272327085391627987151716832180699136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (830115725521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (27731225569298544519935683144461627578764389624588654986779324579617258553733091054740154718131411253903719046714666013924081272327085391627987151716832180699136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7794034710793492925612128044382239760989024566503659031453203058654857745672925011862828743696375024532389326114090979018910401734691849393128896774483862109755 : Int) * 830115725521 + (1 : Int) * 27731225569298544519935683144461627578764389624588654986779324579617258553733091054740154718131411253903719046714666013924081272327085391627987151716832180699136) * (27731225569298544519935683144461627578764389624588654986779324579617258553733091054740154718131411253903719046714666013924081272327085391627987151716832180699136 : Int) = (-7794034710760086468275238323075712121913447811683854960926204266718693719891006712313264546500354905796528817758439248420239819543254977202099778539069376314939 : Int) * 27731225569298544519935683144461627578764389624588654986779324579617258553733091054740154718131411253903719046714666013924081272327085391627987151716832180699136 * 830115725521 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G032082E2LogY * q11EdgeS002G032082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082E2LogY) * q11EdgeS002G032082E2LogP6) / ((1 : Rat) - (q11EdgeS002G032082E2LogY ^ 2))))) + ((q11EdgeS002G032082E2LogUp - q11EdgeS002G032082E2LogDown) / q11EdgeS002G032082E2LogDown)) = N3.frac (-7794034710760086468275238323075712121913447811683854960926204266718693719891006712313264546500354905796528817758439248420239819543254977202099778539069376314939) (27731225569298544519935683144461627578764389624588654986779324579617258553733091054740154718131411253903719046714666013924081272327085391627987151716832180699136) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G032082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (27731225569298544519935683144461627578764389624588654986779324579617258553733091054740154718131411253903719046714666013924081272327085391627987151716832180699136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (13223278793954155216186372349005521573431200802130057805432951249893788601748033072824551924768167139961108706815083510362663875735800453008645606859603968000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7794034710760086468275238323075712121913447811683854960926204266718693719891006712313264546500354905796528817758439248420239819543254977202099778539069376314939 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 27731225569298544519935683144461627578764389624588654986779324579617258553733091054740154718131411253903719046714666013924081272327085391627987151716832180699136) * (13223278793954155216186372349005521573431200802130057805432951249893788601748033072824551924768167139961108706815083510362663875735800453008645606859603968000000000000000000000 : Int) = (-22047842189990228298329341126783467920925451300641497641967360626168960620716603456245767345395060397282063247924587771552197948698513492400960599711611709372814335847015917687 : Int) * 27731225569298544519935683144461627578764389624588654986779324579617258553733091054740154718131411253903719046714666013924081272327085391627987151716832180699136 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G032082E2LogY * q11EdgeS002G032082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082E2LogY) * q11EdgeS002G032082E2LogP6) / ((1 : Rat) - (q11EdgeS002G032082E2LogY ^ 2))))) + ((q11EdgeS002G032082E2LogUp - q11EdgeS002G032082E2LogDown) / q11EdgeS002G032082E2LogDown)) + ((q11EdgeS002G032082E2LogK : Rat) * L2.lo)) = N3.frac (-22047842189990228298329341126783467920925451300641497641967360626168960620716603456245767345395060397282063247924587771552197948698513492400960599711611709372814335847015917687) (13223278793954155216186372349005521573431200802130057805432951249893788601748033072824551924768167139961108706815083510362663875735800453008645606859603968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (13223278793954155216186372349005521573431200802130057805432951249893788601748033072824551924768167139961108706815083510362663875735800453008645606859603968000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1833271402160 : Int) * 13223278793954155216186372349005521573431200802130057805432951249893788601748033072824551924768167139961108706815083510362663875735800453008645606859603968000000000000000000000 ≤ (-22047842190419086926969402380007962859250546052420574974585778334220473345287656992602434058869598456442985539190320866364416785138075920637878104702174880513638641526067156873 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8868245244499518756721653290027827299690372387260036161043969058790579541668636306049796246614661678693758039977226950888197779899775146272218116690645167020551611075423895552 rfl
  have hInt115 : (-22047842190419086926969402380007962859250546052420574974585778334220473345287656992602434058869598456442985539190320866364416785138075920637878104702174880513638641526067156873 : Int) * 1099511627776 < ((-1833271402160 : Int)+1) * 13223278793954155216186372349005521573431200802130057805432951249893788601748033072824551924768167139961108706815083510362663875735800453008645606859603968000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4355033549454636459464719058977694273740828414870021644388982191103209060079396766774755678153505461267350666837856559474466095836025306736427490168958800979448388924576104447 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G032082E2LogY * q11EdgeS002G032082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G032082E2LogY) * q11EdgeS002G032082E2LogP6) / ((1 : Rat) - (q11EdgeS002G032082E2LogY ^ 2))))) + ((q11EdgeS002G032082E2LogK : Rat) * L2.hi))) = N3.frac (-1833271402160) 1099511627776 := root129_rdn_cert (-1833271402160 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (13223278793954155216186372349005521573431200802130057805432951249893788601748033072824551924768167139961108706815083510362663875735800453008645606859603968000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1833271402123 : Int)-1) * 13223278793954155216186372349005521573431200802130057805432951249893788601748033072824551924768167139961108706815083510362663875735800453008645606859603968000000000000000000000 < (-22047842189990228298329341126783467920925451300641497641967360626168960620716603456245767345395060397282063247924587771552197948698513492400960599711611709372814335847015917687 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4365257523966772711223207119126708254215133437238589622679621114910015009499260326271461112650101839123627041571094485824287969355310526763692089749101582619180631784201125887 rfl
  have hInt119 : (-22047842189990228298329341126783467920925451300641497641967360626168960620716603456245767345395060397282063247924587771552197948698513492400960599711611709372814335847015917687 : Int) * 1099511627776 ≤ (-1833271402123 : Int) * 13223278793954155216186372349005521573431200802130057805432951249893788601748033072824551924768167139961108706815083510362663875735800453008645606859603968000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8858021269987382504963165229878813319216067364891468182753330134983773592248772746553090812118065300837481665243989024538375906380489926244953517110502385380819368215798874112 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G032082E2LogY * q11EdgeS002G032082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082E2LogY) * q11EdgeS002G032082E2LogP6) / ((1 : Rat) - (q11EdgeS002G032082E2LogY ^ 2))))) + ((q11EdgeS002G032082E2LogUp - q11EdgeS002G032082E2LogDown) / q11EdgeS002G032082E2LogDown)) + ((q11EdgeS002G032082E2LogK : Rat) * L2.lo))) = N3.frac (-1833271402123) 1099511627776 := root129_rup_cert (-1833271402123 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G032082E2LogPositive.lo = N3.frac (-114579462635) (68719476736) := rfl
  have hBridge122 : q11EdgeS002G032082E2LogPositive.hi = N3.frac (-1833271402123) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1833271402160 : Int) * 68719476736 = (-114579462635 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G032082E2LogY * q11EdgeS002G032082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G032082E2LogY) * q11EdgeS002G032082E2LogP6) / ((1 : Rat) - (q11EdgeS002G032082E2LogY ^ 2))))) + ((q11EdgeS002G032082E2LogK : Rat) * L2.hi))) = q11EdgeS002G032082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1833271402123 : Int) * 1099511627776 = (-1833271402123 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G032082E2LogY * q11EdgeS002G032082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082E2LogY) * q11EdgeS002G032082E2LogP6) / ((1 : Rat) - (q11EdgeS002G032082E2LogY ^ 2))))) + ((q11EdgeS002G032082E2LogUp - q11EdgeS002G032082E2LogDown) / q11EdgeS002G032082E2LogDown)) + ((q11EdgeS002G032082E2LogK : Rat) * L2.lo))) = q11EdgeS002G032082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G032082E2LogValue : QI := ⟨((-114579462635 : Rat) / 68719476736), ((-1833271402123 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G032082E2LogValue_exact : logI q11EdgeS002G032082E2LogArgument = q11EdgeS002G032082E2LogValue := by
  refine q11LogI082_exact q11EdgeS002G032082E2LogArgument q11EdgeS002G032082E2LogK q11EdgeS002G032082E2LogPositive q11EdgeS002G032082E2LogValue q11EdgeS002G032082E2LogK_exact q11EdgeS002G032082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082E2LogArgument = N3.frac (4789540148874148726740174560461327044593681) (25375522585510466609490674353897242025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25375522585510466609490674353897242025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25375522585510466609490674353897242024999999 rfl
  have hInt7 : (0 : Int) * 25375522585510466609490674353897242025000000 < (4789540148874148726740174560461327044593681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4789540148874148726740174560461327044593680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G032082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G032082E2LogPositive.lo = N3.frac (-114579462635) (68719476736) := rfl
  have hBridge10 : q11EdgeS002G032082E2LogPositive.hi = N3.frac (-1833271402123) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G032082E2LogValue.lo = N3.frac (-114579462635) (68719476736) := rfl
  have hBridge12 : q11EdgeS002G032082E2LogValue.hi = N3.frac (-1833271402123) (1099511627776) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-114579462635 : Int) * 68719476736 = (-114579462635 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS002G032082E2LogPositive.lo = q11EdgeS002G032082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1833271402123 : Int) * 1099511627776 = (-1833271402123 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G032082E2LogPositive.hi = q11EdgeS002G032082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G032082E2AtanMagnitude : Rat := ((1951556092747072056041 : Rat) / 990438774350000000000)
def q11EdgeS002G032082E2AtanReduced : Rat := ((990438774350000000000 : Rat) / 1951556092747072056041)
def q11EdgeS002G032082E2AtanRatio : Rat := ((29321455952927943959 : Rat) / 4893550959844144112082)
def q11EdgeS002G032082E2AtanDown : Rat := ((6588116079 : Rat) / 1099511627776)
def q11EdgeS002G032082E2AtanUp : Rat := ((411757255 : Rat) / 68719476736)
def q11EdgeS002G032082E2AtanIndex : Nat := 2
theorem q11EdgeS002G032082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G032082E2AtanArgument = q11EdgeS002G032082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS002G032082E2AtanArgument = N3.frac (1951556092747072056041) (990438774350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt5 : (0 : Int) * 990438774350000000000 ≤ (1951556092747072056041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1951556092747072056041 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G032082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G032082E2AtanMagnitude = N3.frac (1951556092747072056041) (990438774350000000000) := rfl
  have hInt8 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1951556092747072056041 : Int) * 990438774350000000000 = (1951556092747072056041 : Int) * 990438774350000000000 := rfl
  have hBridge11 : q11EdgeS002G032082E2AtanArgument = q11EdgeS002G032082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G032082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS002G032082E2AtanMagnitude = q11EdgeS002G032082E2AtanReduced := by
  have hBridge1 : q11EdgeS002G032082E2AtanMagnitude = N3.frac (1951556092747072056041) (990438774350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt5 : (1 : Int) * 990438774350000000000 < (1951556092747072056041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 961117318397072056040 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G032082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1951556092747072056041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1951556092747072056041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 990438774350000000000 * (1951556092747072056041 : Int) = (990438774350000000000 : Int) * 1 * (1951556092747072056041 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G032082E2AtanMagnitude) = N3.frac (990438774350000000000) (1951556092747072056041) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G032082E2AtanReduced = N3.frac (990438774350000000000) (1951556092747072056041) := rfl
  have hInt14 : (1951556092747072056041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1951556092747072056041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (990438774350000000000 : Int) * 1951556092747072056041 = (990438774350000000000 : Int) * 1951556092747072056041 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G032082E2AtanMagnitude) = q11EdgeS002G032082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G032082E2AtanIndex_exact : atIdx q11EdgeS002G032082E2AtanReduced = q11EdgeS002G032082E2AtanIndex := by
  have hBridge1 : q11EdgeS002G032082E2AtanReduced = N3.frac (990438774350000000000) (1951556092747072056041) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1951556092747072056041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1951556092747072056040 rfl
  have hInt12 : (1 : Int) * 1951556092747072056041 ≤ (990438774350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5971954102052927943959 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G032082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1951556092747072056041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1951556092747072056040 rfl
  have hInt24 : (3 : Int) * 1951556092747072056041 ≤ (990438774350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2068841916558783831877 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS002G032082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (1951556092747072056041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1951556092747072056040 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (990438774350000000000 : Int) * 8 < (5 : Int) * 1951556092747072056041 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1834270268935360280204 rfl
  have hBridge37 : q11EdgeS002G032082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS002G032082E2AtanIndex]
theorem q11EdgeS002G032082E2AtanRatio_exact : (q11EdgeS002G032082E2AtanReduced - (q11EdgeS002G032082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS002G032082E2AtanReduced * ((q11EdgeS002G032082E2AtanIndex : Rat) / 4)) = q11EdgeS002G032082E2AtanRatio := by
  have hBridge1 : q11EdgeS002G032082E2AtanReduced = N3.frac (990438774350000000000) (1951556092747072056041) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS002G032082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS002G032082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS002G032082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G032082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1951556092747072056041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3903112185494144112082 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((990438774350000000000 : Int) * 2 - (1 : Int) * 1951556092747072056041) * (3903112185494144112082 : Int) = (29321455952927943959 : Int) * 1951556092747072056041 * 2 := rfl
  have hBridge16 : (q11EdgeS002G032082E2AtanReduced - ((q11EdgeS002G032082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (29321455952927943959) (3903112185494144112082) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1951556092747072056041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1951556092747072056041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (990438774350000000000 : Int) * (1 : Int) * (1951556092747072056041 : Int) = (495219387175000000000 : Int) * 1951556092747072056041 * 2 := rfl
  have hBridge22 : (q11EdgeS002G032082E2AtanReduced * ((q11EdgeS002G032082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (495219387175000000000) (1951556092747072056041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1951556092747072056041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1951556092747072056041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1951556092747072056041 + (495219387175000000000 : Int) * 1) * (1951556092747072056041 : Int) = (2446775479922072056041 : Int) * 1 * 1951556092747072056041 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G032082E2AtanReduced * ((q11EdgeS002G032082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2446775479922072056041) (1951556092747072056041) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3903112185494144112082 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1951556092747072056041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4893550959844144112082 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2446775479922072056041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (29321455952927943959 : Int) * 1951556092747072056041 * (4893550959844144112082 : Int) = (29321455952927943959 : Int) * 3903112185494144112082 * (2446775479922072056041 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G032082E2AtanReduced - ((q11EdgeS002G032082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G032082E2AtanReduced * ((q11EdgeS002G032082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (29321455952927943959) (4893550959844144112082) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G032082E2AtanRatio = N3.frac (29321455952927943959) (4893550959844144112082) := rfl
  have hInt35 : (4893550959844144112082 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4893550959844144112082 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (29321455952927943959 : Int) * 4893550959844144112082 = (29321455952927943959 : Int) * 4893550959844144112082 := rfl
  have hBridge38 : ((q11EdgeS002G032082E2AtanReduced - ((q11EdgeS002G032082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G032082E2AtanReduced * ((q11EdgeS002G032082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G032082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G032082E2AtanDown_exact : rdn q11EdgeS002G032082E2AtanRatio = q11EdgeS002G032082E2AtanDown := by
  have hBridge1 : q11EdgeS002G032082E2AtanRatio = N3.frac (29321455952927943959) (4893550959844144112082) := rfl
  have hInt2 : 0 < (4893550959844144112082 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (6588116079 : Int) * 4893550959844144112082 ≤ (29321455952927943959 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1610999736796393438706 rfl
  have hInt4 : (29321455952927943959 : Int) * 1099511627776 < ((6588116079 : Int)+1) * 4893550959844144112082 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3282551223047750673375 rfl
  have hBridge5 : (rdn q11EdgeS002G032082E2AtanRatio) = N3.frac (6588116079) 1099511627776 := root129_rdn_cert (6588116079 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G032082E2AtanDown = N3.frac (6588116079) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6588116079 : Int) * 1099511627776 = (6588116079 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G032082E2AtanRatio) = q11EdgeS002G032082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G032082E2AtanUp_exact : rup q11EdgeS002G032082E2AtanRatio = q11EdgeS002G032082E2AtanUp := by
  have hBridge1 : q11EdgeS002G032082E2AtanRatio = N3.frac (29321455952927943959) (4893550959844144112082) := rfl
  have hInt2 : 0 < (4893550959844144112082 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((6588116080 : Int)-1) * 4893550959844144112082 < (29321455952927943959 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1610999736796393438705 rfl
  have hInt4 : (29321455952927943959 : Int) * 1099511627776 ≤ (6588116080 : Int) * 4893550959844144112082 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3282551223047750673376 rfl
  have hBridge5 : (rup q11EdgeS002G032082E2AtanRatio) = N3.frac (6588116080) 1099511627776 := root129_rup_cert (6588116080 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G032082E2AtanUp = N3.frac (411757255) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6588116080 : Int) * 68719476736 = (411757255 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G032082E2AtanRatio) = q11EdgeS002G032082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G032082E2AtanH0 : Rat := ((994154305686632346683821008367944872854717306944931409337537766180744423168296454293657982321839877683006139799449310087677 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G032082E2AtanH1 : Rat := ((822337294599219609677527175092045497731546095304400437530749180408319572235383346789510127880006889 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G032082E2AtanH2 : Rat := ((136043735217817696906095204005821912056363879388917585323419756029579212477 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G032082E2AtanH3 : Rat := ((16076069102379900202918907298855525693570970086855 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G032082E2AtanH4 : Rat := ((13297793386299687516759767 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G032082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G032082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G032082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G032082E2AtanP1 : Rat := ((43403273470378334241 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G032082E2AtanP2 : Rat := ((1883844147944447729950518909337913046081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G032082E2AtanP3 : Rat := ((81765002728804725937037936132474579117254861915883053159521 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G032082E2AtanP4 : Rat := ((3548868773744542266321424808546790566604250212764281361007742917969740029458561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G032082E2AtanP5 : Rat := ((154032521897320582479045614011619880370120641570915967511463123556723715095388985970689192316887201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G032082E2AtanP6 : Rat := ((6685515671241444278859045992056289046174496195614656528296834851796108523169857581309130653110258427967970020672949441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G032082E2AtanH6_exact : hsum (-q11EdgeS002G032082E2AtanDown ^ 2) 6 0 = q11EdgeS002G032082E2AtanH6 := by
  have hBridge1 : q11EdgeS002G032082E2AtanDown = N3.frac (6588116079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6588116079 : Int) * (6588116079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (43403273470378334241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082E2AtanDown * q11EdgeS002G032082E2AtanDown) = N3.frac (43403273470378334241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082E2AtanDown ^ 2) = (q11EdgeS002G032082E2AtanDown * q11EdgeS002G032082E2AtanDown) := pow_two q11EdgeS002G032082E2AtanDown
  have hBridge8 : (q11EdgeS002G032082E2AtanDown ^ 2) = N3.frac (43403273470378334241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082E2AtanDown ^ 2)) = N3.frac (-43403273470378334241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (43403273470378334241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G032082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G032082E2AtanH5_exact : hsum (-q11EdgeS002G032082E2AtanDown ^ 2) 5 1 = q11EdgeS002G032082E2AtanH5 := by
  have hBridge1 : q11EdgeS002G032082E2AtanDown = N3.frac (6588116079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6588116079 : Int) * (6588116079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (43403273470378334241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082E2AtanDown * q11EdgeS002G032082E2AtanDown) = N3.frac (43403273470378334241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082E2AtanDown ^ 2) = (q11EdgeS002G032082E2AtanDown * q11EdgeS002G032082E2AtanDown) := pow_two q11EdgeS002G032082E2AtanDown
  have hBridge8 : (q11EdgeS002G032082E2AtanDown ^ 2) = N3.frac (43403273470378334241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082E2AtanDown ^ 2)) = N3.frac (-43403273470378334241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (43403273470378334241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-43403273470378334241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G032082E2AtanDown ^ 2)) * q11EdgeS002G032082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G032082E2AtanDown ^ 2)) * q11EdgeS002G032082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G032082E2AtanDown ^ 2)) * q11EdgeS002G032082E2AtanH6)) = q11EdgeS002G032082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082E2AtanDown ^ 2) 5 0 q11EdgeS002G032082E2AtanH6 q11EdgeS002G032082E2AtanH5 q11EdgeS002G032082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_500775751ed144eb : q11EdgeS002G032082E2AtanH4 = N3.frac (13297793386299687516759767) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G032082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082E2AtanH4_exact : hsum (-q11EdgeS002G032082E2AtanDown ^ 2) 4 2 = q11EdgeS002G032082E2AtanH4 := by
  have hBridge1 : q11EdgeS002G032082E2AtanDown = N3.frac (6588116079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6588116079 : Int) * (6588116079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (43403273470378334241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082E2AtanDown * q11EdgeS002G032082E2AtanDown) = N3.frac (43403273470378334241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082E2AtanDown ^ 2) = (q11EdgeS002G032082E2AtanDown * q11EdgeS002G032082E2AtanDown) := pow_two q11EdgeS002G032082E2AtanDown
  have hBridge8 : (q11EdgeS002G032082E2AtanDown ^ 2) = N3.frac (43403273470378334241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082E2AtanDown ^ 2)) = N3.frac (-43403273470378334241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (43403273470378334241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082E2AtanH4 = N3.frac (13297793386299687516759767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_500775751ed144eb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-43403273470378334241 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-43403273470378334241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G032082E2AtanDown ^ 2)) * q11EdgeS002G032082E2AtanH5) = N3.frac (-43403273470378334241) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-43403273470378334241 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297793386299687516759767 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G032082E2AtanDown ^ 2)) * q11EdgeS002G032082E2AtanH5)) = N3.frac (13297793386299687516759767) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297793386299687516759767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297793386299687516759767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G032082E2AtanDown ^ 2)) * q11EdgeS002G032082E2AtanH5)) = q11EdgeS002G032082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082E2AtanDown ^ 2) 4 1 q11EdgeS002G032082E2AtanH5 q11EdgeS002G032082E2AtanH4 q11EdgeS002G032082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c96b7bcc5d2c005e : q11EdgeS002G032082E2AtanH3 = N3.frac (16076069102379900202918907298855525693570970086855) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G032082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082E2AtanH3_exact : hsum (-q11EdgeS002G032082E2AtanDown ^ 2) 3 3 = q11EdgeS002G032082E2AtanH3 := by
  have hBridge1 : q11EdgeS002G032082E2AtanDown = N3.frac (6588116079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6588116079 : Int) * (6588116079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (43403273470378334241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082E2AtanDown * q11EdgeS002G032082E2AtanDown) = N3.frac (43403273470378334241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082E2AtanDown ^ 2) = (q11EdgeS002G032082E2AtanDown * q11EdgeS002G032082E2AtanDown) := pow_two q11EdgeS002G032082E2AtanDown
  have hBridge8 : (q11EdgeS002G032082E2AtanDown ^ 2) = N3.frac (43403273470378334241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082E2AtanDown ^ 2)) = N3.frac (-43403273470378334241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (43403273470378334241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082E2AtanH3 = N3.frac (16076069102379900202918907298855525693570970086855) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c96b7bcc5d2c005e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082E2AtanH4 = N3.frac (13297793386299687516759767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_500775751ed144eb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-43403273470378334241 : Int) * (13297793386299687516759767 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-64129751433128188803694431941074663469697983 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082E2AtanDown ^ 2)) * q11EdgeS002G032082E2AtanH4) = N3.frac (-64129751433128188803694431941074663469697983) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-64129751433128188803694431941074663469697983 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076069102379900202918907298855525693570970086855 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G032082E2AtanDown ^ 2)) * q11EdgeS002G032082E2AtanH4)) = N3.frac (16076069102379900202918907298855525693570970086855) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076069102379900202918907298855525693570970086855 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076069102379900202918907298855525693570970086855 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G032082E2AtanDown ^ 2)) * q11EdgeS002G032082E2AtanH4)) = q11EdgeS002G032082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082E2AtanDown ^ 2) 3 2 q11EdgeS002G032082E2AtanH4 q11EdgeS002G032082E2AtanH3 q11EdgeS002G032082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e916320698a19ca2 : q11EdgeS002G032082E2AtanH2 = N3.frac (136043735217817696906095204005821912056363879388917585323419756029579212477) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G032082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082E2AtanH2_exact : hsum (-q11EdgeS002G032082E2AtanDown ^ 2) 2 4 = q11EdgeS002G032082E2AtanH2 := by
  have hBridge1 : q11EdgeS002G032082E2AtanDown = N3.frac (6588116079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6588116079 : Int) * (6588116079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (43403273470378334241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082E2AtanDown * q11EdgeS002G032082E2AtanDown) = N3.frac (43403273470378334241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082E2AtanDown ^ 2) = (q11EdgeS002G032082E2AtanDown * q11EdgeS002G032082E2AtanDown) := pow_two q11EdgeS002G032082E2AtanDown
  have hBridge8 : (q11EdgeS002G032082E2AtanDown ^ 2) = N3.frac (43403273470378334241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082E2AtanDown ^ 2)) = N3.frac (-43403273470378334241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (43403273470378334241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082E2AtanH2 = N3.frac (136043735217817696906095204005821912056363879388917585323419756029579212477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e916320698a19ca2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082E2AtanH3 = N3.frac (16076069102379900202918907298855525693570970086855) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c96b7bcc5d2c005e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-43403273470378334241 : Int) * (16076069102379900202918907298855525693570970086855 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-697754023579294363740710276562732470476134101014890388784293990502055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082E2AtanDown ^ 2)) * q11EdgeS002G032082E2AtanH3) = N3.frac (-697754023579294363740710276562732470476134101014890388784293990502055) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-697754023579294363740710276562732470476134101014890388784293990502055 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136043735217817696906095204005821912056363879388917585323419756029579212477 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G032082E2AtanDown ^ 2)) * q11EdgeS002G032082E2AtanH3)) = N3.frac (136043735217817696906095204005821912056363879388917585323419756029579212477) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136043735217817696906095204005821912056363879388917585323419756029579212477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136043735217817696906095204005821912056363879388917585323419756029579212477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G032082E2AtanDown ^ 2)) * q11EdgeS002G032082E2AtanH3)) = q11EdgeS002G032082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082E2AtanDown ^ 2) 2 3 q11EdgeS002G032082E2AtanH3 q11EdgeS002G032082E2AtanH2 q11EdgeS002G032082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ba938250393386f1 : q11EdgeS002G032082E2AtanH1 = N3.frac (822337294599219609677527175092045497731546095304400437530749180408319572235383346789510127880006889) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G032082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082E2AtanH1_exact : hsum (-q11EdgeS002G032082E2AtanDown ^ 2) 1 5 = q11EdgeS002G032082E2AtanH1 := by
  have hBridge1 : q11EdgeS002G032082E2AtanDown = N3.frac (6588116079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6588116079 : Int) * (6588116079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (43403273470378334241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082E2AtanDown * q11EdgeS002G032082E2AtanDown) = N3.frac (43403273470378334241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082E2AtanDown ^ 2) = (q11EdgeS002G032082E2AtanDown * q11EdgeS002G032082E2AtanDown) := pow_two q11EdgeS002G032082E2AtanDown
  have hBridge8 : (q11EdgeS002G032082E2AtanDown ^ 2) = N3.frac (43403273470378334241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082E2AtanDown ^ 2)) = N3.frac (-43403273470378334241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (43403273470378334241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082E2AtanH1 = N3.frac (822337294599219609677527175092045497731546095304400437530749180408319572235383346789510127880006889) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ba938250393386f1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082E2AtanH2 = N3.frac (136043735217817696906095204005821912056363879388917585323419756029579212477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e916320698a19ca2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-43403273470378334241 : Int) * (136043735217817696906095204005821912056363879388917585323419756029579212477 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-5904743443590681518727261077355463498381934303626299620612867745007396721088323110091863524957 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082E2AtanDown ^ 2)) * q11EdgeS002G032082E2AtanH2) = N3.frac (-5904743443590681518727261077355463498381934303626299620612867745007396721088323110091863524957) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-5904743443590681518727261077355463498381934303626299620612867745007396721088323110091863524957 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822337294599219609677527175092045497731546095304400437530749180408319572235383346789510127880006889 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G032082E2AtanDown ^ 2)) * q11EdgeS002G032082E2AtanH2)) = N3.frac (822337294599219609677527175092045497731546095304400437530749180408319572235383346789510127880006889) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822337294599219609677527175092045497731546095304400437530749180408319572235383346789510127880006889 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822337294599219609677527175092045497731546095304400437530749180408319572235383346789510127880006889 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G032082E2AtanDown ^ 2)) * q11EdgeS002G032082E2AtanH2)) = q11EdgeS002G032082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082E2AtanDown ^ 2) 1 4 q11EdgeS002G032082E2AtanH2 q11EdgeS002G032082E2AtanH1 q11EdgeS002G032082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_778e9a23a157285e : q11EdgeS002G032082E2AtanH0 = N3.frac (994154305686632346683821008367944872854717306944931409337537766180744423168296454293657982321839877683006139799449310087677) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G032082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082E2AtanH0_exact : hsum (-q11EdgeS002G032082E2AtanDown ^ 2) 0 6 = q11EdgeS002G032082E2AtanH0 := by
  have hBridge1 : q11EdgeS002G032082E2AtanDown = N3.frac (6588116079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6588116079 : Int) * (6588116079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (43403273470378334241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082E2AtanDown * q11EdgeS002G032082E2AtanDown) = N3.frac (43403273470378334241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082E2AtanDown ^ 2) = (q11EdgeS002G032082E2AtanDown * q11EdgeS002G032082E2AtanDown) := pow_two q11EdgeS002G032082E2AtanDown
  have hBridge8 : (q11EdgeS002G032082E2AtanDown ^ 2) = N3.frac (43403273470378334241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082E2AtanDown ^ 2)) = N3.frac (-43403273470378334241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (43403273470378334241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082E2AtanH0 = N3.frac (994154305686632346683821008367944872854717306944931409337537766180744423168296454293657982321839877683006139799449310087677) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_778e9a23a157285e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082E2AtanH1 = N3.frac (822337294599219609677527175092045497731546095304400437530749180408319572235383346789510127880006889) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ba938250393386f1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-43403273470378334241 : Int) * (822337294599219609677527175092045497731546095304400437530749180408319572235383346789510127880006889 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-11897376827460333707872853214698762219423294319643102266086087404911308187405638755478691013187419816581410058474862083 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082E2AtanDown ^ 2)) * q11EdgeS002G032082E2AtanH1) = N3.frac (-11897376827460333707872853214698762219423294319643102266086087404911308187405638755478691013187419816581410058474862083) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-11897376827460333707872853214698762219423294319643102266086087404911308187405638755478691013187419816581410058474862083 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994154305686632346683821008367944872854717306944931409337537766180744423168296454293657982321839877683006139799449310087677 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G032082E2AtanDown ^ 2)) * q11EdgeS002G032082E2AtanH1)) = N3.frac (994154305686632346683821008367944872854717306944931409337537766180744423168296454293657982321839877683006139799449310087677) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994154305686632346683821008367944872854717306944931409337537766180744423168296454293657982321839877683006139799449310087677 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994154305686632346683821008367944872854717306944931409337537766180744423168296454293657982321839877683006139799449310087677 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G032082E2AtanDown ^ 2)) * q11EdgeS002G032082E2AtanH1)) = q11EdgeS002G032082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082E2AtanDown ^ 2) 0 5 q11EdgeS002G032082E2AtanH1 q11EdgeS002G032082E2AtanH0 q11EdgeS002G032082E2AtanH1_exact hBridge33
theorem q11EdgeS002G032082E2AtanP0_exact : (q11EdgeS002G032082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G032082E2AtanP0 := by
  have hBridge1 : q11EdgeS002G032082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G032082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bcc6cf5d60972101 : q11EdgeS002G032082E2AtanP1 = N3.frac (43403273470378334241) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G032082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082E2AtanP1_exact : (q11EdgeS002G032082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G032082E2AtanP1 := by
  have hBridge1 : q11EdgeS002G032082E2AtanP1 = N3.frac (43403273470378334241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bcc6cf5d60972101
  have hBridge2 : q11EdgeS002G032082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G032082E2AtanDown = N3.frac (6588116079) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6588116079 : Int) * (6588116079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (43403273470378334241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082E2AtanDown * q11EdgeS002G032082E2AtanDown) = N3.frac (43403273470378334241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082E2AtanDown ^ 2) = (q11EdgeS002G032082E2AtanDown * q11EdgeS002G032082E2AtanDown) := pow_two q11EdgeS002G032082E2AtanDown
  have hBridge10 : (q11EdgeS002G032082E2AtanDown ^ 2) = N3.frac (43403273470378334241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (43403273470378334241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (43403273470378334241 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082E2AtanP0 * (q11EdgeS002G032082E2AtanDown ^ 2)) = N3.frac (43403273470378334241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43403273470378334241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (43403273470378334241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082E2AtanP0 * (q11EdgeS002G032082E2AtanDown ^ 2)) = q11EdgeS002G032082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082E2AtanDown ^ 2) 0 q11EdgeS002G032082E2AtanP0 q11EdgeS002G032082E2AtanP1 q11EdgeS002G032082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9d69e558d9aa7e85 : q11EdgeS002G032082E2AtanP2 = N3.frac (1883844147944447729950518909337913046081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G032082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082E2AtanP2_exact : (q11EdgeS002G032082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G032082E2AtanP2 := by
  have hBridge1 : q11EdgeS002G032082E2AtanP2 = N3.frac (1883844147944447729950518909337913046081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9d69e558d9aa7e85
  have hBridge2 : q11EdgeS002G032082E2AtanP1 = N3.frac (43403273470378334241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bcc6cf5d60972101
  have hBridge3 : q11EdgeS002G032082E2AtanDown = N3.frac (6588116079) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6588116079 : Int) * (6588116079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (43403273470378334241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082E2AtanDown * q11EdgeS002G032082E2AtanDown) = N3.frac (43403273470378334241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082E2AtanDown ^ 2) = (q11EdgeS002G032082E2AtanDown * q11EdgeS002G032082E2AtanDown) := pow_two q11EdgeS002G032082E2AtanDown
  have hBridge10 : (q11EdgeS002G032082E2AtanDown ^ 2) = N3.frac (43403273470378334241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43403273470378334241 : Int) * (43403273470378334241 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1883844147944447729950518909337913046081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082E2AtanP1 * (q11EdgeS002G032082E2AtanDown ^ 2)) = N3.frac (1883844147944447729950518909337913046081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1883844147944447729950518909337913046081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1883844147944447729950518909337913046081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082E2AtanP1 * (q11EdgeS002G032082E2AtanDown ^ 2)) = q11EdgeS002G032082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082E2AtanDown ^ 2) 1 q11EdgeS002G032082E2AtanP1 q11EdgeS002G032082E2AtanP2 q11EdgeS002G032082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8525f473f069d8da : q11EdgeS002G032082E2AtanP3 = N3.frac (81765002728804725937037936132474579117254861915883053159521) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G032082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082E2AtanP3_exact : (q11EdgeS002G032082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G032082E2AtanP3 := by
  have hBridge1 : q11EdgeS002G032082E2AtanP3 = N3.frac (81765002728804725937037936132474579117254861915883053159521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8525f473f069d8da
  have hBridge2 : q11EdgeS002G032082E2AtanP2 = N3.frac (1883844147944447729950518909337913046081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9d69e558d9aa7e85
  have hBridge3 : q11EdgeS002G032082E2AtanDown = N3.frac (6588116079) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6588116079 : Int) * (6588116079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (43403273470378334241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082E2AtanDown * q11EdgeS002G032082E2AtanDown) = N3.frac (43403273470378334241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082E2AtanDown ^ 2) = (q11EdgeS002G032082E2AtanDown * q11EdgeS002G032082E2AtanDown) := pow_two q11EdgeS002G032082E2AtanDown
  have hBridge10 : (q11EdgeS002G032082E2AtanDown ^ 2) = N3.frac (43403273470378334241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1883844147944447729950518909337913046081 : Int) * (43403273470378334241 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (81765002728804725937037936132474579117254861915883053159521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082E2AtanP2 * (q11EdgeS002G032082E2AtanDown ^ 2)) = N3.frac (81765002728804725937037936132474579117254861915883053159521) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (81765002728804725937037936132474579117254861915883053159521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (81765002728804725937037936132474579117254861915883053159521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082E2AtanP2 * (q11EdgeS002G032082E2AtanDown ^ 2)) = q11EdgeS002G032082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082E2AtanDown ^ 2) 2 q11EdgeS002G032082E2AtanP2 q11EdgeS002G032082E2AtanP3 q11EdgeS002G032082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fc0f543530c90413 : q11EdgeS002G032082E2AtanP4 = N3.frac (3548868773744542266321424808546790566604250212764281361007742917969740029458561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G032082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082E2AtanP4_exact : (q11EdgeS002G032082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G032082E2AtanP4 := by
  have hBridge1 : q11EdgeS002G032082E2AtanP4 = N3.frac (3548868773744542266321424808546790566604250212764281361007742917969740029458561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fc0f543530c90413
  have hBridge2 : q11EdgeS002G032082E2AtanP3 = N3.frac (81765002728804725937037936132474579117254861915883053159521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8525f473f069d8da
  have hBridge3 : q11EdgeS002G032082E2AtanDown = N3.frac (6588116079) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6588116079 : Int) * (6588116079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (43403273470378334241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082E2AtanDown * q11EdgeS002G032082E2AtanDown) = N3.frac (43403273470378334241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082E2AtanDown ^ 2) = (q11EdgeS002G032082E2AtanDown * q11EdgeS002G032082E2AtanDown) := pow_two q11EdgeS002G032082E2AtanDown
  have hBridge10 : (q11EdgeS002G032082E2AtanDown ^ 2) = N3.frac (43403273470378334241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (81765002728804725937037936132474579117254861915883053159521 : Int) * (43403273470378334241 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3548868773744542266321424808546790566604250212764281361007742917969740029458561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082E2AtanP3 * (q11EdgeS002G032082E2AtanDown ^ 2)) = N3.frac (3548868773744542266321424808546790566604250212764281361007742917969740029458561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3548868773744542266321424808546790566604250212764281361007742917969740029458561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3548868773744542266321424808546790566604250212764281361007742917969740029458561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082E2AtanP3 * (q11EdgeS002G032082E2AtanDown ^ 2)) = q11EdgeS002G032082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082E2AtanDown ^ 2) 3 q11EdgeS002G032082E2AtanP3 q11EdgeS002G032082E2AtanP4 q11EdgeS002G032082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3ad09c33ded852ac : q11EdgeS002G032082E2AtanP5 = N3.frac (154032521897320582479045614011619880370120641570915967511463123556723715095388985970689192316887201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G032082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082E2AtanP5_exact : (q11EdgeS002G032082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G032082E2AtanP5 := by
  have hBridge1 : q11EdgeS002G032082E2AtanP5 = N3.frac (154032521897320582479045614011619880370120641570915967511463123556723715095388985970689192316887201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3ad09c33ded852ac
  have hBridge2 : q11EdgeS002G032082E2AtanP4 = N3.frac (3548868773744542266321424808546790566604250212764281361007742917969740029458561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fc0f543530c90413
  have hBridge3 : q11EdgeS002G032082E2AtanDown = N3.frac (6588116079) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6588116079 : Int) * (6588116079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (43403273470378334241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082E2AtanDown * q11EdgeS002G032082E2AtanDown) = N3.frac (43403273470378334241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082E2AtanDown ^ 2) = (q11EdgeS002G032082E2AtanDown * q11EdgeS002G032082E2AtanDown) := pow_two q11EdgeS002G032082E2AtanDown
  have hBridge10 : (q11EdgeS002G032082E2AtanDown ^ 2) = N3.frac (43403273470378334241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3548868773744542266321424808546790566604250212764281361007742917969740029458561 : Int) * (43403273470378334241 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (154032521897320582479045614011619880370120641570915967511463123556723715095388985970689192316887201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082E2AtanP4 * (q11EdgeS002G032082E2AtanDown ^ 2)) = N3.frac (154032521897320582479045614011619880370120641570915967511463123556723715095388985970689192316887201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (154032521897320582479045614011619880370120641570915967511463123556723715095388985970689192316887201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (154032521897320582479045614011619880370120641570915967511463123556723715095388985970689192316887201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082E2AtanP4 * (q11EdgeS002G032082E2AtanDown ^ 2)) = q11EdgeS002G032082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082E2AtanDown ^ 2) 4 q11EdgeS002G032082E2AtanP4 q11EdgeS002G032082E2AtanP5 q11EdgeS002G032082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ac98b5a39c2abc3a : q11EdgeS002G032082E2AtanP6 = N3.frac (6685515671241444278859045992056289046174496195614656528296834851796108523169857581309130653110258427967970020672949441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G032082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082E2AtanP6_exact : (q11EdgeS002G032082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G032082E2AtanP6 := by
  have hBridge1 : q11EdgeS002G032082E2AtanP6 = N3.frac (6685515671241444278859045992056289046174496195614656528296834851796108523169857581309130653110258427967970020672949441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ac98b5a39c2abc3a
  have hBridge2 : q11EdgeS002G032082E2AtanP5 = N3.frac (154032521897320582479045614011619880370120641570915967511463123556723715095388985970689192316887201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3ad09c33ded852ac
  have hBridge3 : q11EdgeS002G032082E2AtanDown = N3.frac (6588116079) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6588116079 : Int) * (6588116079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (43403273470378334241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082E2AtanDown * q11EdgeS002G032082E2AtanDown) = N3.frac (43403273470378334241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082E2AtanDown ^ 2) = (q11EdgeS002G032082E2AtanDown * q11EdgeS002G032082E2AtanDown) := pow_two q11EdgeS002G032082E2AtanDown
  have hBridge10 : (q11EdgeS002G032082E2AtanDown ^ 2) = N3.frac (43403273470378334241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (154032521897320582479045614011619880370120641570915967511463123556723715095388985970689192316887201 : Int) * (43403273470378334241 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (6685515671241444278859045992056289046174496195614656528296834851796108523169857581309130653110258427967970020672949441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082E2AtanP5 * (q11EdgeS002G032082E2AtanDown ^ 2)) = N3.frac (6685515671241444278859045992056289046174496195614656528296834851796108523169857581309130653110258427967970020672949441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6685515671241444278859045992056289046174496195614656528296834851796108523169857581309130653110258427967970020672949441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (6685515671241444278859045992056289046174496195614656528296834851796108523169857581309130653110258427967970020672949441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082E2AtanP5 * (q11EdgeS002G032082E2AtanDown ^ 2)) = q11EdgeS002G032082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082E2AtanDown ^ 2) 5 q11EdgeS002G032082E2AtanP5 q11EdgeS002G032082E2AtanP6 q11EdgeS002G032082E2AtanP5_exact hBridge19
def q11EdgeS002G032082E2AtanSeries : QI := ⟨((102933809460454499590674185808678489938428136397800863338283611627873158995691405477135937296383042433403034476595039574535738092252886218312278109217163675089 : Rat) / (5005 * 2 ^ 520)), ((102933809476078851085005726960657998106929356205517654361969031224317043884677391960772580277467828414401509532513278179254326219883209211029889848881890621999 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G032082E2AtanShifted : QI := ⟨((769425247239938099919849203651266054318515772314544096895913271653691660364244731014909289265359119915862515389841008782922286735541666743226436540534580515535644540747993857 : Rat) / (477313995361328125 * 2 ^ 520)), ((153885049448285630838910459193701856626723544526336133709281801773270919251575059165518640400021924314506334494225555131610192670954912019909087156942556397144966251476139059 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G032082E2AtanPositive : QI := ⟨((360812127850836523160488843647751442416152740227706678688224472152787239730307199781339269548864461274086483861282291410839345450372467878026552220359997917154698631460438989 : Rat) / (95462799072265625 * 2 ^ 520)), ((1804060639255672670085338970552260535925573658671981031970040244696821904180848500368040835304575506100696959793743799082595497798124451824152326530484269252078634514227309823 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS002G032082E2AtanValue : QI := ⟨((1210734851653 : Rat) / 1099511627776), ((1210734851655 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5e2e1332a71f6031 : q11EdgeS002G032082E2AtanSeries.lo = N3.frac (102933809460454499590674185808678489938428136397800863338283611627873158995691405477135937296383042433403034476595039574535738092252886218312278109217163675089) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e36e3749d3565148 : q11EdgeS002G032082E2AtanSeries.hi = N3.frac (102933809476078851085005726960657998106929356205517654361969031224317043884677391960772580277467828414401509532513278179254326219883209211029889848881890621999) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082E2AtanSeries_exact : atser q11EdgeS002G032082E2AtanRatio = q11EdgeS002G032082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G032082E2AtanRatio q11EdgeS002G032082E2AtanDown q11EdgeS002G032082E2AtanUp q11EdgeS002G032082E2AtanH0 q11EdgeS002G032082E2AtanP6 q11EdgeS002G032082E2AtanSeries
    q11EdgeS002G032082E2AtanDown_exact q11EdgeS002G032082E2AtanUp_exact q11EdgeS002G032082E2AtanH0_exact q11EdgeS002G032082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082E2AtanDown = N3.frac (6588116079) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G032082E2AtanUp = N3.frac (411757255) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G032082E2AtanH0 = N3.frac (994154305686632346683821008367944872854717306944931409337537766180744423168296454293657982321839877683006139799449310087677) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_778e9a23a157285e
  have hBridge7 : q11EdgeS002G032082E2AtanP6 = N3.frac (6685515671241444278859045992056289046174496195614656528296834851796108523169857581309130653110258427967970020672949441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ac98b5a39c2abc3a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (6588116079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6588116079 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G032082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (6588116079 : Int) * (994154305686632346683821008367944872854717306944931409337537766180744423168296454293657982321839877683006139799449310087677 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (6549603966301183698549183514386851165039773720883480985408763295645104754464633993570736741061211051026806014668473835134081743458483 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G032082E2AtanDown * q11EdgeS002G032082E2AtanH0) = N3.frac (6549603966301183698549183514386851165039773720883480985408763295645104754464633993570736741061211051026806014668473835134081743458483) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6588116079 : Int) * (6685515671241444278859045992056289046174496195614656528296834851796108523169857581309130653110258427967970020672949441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (44044953290112236944733840674866544138173771826053247962134696171925524591124282779562733525267464909141046590185420612606161839 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G032082E2AtanDown * q11EdgeS002G032082E2AtanP6) = N3.frac (44044953290112236944733840674866544138173771826053247962134696171925524591124282779562733525267464909141046590185420612606161839) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (44044953290112236944733840674866544138173771826053247962134696171925524591124282779562733525267464909141046590185420612606161839 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (44044953290112236944733840674866544138173771826053247962134696171925524591124282779562733525267464909141046590185420612606161839 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G032082E2AtanDown * q11EdgeS002G032082E2AtanP6) / (13 : Rat)) = N3.frac (44044953290112236944733840674866544138173771826053247962134696171925524591124282779562733525267464909141046590185420612606161839) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((6549603966301183698549183514386851165039773720883480985408763295645104754464633993570736741061211051026806014668473835134081743458483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (44044953290112236944733840674866544138173771826053247962134696171925524591124282779562733525267464909141046590185420612606161839 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (102933809460454499590674185808678489938428136397800863338283611627873158995691405477135937296383042433403034476595039574535738092252886218312278109217163675089 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G032082E2AtanDown * q11EdgeS002G032082E2AtanH0) - ((q11EdgeS002G032082E2AtanDown * q11EdgeS002G032082E2AtanP6) / (13 : Rat))) = N3.frac (102933809460454499590674185808678489938428136397800863338283611627873158995691405477135937296383042433403034476595039574535738092252886218312278109217163675089) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((6549603966301183698549183514386851165039773720883480985408763295645104754464633993570736741061211051026806014668473835134081743458483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (44044953290112236944733840674866544138173771826053247962134696171925524591124282779562733525267464909141046590185420612606161839 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (102933809460454499590674185842593103971814558845245920657930850614266963301752406407979653348765696368568732216858344388991686072291492092755051980923908291119 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G032082E2AtanDown * q11EdgeS002G032082E2AtanH0) + ((q11EdgeS002G032082E2AtanDown * q11EdgeS002G032082E2AtanP6) / (13 : Rat))) = N3.frac (102933809460454499590674185842593103971814558845245920657930850614266963301752406407979653348765696368568732216858344388991686072291492092755051980923908291119) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((411757255 : Int) * 1099511627776 - (6588116079 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G032082E2AtanUp - q11EdgeS002G032082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((102933809460454499590674185842593103971814558845245920657930850614266963301752406407979653348765696368568732216858344388991686072291492092755051980923908291119 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (102933809476078851085005726960657998106929356205517654361969031224317043884677391960772580277467828414401509532513278179254326219883209211029889848881890621999 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G032082E2AtanDown * q11EdgeS002G032082E2AtanH0) + ((q11EdgeS002G032082E2AtanDown * q11EdgeS002G032082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G032082E2AtanUp - q11EdgeS002G032082E2AtanDown)) = N3.frac (102933809476078851085005726960657998106929356205517654361969031224317043884677391960772580277467828414401509532513278179254326219883209211029889848881890621999) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G032082E2AtanSeries.lo = N3.frac (102933809460454499590674185808678489938428136397800863338283611627873158995691405477135937296383042433403034476595039574535738092252886218312278109217163675089) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e2e1332a71f6031
  have hBridge52 : q11EdgeS002G032082E2AtanSeries.hi = N3.frac (102933809476078851085005726960657998106929356205517654361969031224317043884677391960772580277467828414401509532513278179254326219883209211029889848881890621999) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e36e3749d3565148
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (102933809460454499590674185808678489938428136397800863338283611627873158995691405477135937296383042433403034476595039574535738092252886218312278109217163675089 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (102933809460454499590674185808678489938428136397800863338283611627873158995691405477135937296383042433403034476595039574535738092252886218312278109217163675089 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G032082E2AtanDown * q11EdgeS002G032082E2AtanH0) - ((q11EdgeS002G032082E2AtanDown * q11EdgeS002G032082E2AtanP6) / (13 : Rat))) = q11EdgeS002G032082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (102933809476078851085005726960657998106929356205517654361969031224317043884677391960772580277467828414401509532513278179254326219883209211029889848881890621999 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (102933809476078851085005726960657998106929356205517654361969031224317043884677391960772580277467828414401509532513278179254326219883209211029889848881890621999 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G032082E2AtanDown * q11EdgeS002G032082E2AtanH0) + ((q11EdgeS002G032082E2AtanDown * q11EdgeS002G032082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G032082E2AtanUp - q11EdgeS002G032082E2AtanDown)) = q11EdgeS002G032082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_09de9dad09e383b6 : q11EdgeS002G032082E2AtanShifted.lo = N3.frac (769425247239938099919849203651266054318515772314544096895913271653691660364244731014909289265359119915862515389841008782922286735541666743226436540534580515535644540747993857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_255774d64c8d8ba6 : q11EdgeS002G032082E2AtanShifted.hi = N3.frac (153885049448285630838910459193701856626723544526336133709281801773270919251575059165518640400021924314506334494225555131610192670954912019909087156942556397144966251476139059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082E2AtanShifted_exact : atanS q11EdgeS002G032082E2AtanReduced = q11EdgeS002G032082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G032082E2AtanReduced q11EdgeS002G032082E2AtanRatio q11EdgeS002G032082E2AtanIndex q11EdgeS002G032082E2AtanSeries q11EdgeS002G032082E2AtanShifted
    q11EdgeS002G032082E2AtanIndex_exact q11EdgeS002G032082E2AtanRatio_exact q11EdgeS002G032082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G032082E2AtanSeries.lo = N3.frac (102933809460454499590674185808678489938428136397800863338283611627873158995691405477135937296383042433403034476595039574535738092252886218312278109217163675089) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e2e1332a71f6031
  have hBridge9 : q11EdgeS002G032082E2AtanSeries.hi = N3.frac (102933809476078851085005726960657998106929356205517654361969031224317043884677391960772580277467828414401509532513278179254326219883209211029889848881890621999) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e36e3749d3565148
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (102933809460454499590674185808678489938428136397800863338283611627873158995691405477135937296383042433403034476595039574535738092252886218312278109217163675089 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (769425247239938099919849203651266054318515772314544096895913271653691660364244731014909289265359119915862515389841008782922286735541666743226436540534580515535644540747993857 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS002G032082E2AtanSeries.lo) = N3.frac (769425247239938099919849203651266054318515772314544096895913271653691660364244731014909289265359119915862515389841008782922286735541666743226436540534580515535644540747993857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (102933809476078851085005726960657998106929356205517654361969031224317043884677391960772580277467828414401509532513278179254326219883209211029889848881890621999 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (153885049448285630838910459193701856626723544526336133709281801773270919251575059165518640400021924314506334494225555131610192670954912019909087156942556397144966251476139059 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS002G032082E2AtanSeries.hi) = N3.frac (153885049448285630838910459193701856626723544526336133709281801773270919251575059165518640400021924314506334494225555131610192670954912019909087156942556397144966251476139059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G032082E2AtanShifted.lo = N3.frac (769425247239938099919849203651266054318515772314544096895913271653691660364244731014909289265359119915862515389841008782922286735541666743226436540534580515535644540747993857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09de9dad09e383b6
  have hBridge21 : q11EdgeS002G032082E2AtanShifted.hi = N3.frac (153885049448285630838910459193701856626723544526336133709281801773270919251575059165518640400021924314506334494225555131610192670954912019909087156942556397144966251476139059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_255774d64c8d8ba6
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (769425247239938099919849203651266054318515772314544096895913271653691660364244731014909289265359119915862515389841008782922286735541666743226436540534580515535644540747993857 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (769425247239938099919849203651266054318515772314544096895913271653691660364244731014909289265359119915862515389841008782922286735541666743226436540534580515535644540747993857 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS002G032082E2AtanSeries.lo) = q11EdgeS002G032082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (153885049448285630838910459193701856626723544526336133709281801773270919251575059165518640400021924314506334494225555131610192670954912019909087156942556397144966251476139059 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (153885049448285630838910459193701856626723544526336133709281801773270919251575059165518640400021924314506334494225555131610192670954912019909087156942556397144966251476139059 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS002G032082E2AtanSeries.hi) = q11EdgeS002G032082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G032082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_67f076e174b61131 : q11EdgeS002G032082E2AtanPositive.lo = N3.frac (360812127850836523160488843647751442416152740227706678688224472152787239730307199781339269548864461274086483861282291410839345450372467878026552220359997917154698631460438989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4c48cddcf194bea0 : q11EdgeS002G032082E2AtanPositive.hi = N3.frac (1804060639255672670085338970552260535925573658671981031970040244696821904180848500368040835304575506100696959793743799082595497798124451824152326530484269252078634514227309823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082E2AtanPositive_exact : atanP q11EdgeS002G032082E2AtanMagnitude = q11EdgeS002G032082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G032082E2AtanMagnitude q11EdgeS002G032082E2AtanReduced q11EdgeS002G032082E2AtanShifted q11EdgeS002G032082E2AtanPositive
    q11EdgeS002G032082E2AtanReduced_exact q11EdgeS002G032082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082E2AtanMagnitude = N3.frac (1951556092747072056041) (990438774350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt7 : (1 : Int) * 990438774350000000000 < (1951556092747072056041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 961117318397072056040 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G032082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G032082E2AtanShifted.lo = N3.frac (769425247239938099919849203651266054318515772314544096895913271653691660364244731014909289265359119915862515389841008782922286735541666743226436540534580515535644540747993857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09de9dad09e383b6
  have hBridge24 : q11EdgeS002G032082E2AtanShifted.hi = N3.frac (153885049448285630838910459193701856626723544526336133709281801773270919251575059165518640400021924314506334494225555131610192670954912019909087156942556397144966251476139059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_255774d64c8d8ba6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) - (153885049448285630838910459193701856626723544526336133709281801773270919251575059165518640400021924314506334494225555131610192670954912019909087156942556397144966251476139059 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (360812127850836523160488843647751442416152740227706678688224472152787239730307199781339269548864461274086483861282291410839345450372467878026552220359997917154698631460438989 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G032082E2AtanShifted.hi) = N3.frac (360812127850836523160488843647751442416152740227706678688224472152787239730307199781339269548864461274086483861282291410839345450372467878026552220359997917154698631460438989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (769425247239938099919849203651266054318515772314544096895913271653691660364244731014909289265359119915862515389841008782922286735541666743226436540534580515535644540747993857 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1804060639255672670085338970552260535925573658671981031970040244696821904180848500368040835304575506100696959793743799082595497798124451824152326530484269252078634514227309823 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G032082E2AtanShifted.lo) = N3.frac (1804060639255672670085338970552260535925573658671981031970040244696821904180848500368040835304575506100696959793743799082595497798124451824152326530484269252078634514227309823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G032082E2AtanPositive.lo = N3.frac (360812127850836523160488843647751442416152740227706678688224472152787239730307199781339269548864461274086483861282291410839345450372467878026552220359997917154698631460438989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67f076e174b61131
  have hBridge46 : q11EdgeS002G032082E2AtanPositive.hi = N3.frac (1804060639255672670085338970552260535925573658671981031970040244696821904180848500368040835304575506100696959793743799082595497798124451824152326530484269252078634514227309823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c48cddcf194bea0
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (360812127850836523160488843647751442416152740227706678688224472152787239730307199781339269548864461274086483861282291410839345450372467878026552220359997917154698631460438989 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (360812127850836523160488843647751442416152740227706678688224472152787239730307199781339269548864461274086483861282291410839345450372467878026552220359997917154698631460438989 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G032082E2AtanShifted.hi) = q11EdgeS002G032082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1804060639255672670085338970552260535925573658671981031970040244696821904180848500368040835304575506100696959793743799082595497798124451824152326530484269252078634514227309823 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1804060639255672670085338970552260535925573658671981031970040244696821904180848500368040835304575506100696959793743799082595497798124451824152326530484269252078634514227309823 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G032082E2AtanShifted.lo) = q11EdgeS002G032082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G032082E2AtanValue_exact : atanI q11EdgeS002G032082E2AtanArgument = q11EdgeS002G032082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G032082E2AtanArgument q11EdgeS002G032082E2AtanMagnitude q11EdgeS002G032082E2AtanPositive q11EdgeS002G032082E2AtanValue
    q11EdgeS002G032082E2AtanMagnitude_exact q11EdgeS002G032082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082E2AtanArgument = N3.frac (1951556092747072056041) (990438774350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt7 : (0 : Int) * 990438774350000000000 ≤ (1951556092747072056041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1951556092747072056041 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G032082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G032082E2AtanPositive.lo = N3.frac (360812127850836523160488843647751442416152740227706678688224472152787239730307199781339269548864461274086483861282291410839345450372467878026552220359997917154698631460438989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67f076e174b61131
  have hBridge10 : q11EdgeS002G032082E2AtanPositive.hi = N3.frac (1804060639255672670085338970552260535925573658671981031970040244696821904180848500368040835304575506100696959793743799082595497798124451824152326530484269252078634514227309823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c48cddcf194bea0
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1210734851653 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (360812127850836523160488843647751442416152740227706678688224472152787239730307199781339269548864461274086483861282291410839345450372467878026552220359997917154698631460438989 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 44262479573142769161824455292045962460027581149800827677279231083387940682555352412901125806948414394935330325853096482419508012519766320601845816995633883786796942925758464 rfl
  have hInt13 : (360812127850836523160488843647751442416152740227706678688224472152787239730307199781339269548864461274086483861282291410839345450372467878026552220359997917154698631460438989 : Int) * 1099511627776 < ((1210734851653 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 283403920277261032026495833360396712676858287659109957749998234863035052337552570530914210434874591735868426755315666625603139367723361524036339794700903716213203057074241535 rfl
  have hBridge14 : (rdn q11EdgeS002G032082E2AtanPositive.lo) = N3.frac (1210734851653) 1099511627776 := root129_rdn_cert (1210734851653 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1210734851655 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1804060639255672670085338970552260535925573658671981031970040244696821904180848500368040835304575506100696959793743799082595497798124451824152326530484269252078634514227309823 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 221312408673904349375902298991487653590155565898206822134607649181416902261493406204007461961236083640097557758531489029764257846564975504605878907679554289444454360204443647 rfl
  have hInt17 : (1804060639255672670085338970552260535925573658671981031970040244696821904180848500368040835304575506100696959793743799082595497798124451824152326530484269252078634514227309823 : Int) * 1099511627776 ≤ (1210734851655 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1417019590578114656565699144270725722094273778146347105001779680550698062839046208515069219247878947013921227647312326510348979054650663718585049150803133710555545639795556352 rfl
  have hBridge18 : (rup q11EdgeS002G032082E2AtanPositive.hi) = N3.frac (1210734851655) 1099511627776 := root129_rup_cert (1210734851655 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G032082E2AtanValue.lo = N3.frac (1210734851653) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G032082E2AtanValue.hi = N3.frac (1210734851655) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1210734851653 : Int) * 1099511627776 = (1210734851653 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G032082E2AtanPositive.lo) = q11EdgeS002G032082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1210734851655 : Int) * 1099511627776 = (1210734851655 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G032082E2AtanPositive.hi) = q11EdgeS002G032082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G032082E2 : EV := ⟨⟨((-271514986581 : Rat) / 549755813888), ((-271514986577 : Rat) / 549755813888)⟩, ⟨((-114579462635 : Rat) / 137438953472), ((-1833271402123 : Rat) / 2199023255552)⟩, ⟨((1210734851653 : Rat) / 1099511627776), ((1210734851655 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G032082E2AtU_exact : edge q11EdgeS002G032082E2U q11EdgeS002G032082Y = q11EdgeS002G032082E2 := by
  refine q11Edge082_exact q11EdgeS002G032082E2U q11EdgeS002G032082Y q11EdgeS002G032082E2LogArgument q11EdgeS002G032082E2AtanArgument q11EdgeS002G032082E2LogValue q11EdgeS002G032082E2AtanValue q11EdgeS002G032082E2
    q11EdgeS002G032082E2LogArgument_exact q11EdgeS002G032082E2AtanArgument_exact q11EdgeS002G032082E2LogValue_exact q11EdgeS002G032082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082E2U = N3.frac (1951556092747072056041) (5037412290602236045000) := rfl
  have hBridge5 : q11EdgeS002G032082Y = N3.frac (198087754870000000) (1007482458120447209) := rfl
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
  have hInt17 : 0 < (5037412290602236045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5037412290602236044999 rfl
  have hInt18 : (0 : Int) * 5037412290602236045000 ≤ (1951556092747072056041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1951556092747072056041 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G032082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1007482458120447209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1007482458120447208 rfl
  have hInt22 : (0 : Int) * 1007482458120447209 ≤ (198087754870000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198087754870000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G032082E2LogValue.lo = N3.frac (-114579462635) (68719476736) := rfl
  have hBridge25 : q11EdgeS002G032082E2LogValue.hi = N3.frac (-1833271402123) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-114579462635 : Int) * (137438953472 : Int) = (-114579462635 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082E2LogValue.lo) = N3.frac (-114579462635) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1833271402123 : Int) * (2199023255552 : Int) = (-1833271402123 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082E2LogValue.hi) = N3.frac (-1833271402123) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G032082E2AtanValue.lo = N3.frac (1210734851653) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G032082E2AtanValue.hi = N3.frac (1210734851655) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-114579462635 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-252018416107 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082E2LogValue.lo) - (1 : Rat)) = N3.frac (-252018416107) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (692336673427361662647916298240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1951556092747072056041 : Int) * (-252018416107 : Int) * (692336673427361662647916298240000 : Int) = (-491828075438082690125252761052387 : Int) * 5037412290602236045000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS002G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082E2LogValue.lo) - (1 : Rat))) = N3.frac (-491828075438082690125252761052387) (692336673427361662647916298240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8654208417842020783098953728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (198087754870000000 : Int) * (1210734851653 : Int) * (8654208417842020783098953728 : Int) = (1873685535209416236719609375 : Int) * 1007482458120447209 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G032082Y * q11EdgeS002G032082E2AtanValue.lo) = N3.frac (1873685535209416236719609375) (8654208417842020783098953728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (692336673427361662647916298240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8654208417842020783098953728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (692336673427361662647916298240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-491828075438082690125252761052387 : Int) * 8654208417842020783098953728 + (1873685535209416236719609375 : Int) * 692336673427361662647916298240000) * (692336673427361662647916298240000 : Int) = (-341933232621329391187684011052387 : Int) * 692336673427361662647916298240000 * 8654208417842020783098953728 := rfl
  have hBridge57 : ((q11EdgeS002G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082E2AtanValue.lo)) = N3.frac (-341933232621329391187684011052387) (692336673427361662647916298240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1833271402123 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4032294657675 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4032294657675) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (443095470993511464094666430873600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1951556092747072056041 : Int) * (-4032294657675 : Int) * (443095470993511464094666430873600 : Int) = (-314769968277484618662896100430587 : Int) * 5037412290602236045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082E2LogValue.hi) - (1 : Rat))) = N3.frac (-314769968277484618662896100430587) (443095470993511464094666430873600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8654208417842020783098953728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (198087754870000000 : Int) * (1210734851655 : Int) * (8654208417842020783098953728 : Int) = (1873685535212511357889453125 : Int) * 1007482458120447209 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G032082Y * q11EdgeS002G032082E2AtanValue.hi) = N3.frac (1873685535212511357889453125) (8654208417842020783098953728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (443095470993511464094666430873600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8654208417842020783098953728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (443095470993511464094666430873600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-314769968277484618662896100430587 : Int) * 8654208417842020783098953728 + (1873685535212511357889453125 : Int) * 443095470993511464094666430873600) * (443095470993511464094666430873600 : Int) = (-218837268874604037138956100430587 : Int) * 443095470993511464094666430873600 * 8654208417842020783098953728 := rfl
  have hBridge77 : ((q11EdgeS002G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082E2AtanValue.hi)) = N3.frac (-218837268874604037138956100430587) (443095470993511464094666430873600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (692336673427361662647916298240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-543029973162 : Int) * 692336673427361662647916298240000 ≤ (-341933232621329391187684011052387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 141019902324168372750782654578688 rfl
  have hInt80 : (-341933232621329391187684011052387 : Int) * 1099511627776 < ((-543029973162 : Int)+1) * 692336673427361662647916298240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 551316771103193289897133643661311 rfl
  have hBridge81 : (rdn ((q11EdgeS002G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082E2AtanValue.lo))) = N3.frac (-543029973162) 1099511627776 := root129_rdn_cert (-543029973162 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (443095470993511464094666430873600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-543029973154 : Int)-1) * 443095470993511464094666430873600 < (-218837268874604037138956100430587 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 338547024396678450130624329023487 rfl
  have hInt84 : (-218837268874604037138956100430587 : Int) * 1099511627776 ≤ (-543029973154 : Int) * 443095470993511464094666430873600 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 104548446596833013964042101850112 rfl
  have hBridge85 : (rup ((q11EdgeS002G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082E2AtanValue.hi))) = N3.frac (-543029973154) 1099511627776 := root129_rup_cert (-543029973154 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G032082E2.g.lo = N3.frac (-271514986581) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-543029973162 : Int) * 549755813888 = (-271514986581 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082E2AtanValue.lo))) = q11EdgeS002G032082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G032082E2.g.hi = N3.frac (-271514986577) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-543029973154 : Int) * 549755813888 = (-271514986577 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082E2AtanValue.hi))) = q11EdgeS002G032082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G032082E2.l.lo = N3.frac (-114579462635) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-114579462635 : Int) * 137438953472 = (-114579462635 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082E2LogValue.lo) = q11EdgeS002G032082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G032082E2.l.hi = N3.frac (-1833271402123) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1833271402123 : Int) * 2199023255552 = (-1833271402123 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082E2LogValue.hi) = q11EdgeS002G032082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G032082E2.a.lo = N3.frac (1210734851653) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1210734851653 : Int) * 1099511627776 = (1210734851653 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G032082E2AtanValue.lo = q11EdgeS002G032082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G032082E2.a.hi = N3.frac (1210734851655) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1210734851655 : Int) * 1099511627776 = (1210734851655 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G032082E2AtanValue.hi = q11EdgeS002G032082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G032082E2_exact : edge (q11EdgeS002G032082X - 2) q11EdgeS002G032082Y = q11EdgeS002G032082E2 := by
  rw [q11EdgeS002G032082E2U_exact]
  exact q11EdgeS002G032082E2AtU_exact

end Li2Lean.P0.Q11Data
end
