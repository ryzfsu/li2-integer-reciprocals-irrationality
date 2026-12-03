/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G037.Coordinates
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
def q11EdgeS003G037082E2U : Rat := ((1442080824358279492001 : Rat) / 5274355490485406245000)
def q11EdgeS003G037082E2LogArgument : Rat := ((9273335242254449393245071172036494622984001 : Rat) / 27818825840013550286627689322685000025000000)
def q11EdgeS003G037082E2AtanArgument : Rat := ((1442080824358279492001 : Rat) / 2682114490150000000000)
theorem q11EdgeS003G037082E2U_exact : q11EdgeS003G037082X - 2 = q11EdgeS003G037082E2U := by
  have hBridge1 : q11EdgeS003G037082X = N3.frac (11990791805329091982001) (5274355490485406245000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11990791805329091982001 : Int) * 1 - (2 : Int) * 5274355490485406245000) * (5274355490485406245000 : Int) = (1442080824358279492001 : Int) * 5274355490485406245000 * 1 := rfl
  have hBridge7 : (q11EdgeS003G037082X - (2 : Rat)) = N3.frac (1442080824358279492001) (5274355490485406245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G037082E2U = N3.frac (1442080824358279492001) (5274355490485406245000) := rfl
  have hInt9 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1442080824358279492001 : Int) * 5274355490485406245000 = (1442080824358279492001 : Int) * 5274355490485406245000 := rfl
  have hBridge12 : (q11EdgeS003G037082X - (2 : Rat)) = q11EdgeS003G037082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G037082E2LogArgument_exact : q11EdgeS003G037082E2U ^ 2 + q11EdgeS003G037082Y ^ 2 = q11EdgeS003G037082E2LogArgument := by
  have hBridge1 : q11EdgeS003G037082E2U = N3.frac (1442080824358279492001) (5274355490485406245000) := rfl
  have hInt2 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1442080824358279492001 : Int) * (1442080824358279492001 : Int) * (27818825840013550286627689322685000025000000 : Int) = (2079597103981854946222571172036494622984001 : Int) * 5274355490485406245000 * 5274355490485406245000 := rfl
  have hBridge6 : (q11EdgeS003G037082E2U * q11EdgeS003G037082E2U) = N3.frac (2079597103981854946222571172036494622984001) (27818825840013550286627689322685000025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082E2U ^ 2) = (q11EdgeS003G037082E2U * q11EdgeS003G037082E2U) := pow_two q11EdgeS003G037082E2U
  have hBridge8 : (q11EdgeS003G037082E2U ^ 2) = N3.frac (2079597103981854946222571172036494622984001) (27818825840013550286627689322685000025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082Y = N3.frac (536422898030000000) (1054871098097081249) := rfl
  have hInt10 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1112753033600542011465107572907400001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (536422898030000000 : Int) * (536422898030000000 : Int) * (1112753033600542011465107572907400001 : Int) = (287749525530903777880900000000000000 : Int) * 1054871098097081249 * 1054871098097081249 := rfl
  have hBridge14 : (q11EdgeS003G037082Y * q11EdgeS003G037082Y) = N3.frac (287749525530903777880900000000000000) (1112753033600542011465107572907400001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G037082Y ^ 2) = (q11EdgeS003G037082Y * q11EdgeS003G037082Y) := pow_two q11EdgeS003G037082Y
  have hBridge16 : (q11EdgeS003G037082Y ^ 2) = N3.frac (287749525530903777880900000000000000) (1112753033600542011465107572907400001) := hBridge15.trans hBridge14
  have hInt17 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1112753033600542011465107572907400001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2079597103981854946222571172036494622984001 : Int) * 1112753033600542011465107572907400001 + (287749525530903777880900000000000000 : Int) * 27818825840013550286627689322685000025000000) * (27818825840013550286627689322685000025000000 : Int) = (9273335242254449393245071172036494622984001 : Int) * 27818825840013550286627689322685000025000000 * 1112753033600542011465107572907400001 := rfl
  have hBridge21 : ((q11EdgeS003G037082E2U ^ 2) + (q11EdgeS003G037082Y ^ 2)) = N3.frac (9273335242254449393245071172036494622984001) (27818825840013550286627689322685000025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G037082E2LogArgument = N3.frac (9273335242254449393245071172036494622984001) (27818825840013550286627689322685000025000000) := rfl
  have hInt23 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9273335242254449393245071172036494622984001 : Int) * 27818825840013550286627689322685000025000000 = (9273335242254449393245071172036494622984001 : Int) * 27818825840013550286627689322685000025000000 := rfl
  have hBridge26 : ((q11EdgeS003G037082E2U ^ 2) + (q11EdgeS003G037082Y ^ 2)) = q11EdgeS003G037082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G037082E2AtanArgument_exact : q11EdgeS003G037082E2U / q11EdgeS003G037082Y = q11EdgeS003G037082E2AtanArgument := by
  have hBridge1 : q11EdgeS003G037082E2U = N3.frac (1442080824358279492001) (5274355490485406245000) := rfl
  have hBridge2 : q11EdgeS003G037082Y = N3.frac (536422898030000000) (1054871098097081249) := rfl
  have hInt3 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (536422898030000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1442080824358279492001 : Int) * 1054871098097081249 * (2682114490150000000000 : Int) = (1442080824358279492001 : Int) * 5274355490485406245000 * (536422898030000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G037082E2U / q11EdgeS003G037082Y) = N3.frac (1442080824358279492001) (2682114490150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G037082E2AtanArgument = N3.frac (1442080824358279492001) (2682114490150000000000) := rfl
  have hInt10 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1442080824358279492001 : Int) * 2682114490150000000000 = (1442080824358279492001 : Int) * 2682114490150000000000 := rfl
  have hBridge13 : (q11EdgeS003G037082E2U / q11EdgeS003G037082Y) = q11EdgeS003G037082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G037082E2LogK : Int := -1
def q11EdgeS003G037082E2LogDown : Rat := ((733038841089 : Rat) / 1099511627776)
def q11EdgeS003G037082E2LogUp : Rat := ((366519420545 : Rat) / 549755813888)
def q11EdgeS003G037082E2LogY : Rat := ((-366472786687 : Rat) / 1832550468865)
theorem q11EdgeS003G037082E2LogK_exact : logRed q11EdgeS003G037082E2LogArgument = q11EdgeS003G037082E2LogK := by
  have hBridge1 : q11EdgeS003G037082E2LogArgument = N3.frac (9273335242254449393245071172036494622984001) (27818825840013550286627689322685000025000000) := rfl
  have hInt2 : (27818825840013550286627689322685000025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2406231504161612543681511738151139133016001 : Int) * 9273335242254449393245071172036494622984001 + (-802111186751437190586486898018448153378940 : Int) * 27818825840013550286627689322685000025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G037082E2LogArgument.num = (9273335242254449393245071172036494622984001 : Int) ∧ q11EdgeS003G037082E2LogArgument.den = (27818825840013550286627689322685000025000000 : Nat) := N3.canonical hInt2 (2406231504161612543681511738151139133016001) (-802111186751437190586486898018448153378940) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 9273335242254449393245071172036494622984001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9273335242254449393245071172036494622984001 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9273335242254449393245071172036494622984001 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 27818825840013550286627689322685000025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (27818825840013550286627689322685000025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 27818825840013550286627689322685000025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6954706460003387571656922330671250006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9273335242254449393245071172036494622984001 : Int) * 4 * (6954706460003387571656922330671250006250000 : Int) = (9273335242254449393245071172036494622984001 : Int) * 27818825840013550286627689322685000025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G037082E2LogArgument / pow2z (-2 : Int)) = N3.frac (9273335242254449393245071172036494622984001) (6954706460003387571656922330671250006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt41 : 0 < (6954706460003387571656922330671250006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6954706460003387571656922330671250006249999 rfl
  have hInt42 : (4 : Int) * 6954706460003387571656922330671250006250000 < (9273335242254449393245071172036494622984001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1179886749797893107524193424483843952002 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G037082E2LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (142 : Int) - 144 = -2 := rfl
  have he : (Nat.log2 q11EdgeS003G037082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G037082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9273335242254449393245071172036494622984001 : Int) - (Nat.log2 27818825840013550286627689322685000025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS003G037082E2LogArgument (-2) he hBridge43
theorem q11EdgeS003G037082E2LogDown_exact : rdn (q11EdgeS003G037082E2LogArgument / pow2z q11EdgeS003G037082E2LogK) = q11EdgeS003G037082E2LogDown := by
  have hInt1 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt2 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS003G037082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS003G037082E2LogK]
  have hBridge9 : pow2z q11EdgeS003G037082E2LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G037082E2LogArgument = N3.frac (9273335242254449393245071172036494622984001) (27818825840013550286627689322685000025000000) := rfl
  have hInt11 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13909412920006775143313844661342500012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9273335242254449393245071172036494622984001 : Int) * 2 * (13909412920006775143313844661342500012500000 : Int) = (9273335242254449393245071172036494622984001 : Int) * 27818825840013550286627689322685000025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS003G037082E2LogArgument / pow2z q11EdgeS003G037082E2LogK) = N3.frac (9273335242254449393245071172036494622984001) (13909412920006775143313844661342500012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (13909412920006775143313844661342500012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (733038841089 : Int) * 13909412920006775143313844661342500012500000 ≤ (9273335242254449393245071172036494622984001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13607035262511165695342447729242348302711776 rfl
  have hInt19 : (9273335242254449393245071172036494622984001 : Int) * 1099511627776 < ((733038841089 : Int)+1) * 13909412920006775143313844661342500012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 302377657495609447971396932100151709788223 rfl
  have hBridge20 : (rdn (q11EdgeS003G037082E2LogArgument / pow2z q11EdgeS003G037082E2LogK)) = N3.frac (733038841089) 1099511627776 := root129_rdn_cert (733038841089 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS003G037082E2LogDown = N3.frac (733038841089) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (733038841089 : Int) * 1099511627776 = (733038841089 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS003G037082E2LogArgument / pow2z q11EdgeS003G037082E2LogK)) = q11EdgeS003G037082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS003G037082E2LogUp_exact : rup (q11EdgeS003G037082E2LogArgument / pow2z q11EdgeS003G037082E2LogK) = q11EdgeS003G037082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-(-1 : Int)).toNat = 1 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 1 = 2 := rfl
  have hBridge12 : (2 : Rat) ^ 1 = 2 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-1 : Int) = ((1 : Rat) / (2 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS003G037082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS003G037082E2LogK]
  have hBridge16 : pow2z q11EdgeS003G037082E2LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS003G037082E2LogArgument = N3.frac (9273335242254449393245071172036494622984001) (27818825840013550286627689322685000025000000) := rfl
  have hInt18 : (27818825840013550286627689322685000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13909412920006775143313844661342500012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9273335242254449393245071172036494622984001 : Int) * 2 * (13909412920006775143313844661342500012500000 : Int) = (9273335242254449393245071172036494622984001 : Int) * 27818825840013550286627689322685000025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G037082E2LogArgument / pow2z q11EdgeS003G037082E2LogK) = N3.frac (9273335242254449393245071172036494622984001) (13909412920006775143313844661342500012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (13909412920006775143313844661342500012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((733038841090 : Int)-1) * 13909412920006775143313844661342500012500000 < (9273335242254449393245071172036494622984001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13607035262511165695342447729242348302711775 rfl
  have hInt26 : (9273335242254449393245071172036494622984001 : Int) * 1099511627776 ≤ (733038841090 : Int) * 13909412920006775143313844661342500012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 302377657495609447971396932100151709788224 rfl
  have hBridge27 : (rup (q11EdgeS003G037082E2LogArgument / pow2z q11EdgeS003G037082E2LogK)) = N3.frac (733038841090) 1099511627776 := root129_rup_cert (733038841090 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS003G037082E2LogUp = N3.frac (366519420545) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (733038841090 : Int) * 549755813888 = (366519420545 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS003G037082E2LogArgument / pow2z q11EdgeS003G037082E2LogK)) = q11EdgeS003G037082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS003G037082E2LogY_exact : logCoordinate q11EdgeS003G037082E2LogDown = q11EdgeS003G037082E2LogY := by
  have hBridge1 : q11EdgeS003G037082E2LogDown = N3.frac (733038841089) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((733038841089 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-366472786687 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G037082E2LogDown - (1 : Rat)) = N3.frac (-366472786687) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((733038841089 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1832550468865 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G037082E2LogDown + (1 : Rat)) = N3.frac (1832550468865) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1832550468865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1832550468865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-366472786687 : Int) * 1099511627776 * (1832550468865 : Int) = (-366472786687 : Int) * 1099511627776 * (1832550468865 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G037082E2LogDown - (1 : Rat)) / (q11EdgeS003G037082E2LogDown + (1 : Rat))) = N3.frac (-366472786687) (1832550468865) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G037082E2LogDown = ((q11EdgeS003G037082E2LogDown - (1 : Rat)) / (q11EdgeS003G037082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G037082E2LogDown = N3.frac (-366472786687) (1832550468865) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G037082E2LogY = N3.frac (-366472786687) (1832550468865) := rfl
  have hInt23 : (1832550468865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1832550468865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-366472786687 : Int) * 1832550468865 = (-366472786687 : Int) * 1832550468865 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G037082E2LogDown = q11EdgeS003G037082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G037082E2LogH0 : Rat := ((42863428889855844098902625964211643884865147886960728702649317344743887608419123071451376050321369007007635599492843139230116 : Rat) / 42285808150904574733509954138055869428125794888391181088494616765361657705970295447347745254457042432014881222468518076171875)
def q11EdgeS003G037082E2LogH1 : Rat := ((4300899719550924689828539808447466609774659345326075650908954916916872025670968069581243602085153089 : Rat) / 12591653001955000666400603071855488403142647972345731640734652917005740010844754996075267985476171875)
def q11EdgeS003G037082E2LogH2 : Rat := ((772005018689669709670558491497590221400378879701730037713109734609991917856 : Rat) / 3749478424435662501803388644172441443863112832421486356654494783639500171875)
def q11EdgeS003G037082E2LogH3 : Rat := ((1152365467458892504648389964710755890172261772463343 : Rat) / 7815504379915841889189897870286642256011467924883125)
def q11EdgeS003G037082E2LogH4 : Rat := ((38149374160749863318194196 : Rat) / 332465880872795802104434275)
def q11EdgeS003G037082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G037082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G037082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G037082E2LogP1 : Rat := ((134302303382135404435969 : Rat) / 3358241220937331334388225)
def q11EdgeS003G037082E2LogP2 : Rat := ((18037108693747138893201572796655596083020968961 : Rat) / 11277784098002657848758871385695010470435018650625)
def q11EdgeS003G037082E2LogP3 : Rat := ((2422425243924180278558437704714939522003087877384996266101764060958209 : Rat) / 37873519438744065674781703476489307513768816489105922794489846299388890625)
def q11EdgeS003G037082E2LogP4 : Rat := ((325337290030048619100447191109392418073653521807270959924049976250268407138392799223325419521 : Rat) / 127188414161161622892935384564196852556996444165108400411461140575815555665098535313891595812890625)
def q11EdgeS003G037082E2LogP5 : Rat := ((43693547427137365650894620292574297053886232938660405489817567554345111564542659620428698593725772559720781307150849 : Rat) / 427129375261662371045555092303594640688139342306981627156511280458198562686568640882300457115727701333483648711803212890625)
def q11EdgeS003G037082E2LogP6 : Rat := ((5868144062401124321579571480365250745327390102692699298535170731096718524577248601010545321399338767591015226038755618197894077255244487681 : Rat) / 1434403474676924607438540499775528279968580827700022951183306195692934187659556732026086708550645811977579688935398644222145803167895329668212890625)
theorem q11EdgeS003G037082E2LogH6_exact : hsum (q11EdgeS003G037082E2LogY ^ 2) 6 0 = q11EdgeS003G037082E2LogH6 := by
  have hBridge1 : q11EdgeS003G037082E2LogY = N3.frac (-366472786687) (1832550468865) := rfl
  have hInt2 : (1832550468865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832550468865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3358241220937331334388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366472786687 : Int) * (-366472786687 : Int) * (3358241220937331334388225 : Int) = (134302303382135404435969 : Int) * 1832550468865 * 1832550468865 := rfl
  have hBridge6 : (q11EdgeS003G037082E2LogY * q11EdgeS003G037082E2LogY) = N3.frac (134302303382135404435969) (3358241220937331334388225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082E2LogY ^ 2) = (q11EdgeS003G037082E2LogY * q11EdgeS003G037082E2LogY) := pow_two q11EdgeS003G037082E2LogY
  have hBridge8 : (q11EdgeS003G037082E2LogY ^ 2) = N3.frac (134302303382135404435969) (3358241220937331334388225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G037082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G037082E2LogH5_exact : hsum (q11EdgeS003G037082E2LogY ^ 2) 5 1 = q11EdgeS003G037082E2LogH5 := by
  have hBridge1 : q11EdgeS003G037082E2LogY = N3.frac (-366472786687) (1832550468865) := rfl
  have hInt2 : (1832550468865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832550468865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3358241220937331334388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366472786687 : Int) * (-366472786687 : Int) * (3358241220937331334388225 : Int) = (134302303382135404435969 : Int) * 1832550468865 * 1832550468865 := rfl
  have hBridge6 : (q11EdgeS003G037082E2LogY * q11EdgeS003G037082E2LogY) = N3.frac (134302303382135404435969) (3358241220937331334388225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082E2LogY ^ 2) = (q11EdgeS003G037082E2LogY * q11EdgeS003G037082E2LogY) := pow_two q11EdgeS003G037082E2LogY
  have hBridge8 : (q11EdgeS003G037082E2LogY ^ 2) = N3.frac (134302303382135404435969) (3358241220937331334388225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3358241220937331334388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134302303382135404435969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3358241220937331334388225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G037082E2LogY ^ 2) * q11EdgeS003G037082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G037082E2LogY ^ 2) * q11EdgeS003G037082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G037082E2LogY ^ 2) * q11EdgeS003G037082E2LogH6)) = q11EdgeS003G037082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082E2LogY ^ 2) 5 0 q11EdgeS003G037082E2LogH6 q11EdgeS003G037082E2LogH5 q11EdgeS003G037082E2LogH6_exact hBridge32
theorem q11EdgeS003G037082E2LogH4_exact : hsum (q11EdgeS003G037082E2LogY ^ 2) 4 2 = q11EdgeS003G037082E2LogH4 := by
  have hBridge1 : q11EdgeS003G037082E2LogY = N3.frac (-366472786687) (1832550468865) := rfl
  have hInt2 : (1832550468865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832550468865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3358241220937331334388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366472786687 : Int) * (-366472786687 : Int) * (3358241220937331334388225 : Int) = (134302303382135404435969 : Int) * 1832550468865 * 1832550468865 := rfl
  have hBridge6 : (q11EdgeS003G037082E2LogY * q11EdgeS003G037082E2LogY) = N3.frac (134302303382135404435969) (3358241220937331334388225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082E2LogY ^ 2) = (q11EdgeS003G037082E2LogY * q11EdgeS003G037082E2LogY) := pow_two q11EdgeS003G037082E2LogY
  have hBridge8 : (q11EdgeS003G037082E2LogY ^ 2) = N3.frac (134302303382135404435969) (3358241220937331334388225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082E2LogH4 = N3.frac (38149374160749863318194196) (332465880872795802104434275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3358241220937331334388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36940653430310644678270475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134302303382135404435969 : Int) * (1 : Int) * (36940653430310644678270475 : Int) = (134302303382135404435969 : Int) * 3358241220937331334388225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G037082E2LogY ^ 2) * q11EdgeS003G037082E2LogH5) = N3.frac (134302303382135404435969) (36940653430310644678270475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36940653430310644678270475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (332465880872795802104434275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36940653430310644678270475 + (134302303382135404435969 : Int) * 9) * (332465880872795802104434275 : Int) = (38149374160749863318194196 : Int) * 9 * 36940653430310644678270475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G037082E2LogY ^ 2) * q11EdgeS003G037082E2LogH5)) = N3.frac (38149374160749863318194196) (332465880872795802104434275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (332465880872795802104434275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (332465880872795802104434275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38149374160749863318194196 : Int) * 332465880872795802104434275 = (38149374160749863318194196 : Int) * 332465880872795802104434275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G037082E2LogY ^ 2) * q11EdgeS003G037082E2LogH5)) = q11EdgeS003G037082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082E2LogY ^ 2) 4 1 q11EdgeS003G037082E2LogH5 q11EdgeS003G037082E2LogH4 q11EdgeS003G037082E2LogH5_exact hBridge32
theorem q11EdgeS003G037082E2LogH3_exact : hsum (q11EdgeS003G037082E2LogY ^ 2) 3 3 = q11EdgeS003G037082E2LogH3 := by
  have hBridge1 : q11EdgeS003G037082E2LogY = N3.frac (-366472786687) (1832550468865) := rfl
  have hInt2 : (1832550468865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832550468865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3358241220937331334388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366472786687 : Int) * (-366472786687 : Int) * (3358241220937331334388225 : Int) = (134302303382135404435969 : Int) * 1832550468865 * 1832550468865 := rfl
  have hBridge6 : (q11EdgeS003G037082E2LogY * q11EdgeS003G037082E2LogY) = N3.frac (134302303382135404435969) (3358241220937331334388225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082E2LogY ^ 2) = (q11EdgeS003G037082E2LogY * q11EdgeS003G037082E2LogY) := pow_two q11EdgeS003G037082E2LogY
  have hBridge8 : (q11EdgeS003G037082E2LogY ^ 2) = N3.frac (134302303382135404435969) (3358241220937331334388225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082E2LogH3 = N3.frac (1152365467458892504648389964710755890172261772463343) (7815504379915841889189897870286642256011467924883125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082E2LogH4 = N3.frac (38149374160749863318194196) (332465880872795802104434275) := rfl
  have hInt19 : (3358241220937331334388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (332465880872795802104434275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1116500625702263127027128267183806036573066846411875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134302303382135404435969 : Int) * (38149374160749863318194196 : Int) * (1116500625702263127027128267183806036573066846411875 : Int) = (5123548822375625374465956789564264799884989435924 : Int) * 3358241220937331334388225 * 332465880872795802104434275 := rfl
  have hBridge23 : ((q11EdgeS003G037082E2LogY ^ 2) * q11EdgeS003G037082E2LogH4) = N3.frac (5123548822375625374465956789564264799884989435924) (1116500625702263127027128267183806036573066846411875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1116500625702263127027128267183806036573066846411875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7815504379915841889189897870286642256011467924883125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1116500625702263127027128267183806036573066846411875 + (5123548822375625374465956789564264799884989435924 : Int) * 7) * (7815504379915841889189897870286642256011467924883125 : Int) = (1152365467458892504648389964710755890172261772463343 : Int) * 7 * 1116500625702263127027128267183806036573066846411875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G037082E2LogY ^ 2) * q11EdgeS003G037082E2LogH4)) = N3.frac (1152365467458892504648389964710755890172261772463343) (7815504379915841889189897870286642256011467924883125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7815504379915841889189897870286642256011467924883125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7815504379915841889189897870286642256011467924883125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1152365467458892504648389964710755890172261772463343 : Int) * 7815504379915841889189897870286642256011467924883125 = (1152365467458892504648389964710755890172261772463343 : Int) * 7815504379915841889189897870286642256011467924883125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G037082E2LogY ^ 2) * q11EdgeS003G037082E2LogH4)) = q11EdgeS003G037082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082E2LogY ^ 2) 3 2 q11EdgeS003G037082E2LogH4 q11EdgeS003G037082E2LogH3 q11EdgeS003G037082E2LogH4_exact hBridge32
theorem q11EdgeS003G037082E2LogH2_exact : hsum (q11EdgeS003G037082E2LogY ^ 2) 2 4 = q11EdgeS003G037082E2LogH2 := by
  have hBridge1 : q11EdgeS003G037082E2LogY = N3.frac (-366472786687) (1832550468865) := rfl
  have hInt2 : (1832550468865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832550468865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3358241220937331334388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366472786687 : Int) * (-366472786687 : Int) * (3358241220937331334388225 : Int) = (134302303382135404435969 : Int) * 1832550468865 * 1832550468865 := rfl
  have hBridge6 : (q11EdgeS003G037082E2LogY * q11EdgeS003G037082E2LogY) = N3.frac (134302303382135404435969) (3358241220937331334388225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082E2LogY ^ 2) = (q11EdgeS003G037082E2LogY * q11EdgeS003G037082E2LogY) := pow_two q11EdgeS003G037082E2LogY
  have hBridge8 : (q11EdgeS003G037082E2LogY ^ 2) = N3.frac (134302303382135404435969) (3358241220937331334388225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082E2LogH2 = N3.frac (772005018689669709670558491497590221400378879701730037713109734609991917856) (3749478424435662501803388644172441443863112832421486356654494783639500171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082E2LogH3 = N3.frac (1152365467458892504648389964710755890172261772463343) (7815504379915841889189897870286642256011467924883125) := rfl
  have hInt19 : (3358241220937331334388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7815504379915841889189897870286642256011467924883125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3749478424435662501803388644172441443863112832421486356654494783639500171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134302303382135404435969 : Int) * (1152365467458892504648389964710755890172261772463343 : Int) * (3749478424435662501803388644172441443863112832421486356654494783639500171875 : Int) = (22109333802537209309880762663101932627756313217432766382210777882091883481 : Int) * 3358241220937331334388225 * 7815504379915841889189897870286642256011467924883125 := rfl
  have hBridge23 : ((q11EdgeS003G037082E2LogY ^ 2) * q11EdgeS003G037082E2LogH3) = N3.frac (22109333802537209309880762663101932627756313217432766382210777882091883481) (3749478424435662501803388644172441443863112832421486356654494783639500171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3749478424435662501803388644172441443863112832421486356654494783639500171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3749478424435662501803388644172441443863112832421486356654494783639500171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3749478424435662501803388644172441443863112832421486356654494783639500171875 + (22109333802537209309880762663101932627756313217432766382210777882091883481 : Int) * 5) * (3749478424435662501803388644172441443863112832421486356654494783639500171875 : Int) = (772005018689669709670558491497590221400378879701730037713109734609991917856 : Int) * 5 * 3749478424435662501803388644172441443863112832421486356654494783639500171875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G037082E2LogY ^ 2) * q11EdgeS003G037082E2LogH3)) = N3.frac (772005018689669709670558491497590221400378879701730037713109734609991917856) (3749478424435662501803388644172441443863112832421486356654494783639500171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3749478424435662501803388644172441443863112832421486356654494783639500171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3749478424435662501803388644172441443863112832421486356654494783639500171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (772005018689669709670558491497590221400378879701730037713109734609991917856 : Int) * 3749478424435662501803388644172441443863112832421486356654494783639500171875 = (772005018689669709670558491497590221400378879701730037713109734609991917856 : Int) * 3749478424435662501803388644172441443863112832421486356654494783639500171875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G037082E2LogY ^ 2) * q11EdgeS003G037082E2LogH3)) = q11EdgeS003G037082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082E2LogY ^ 2) 2 3 q11EdgeS003G037082E2LogH3 q11EdgeS003G037082E2LogH2 q11EdgeS003G037082E2LogH3_exact hBridge32
theorem q11EdgeS003G037082E2LogH1_exact : hsum (q11EdgeS003G037082E2LogY ^ 2) 1 5 = q11EdgeS003G037082E2LogH1 := by
  have hBridge1 : q11EdgeS003G037082E2LogY = N3.frac (-366472786687) (1832550468865) := rfl
  have hInt2 : (1832550468865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832550468865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3358241220937331334388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366472786687 : Int) * (-366472786687 : Int) * (3358241220937331334388225 : Int) = (134302303382135404435969 : Int) * 1832550468865 * 1832550468865 := rfl
  have hBridge6 : (q11EdgeS003G037082E2LogY * q11EdgeS003G037082E2LogY) = N3.frac (134302303382135404435969) (3358241220937331334388225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082E2LogY ^ 2) = (q11EdgeS003G037082E2LogY * q11EdgeS003G037082E2LogY) := pow_two q11EdgeS003G037082E2LogY
  have hBridge8 : (q11EdgeS003G037082E2LogY ^ 2) = N3.frac (134302303382135404435969) (3358241220937331334388225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082E2LogH1 = N3.frac (4300899719550924689828539808447466609774659345326075650908954916916872025670968069581243602085153089) (12591653001955000666400603071855488403142647972345731640734652917005740010844754996075267985476171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082E2LogH2 = N3.frac (772005018689669709670558491497590221400378879701730037713109734609991917856) (3749478424435662501803388644172441443863112832421486356654494783639500171875) := rfl
  have hInt19 : (3358241220937331334388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3749478424435662501803388644172441443863112832421486356654494783639500171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12591653001955000666400603071855488403142647972345731640734652917005740010844754996075267985476171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134302303382135404435969 : Int) * (772005018689669709670558491497590221400378879701730037713109734609991917856 : Int) * (12591653001955000666400603071855488403142647972345731640734652917005740010844754996075267985476171875 : Int) = (103682052232591134361672117828970475393776687877498437330737277914958688722716404222820940259762464 : Int) * 3358241220937331334388225 * 3749478424435662501803388644172441443863112832421486356654494783639500171875 := rfl
  have hBridge23 : ((q11EdgeS003G037082E2LogY ^ 2) * q11EdgeS003G037082E2LogH2) = N3.frac (103682052232591134361672117828970475393776687877498437330737277914958688722716404222820940259762464) (12591653001955000666400603071855488403142647972345731640734652917005740010844754996075267985476171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12591653001955000666400603071855488403142647972345731640734652917005740010844754996075267985476171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12591653001955000666400603071855488403142647972345731640734652917005740010844754996075267985476171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12591653001955000666400603071855488403142647972345731640734652917005740010844754996075267985476171875 + (103682052232591134361672117828970475393776687877498437330737277914958688722716404222820940259762464 : Int) * 3) * (12591653001955000666400603071855488403142647972345731640734652917005740010844754996075267985476171875 : Int) = (4300899719550924689828539808447466609774659345326075650908954916916872025670968069581243602085153089 : Int) * 3 * 12591653001955000666400603071855488403142647972345731640734652917005740010844754996075267985476171875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G037082E2LogY ^ 2) * q11EdgeS003G037082E2LogH2)) = N3.frac (4300899719550924689828539808447466609774659345326075650908954916916872025670968069581243602085153089) (12591653001955000666400603071855488403142647972345731640734652917005740010844754996075267985476171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12591653001955000666400603071855488403142647972345731640734652917005740010844754996075267985476171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12591653001955000666400603071855488403142647972345731640734652917005740010844754996075267985476171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4300899719550924689828539808447466609774659345326075650908954916916872025670968069581243602085153089 : Int) * 12591653001955000666400603071855488403142647972345731640734652917005740010844754996075267985476171875 = (4300899719550924689828539808447466609774659345326075650908954916916872025670968069581243602085153089 : Int) * 12591653001955000666400603071855488403142647972345731640734652917005740010844754996075267985476171875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G037082E2LogY ^ 2) * q11EdgeS003G037082E2LogH2)) = q11EdgeS003G037082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082E2LogY ^ 2) 1 4 q11EdgeS003G037082E2LogH2 q11EdgeS003G037082E2LogH1 q11EdgeS003G037082E2LogH2_exact hBridge32
theorem q11EdgeS003G037082E2LogH0_exact : hsum (q11EdgeS003G037082E2LogY ^ 2) 0 6 = q11EdgeS003G037082E2LogH0 := by
  have hBridge1 : q11EdgeS003G037082E2LogY = N3.frac (-366472786687) (1832550468865) := rfl
  have hInt2 : (1832550468865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832550468865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3358241220937331334388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366472786687 : Int) * (-366472786687 : Int) * (3358241220937331334388225 : Int) = (134302303382135404435969 : Int) * 1832550468865 * 1832550468865 := rfl
  have hBridge6 : (q11EdgeS003G037082E2LogY * q11EdgeS003G037082E2LogY) = N3.frac (134302303382135404435969) (3358241220937331334388225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082E2LogY ^ 2) = (q11EdgeS003G037082E2LogY * q11EdgeS003G037082E2LogY) := pow_two q11EdgeS003G037082E2LogY
  have hBridge8 : (q11EdgeS003G037082E2LogY ^ 2) = N3.frac (134302303382135404435969) (3358241220937331334388225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G037082E2LogH0 = N3.frac (42863428889855844098902625964211643884865147886960728702649317344743887608419123071451376050321369007007635599492843139230116) (42285808150904574733509954138055869428125794888391181088494616765361657705970295447347745254457042432014881222468518076171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G037082E2LogH1 = N3.frac (4300899719550924689828539808447466609774659345326075650908954916916872025670968069581243602085153089) (12591653001955000666400603071855488403142647972345731640734652917005740010844754996075267985476171875) := rfl
  have hInt19 : (3358241220937331334388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12591653001955000666400603071855488403142647972345731640734652917005740010844754996075267985476171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42285808150904574733509954138055869428125794888391181088494616765361657705970295447347745254457042432014881222468518076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134302303382135404435969 : Int) * (4300899719550924689828539808447466609774659345326075650908954916916872025670968069581243602085153089 : Int) * (42285808150904574733509954138055869428125794888391181088494616765361657705970295447347745254457042432014881222468518076171875 : Int) = (577620738951269365392671826155774456739352998569547614154700579382229902448827624103630795864326574992754377024325063058241 : Int) * 3358241220937331334388225 * 12591653001955000666400603071855488403142647972345731640734652917005740010844754996075267985476171875 := rfl
  have hBridge23 : ((q11EdgeS003G037082E2LogY ^ 2) * q11EdgeS003G037082E2LogH1) = N3.frac (577620738951269365392671826155774456739352998569547614154700579382229902448827624103630795864326574992754377024325063058241) (42285808150904574733509954138055869428125794888391181088494616765361657705970295447347745254457042432014881222468518076171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42285808150904574733509954138055869428125794888391181088494616765361657705970295447347745254457042432014881222468518076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42285808150904574733509954138055869428125794888391181088494616765361657705970295447347745254457042432014881222468518076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42285808150904574733509954138055869428125794888391181088494616765361657705970295447347745254457042432014881222468518076171875 + (577620738951269365392671826155774456739352998569547614154700579382229902448827624103630795864326574992754377024325063058241 : Int) * 1) * (42285808150904574733509954138055869428125794888391181088494616765361657705970295447347745254457042432014881222468518076171875 : Int) = (42863428889855844098902625964211643884865147886960728702649317344743887608419123071451376050321369007007635599492843139230116 : Int) * 1 * 42285808150904574733509954138055869428125794888391181088494616765361657705970295447347745254457042432014881222468518076171875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G037082E2LogY ^ 2) * q11EdgeS003G037082E2LogH1)) = N3.frac (42863428889855844098902625964211643884865147886960728702649317344743887608419123071451376050321369007007635599492843139230116) (42285808150904574733509954138055869428125794888391181088494616765361657705970295447347745254457042432014881222468518076171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42285808150904574733509954138055869428125794888391181088494616765361657705970295447347745254457042432014881222468518076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42285808150904574733509954138055869428125794888391181088494616765361657705970295447347745254457042432014881222468518076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42863428889855844098902625964211643884865147886960728702649317344743887608419123071451376050321369007007635599492843139230116 : Int) * 42285808150904574733509954138055869428125794888391181088494616765361657705970295447347745254457042432014881222468518076171875 = (42863428889855844098902625964211643884865147886960728702649317344743887608419123071451376050321369007007635599492843139230116 : Int) * 42285808150904574733509954138055869428125794888391181088494616765361657705970295447347745254457042432014881222468518076171875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G037082E2LogY ^ 2) * q11EdgeS003G037082E2LogH1)) = q11EdgeS003G037082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G037082E2LogY ^ 2) 0 5 q11EdgeS003G037082E2LogH1 q11EdgeS003G037082E2LogH0 q11EdgeS003G037082E2LogH1_exact hBridge32
theorem q11EdgeS003G037082E2LogP0_exact : (q11EdgeS003G037082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G037082E2LogP0 := by
  have hBridge1 : q11EdgeS003G037082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G037082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G037082E2LogP1_exact : (q11EdgeS003G037082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G037082E2LogP1 := by
  have hBridge1 : q11EdgeS003G037082E2LogP1 = N3.frac (134302303382135404435969) (3358241220937331334388225) := rfl
  have hBridge2 : q11EdgeS003G037082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G037082E2LogY = N3.frac (-366472786687) (1832550468865) := rfl
  have hInt4 : (1832550468865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832550468865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3358241220937331334388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366472786687 : Int) * (-366472786687 : Int) * (3358241220937331334388225 : Int) = (134302303382135404435969 : Int) * 1832550468865 * 1832550468865 := rfl
  have hBridge8 : (q11EdgeS003G037082E2LogY * q11EdgeS003G037082E2LogY) = N3.frac (134302303382135404435969) (3358241220937331334388225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082E2LogY ^ 2) = (q11EdgeS003G037082E2LogY * q11EdgeS003G037082E2LogY) := pow_two q11EdgeS003G037082E2LogY
  have hBridge10 : (q11EdgeS003G037082E2LogY ^ 2) = N3.frac (134302303382135404435969) (3358241220937331334388225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3358241220937331334388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3358241220937331334388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (134302303382135404435969 : Int) * (3358241220937331334388225 : Int) = (134302303382135404435969 : Int) * 1 * 3358241220937331334388225 := rfl
  have hBridge15 : (q11EdgeS003G037082E2LogP0 * (q11EdgeS003G037082E2LogY ^ 2)) = N3.frac (134302303382135404435969) (3358241220937331334388225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3358241220937331334388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3358241220937331334388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (134302303382135404435969 : Int) * 3358241220937331334388225 = (134302303382135404435969 : Int) * 3358241220937331334388225 := rfl
  have hBridge19 : (q11EdgeS003G037082E2LogP0 * (q11EdgeS003G037082E2LogY ^ 2)) = q11EdgeS003G037082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082E2LogY ^ 2) 0 q11EdgeS003G037082E2LogP0 q11EdgeS003G037082E2LogP1 q11EdgeS003G037082E2LogP0_exact hBridge19
theorem q11EdgeS003G037082E2LogP2_exact : (q11EdgeS003G037082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G037082E2LogP2 := by
  have hBridge1 : q11EdgeS003G037082E2LogP2 = N3.frac (18037108693747138893201572796655596083020968961) (11277784098002657848758871385695010470435018650625) := rfl
  have hBridge2 : q11EdgeS003G037082E2LogP1 = N3.frac (134302303382135404435969) (3358241220937331334388225) := rfl
  have hBridge3 : q11EdgeS003G037082E2LogY = N3.frac (-366472786687) (1832550468865) := rfl
  have hInt4 : (1832550468865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832550468865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3358241220937331334388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366472786687 : Int) * (-366472786687 : Int) * (3358241220937331334388225 : Int) = (134302303382135404435969 : Int) * 1832550468865 * 1832550468865 := rfl
  have hBridge8 : (q11EdgeS003G037082E2LogY * q11EdgeS003G037082E2LogY) = N3.frac (134302303382135404435969) (3358241220937331334388225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082E2LogY ^ 2) = (q11EdgeS003G037082E2LogY * q11EdgeS003G037082E2LogY) := pow_two q11EdgeS003G037082E2LogY
  have hBridge10 : (q11EdgeS003G037082E2LogY ^ 2) = N3.frac (134302303382135404435969) (3358241220937331334388225) := hBridge9.trans hBridge8
  have hInt11 : (3358241220937331334388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3358241220937331334388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11277784098002657848758871385695010470435018650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (134302303382135404435969 : Int) * (134302303382135404435969 : Int) * (11277784098002657848758871385695010470435018650625 : Int) = (18037108693747138893201572796655596083020968961 : Int) * 3358241220937331334388225 * 3358241220937331334388225 := rfl
  have hBridge15 : (q11EdgeS003G037082E2LogP1 * (q11EdgeS003G037082E2LogY ^ 2)) = N3.frac (18037108693747138893201572796655596083020968961) (11277784098002657848758871385695010470435018650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11277784098002657848758871385695010470435018650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11277784098002657848758871385695010470435018650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18037108693747138893201572796655596083020968961 : Int) * 11277784098002657848758871385695010470435018650625 = (18037108693747138893201572796655596083020968961 : Int) * 11277784098002657848758871385695010470435018650625 := rfl
  have hBridge19 : (q11EdgeS003G037082E2LogP1 * (q11EdgeS003G037082E2LogY ^ 2)) = q11EdgeS003G037082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082E2LogY ^ 2) 1 q11EdgeS003G037082E2LogP1 q11EdgeS003G037082E2LogP2 q11EdgeS003G037082E2LogP1_exact hBridge19
theorem q11EdgeS003G037082E2LogP3_exact : (q11EdgeS003G037082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G037082E2LogP3 := by
  have hBridge1 : q11EdgeS003G037082E2LogP3 = N3.frac (2422425243924180278558437704714939522003087877384996266101764060958209) (37873519438744065674781703476489307513768816489105922794489846299388890625) := rfl
  have hBridge2 : q11EdgeS003G037082E2LogP2 = N3.frac (18037108693747138893201572796655596083020968961) (11277784098002657848758871385695010470435018650625) := rfl
  have hBridge3 : q11EdgeS003G037082E2LogY = N3.frac (-366472786687) (1832550468865) := rfl
  have hInt4 : (1832550468865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832550468865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3358241220937331334388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366472786687 : Int) * (-366472786687 : Int) * (3358241220937331334388225 : Int) = (134302303382135404435969 : Int) * 1832550468865 * 1832550468865 := rfl
  have hBridge8 : (q11EdgeS003G037082E2LogY * q11EdgeS003G037082E2LogY) = N3.frac (134302303382135404435969) (3358241220937331334388225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082E2LogY ^ 2) = (q11EdgeS003G037082E2LogY * q11EdgeS003G037082E2LogY) := pow_two q11EdgeS003G037082E2LogY
  have hBridge10 : (q11EdgeS003G037082E2LogY ^ 2) = N3.frac (134302303382135404435969) (3358241220937331334388225) := hBridge9.trans hBridge8
  have hInt11 : (11277784098002657848758871385695010470435018650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3358241220937331334388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (37873519438744065674781703476489307513768816489105922794489846299388890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18037108693747138893201572796655596083020968961 : Int) * (134302303382135404435969 : Int) * (37873519438744065674781703476489307513768816489105922794489846299388890625 : Int) = (2422425243924180278558437704714939522003087877384996266101764060958209 : Int) * 11277784098002657848758871385695010470435018650625 * 3358241220937331334388225 := rfl
  have hBridge15 : (q11EdgeS003G037082E2LogP2 * (q11EdgeS003G037082E2LogY ^ 2)) = N3.frac (2422425243924180278558437704714939522003087877384996266101764060958209) (37873519438744065674781703476489307513768816489105922794489846299388890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37873519438744065674781703476489307513768816489105922794489846299388890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37873519438744065674781703476489307513768816489105922794489846299388890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2422425243924180278558437704714939522003087877384996266101764060958209 : Int) * 37873519438744065674781703476489307513768816489105922794489846299388890625 = (2422425243924180278558437704714939522003087877384996266101764060958209 : Int) * 37873519438744065674781703476489307513768816489105922794489846299388890625 := rfl
  have hBridge19 : (q11EdgeS003G037082E2LogP2 * (q11EdgeS003G037082E2LogY ^ 2)) = q11EdgeS003G037082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082E2LogY ^ 2) 2 q11EdgeS003G037082E2LogP2 q11EdgeS003G037082E2LogP3 q11EdgeS003G037082E2LogP2_exact hBridge19
theorem q11EdgeS003G037082E2LogP4_exact : (q11EdgeS003G037082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G037082E2LogP4 := by
  have hBridge1 : q11EdgeS003G037082E2LogP4 = N3.frac (325337290030048619100447191109392418073653521807270959924049976250268407138392799223325419521) (127188414161161622892935384564196852556996444165108400411461140575815555665098535313891595812890625) := rfl
  have hBridge2 : q11EdgeS003G037082E2LogP3 = N3.frac (2422425243924180278558437704714939522003087877384996266101764060958209) (37873519438744065674781703476489307513768816489105922794489846299388890625) := rfl
  have hBridge3 : q11EdgeS003G037082E2LogY = N3.frac (-366472786687) (1832550468865) := rfl
  have hInt4 : (1832550468865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832550468865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3358241220937331334388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366472786687 : Int) * (-366472786687 : Int) * (3358241220937331334388225 : Int) = (134302303382135404435969 : Int) * 1832550468865 * 1832550468865 := rfl
  have hBridge8 : (q11EdgeS003G037082E2LogY * q11EdgeS003G037082E2LogY) = N3.frac (134302303382135404435969) (3358241220937331334388225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082E2LogY ^ 2) = (q11EdgeS003G037082E2LogY * q11EdgeS003G037082E2LogY) := pow_two q11EdgeS003G037082E2LogY
  have hBridge10 : (q11EdgeS003G037082E2LogY ^ 2) = N3.frac (134302303382135404435969) (3358241220937331334388225) := hBridge9.trans hBridge8
  have hInt11 : (37873519438744065674781703476489307513768816489105922794489846299388890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3358241220937331334388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127188414161161622892935384564196852556996444165108400411461140575815555665098535313891595812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2422425243924180278558437704714939522003087877384996266101764060958209 : Int) * (134302303382135404435969 : Int) * (127188414161161622892935384564196852556996444165108400411461140575815555665098535313891595812890625 : Int) = (325337290030048619100447191109392418073653521807270959924049976250268407138392799223325419521 : Int) * 37873519438744065674781703476489307513768816489105922794489846299388890625 * 3358241220937331334388225 := rfl
  have hBridge15 : (q11EdgeS003G037082E2LogP3 * (q11EdgeS003G037082E2LogY ^ 2)) = N3.frac (325337290030048619100447191109392418073653521807270959924049976250268407138392799223325419521) (127188414161161622892935384564196852556996444165108400411461140575815555665098535313891595812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (127188414161161622892935384564196852556996444165108400411461140575815555665098535313891595812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (127188414161161622892935384564196852556996444165108400411461140575815555665098535313891595812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (325337290030048619100447191109392418073653521807270959924049976250268407138392799223325419521 : Int) * 127188414161161622892935384564196852556996444165108400411461140575815555665098535313891595812890625 = (325337290030048619100447191109392418073653521807270959924049976250268407138392799223325419521 : Int) * 127188414161161622892935384564196852556996444165108400411461140575815555665098535313891595812890625 := rfl
  have hBridge19 : (q11EdgeS003G037082E2LogP3 * (q11EdgeS003G037082E2LogY ^ 2)) = q11EdgeS003G037082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082E2LogY ^ 2) 3 q11EdgeS003G037082E2LogP3 q11EdgeS003G037082E2LogP4 q11EdgeS003G037082E2LogP3_exact hBridge19
theorem q11EdgeS003G037082E2LogP5_exact : (q11EdgeS003G037082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G037082E2LogP5 := by
  have hBridge1 : q11EdgeS003G037082E2LogP5 = N3.frac (43693547427137365650894620292574297053886232938660405489817567554345111564542659620428698593725772559720781307150849) (427129375261662371045555092303594640688139342306981627156511280458198562686568640882300457115727701333483648711803212890625) := rfl
  have hBridge2 : q11EdgeS003G037082E2LogP4 = N3.frac (325337290030048619100447191109392418073653521807270959924049976250268407138392799223325419521) (127188414161161622892935384564196852556996444165108400411461140575815555665098535313891595812890625) := rfl
  have hBridge3 : q11EdgeS003G037082E2LogY = N3.frac (-366472786687) (1832550468865) := rfl
  have hInt4 : (1832550468865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832550468865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3358241220937331334388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366472786687 : Int) * (-366472786687 : Int) * (3358241220937331334388225 : Int) = (134302303382135404435969 : Int) * 1832550468865 * 1832550468865 := rfl
  have hBridge8 : (q11EdgeS003G037082E2LogY * q11EdgeS003G037082E2LogY) = N3.frac (134302303382135404435969) (3358241220937331334388225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082E2LogY ^ 2) = (q11EdgeS003G037082E2LogY * q11EdgeS003G037082E2LogY) := pow_two q11EdgeS003G037082E2LogY
  have hBridge10 : (q11EdgeS003G037082E2LogY ^ 2) = N3.frac (134302303382135404435969) (3358241220937331334388225) := hBridge9.trans hBridge8
  have hInt11 : (127188414161161622892935384564196852556996444165108400411461140575815555665098535313891595812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3358241220937331334388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (427129375261662371045555092303594640688139342306981627156511280458198562686568640882300457115727701333483648711803212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (325337290030048619100447191109392418073653521807270959924049976250268407138392799223325419521 : Int) * (134302303382135404435969 : Int) * (427129375261662371045555092303594640688139342306981627156511280458198562686568640882300457115727701333483648711803212890625 : Int) = (43693547427137365650894620292574297053886232938660405489817567554345111564542659620428698593725772559720781307150849 : Int) * 127188414161161622892935384564196852556996444165108400411461140575815555665098535313891595812890625 * 3358241220937331334388225 := rfl
  have hBridge15 : (q11EdgeS003G037082E2LogP4 * (q11EdgeS003G037082E2LogY ^ 2)) = N3.frac (43693547427137365650894620292574297053886232938660405489817567554345111564542659620428698593725772559720781307150849) (427129375261662371045555092303594640688139342306981627156511280458198562686568640882300457115727701333483648711803212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (427129375261662371045555092303594640688139342306981627156511280458198562686568640882300457115727701333483648711803212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (427129375261662371045555092303594640688139342306981627156511280458198562686568640882300457115727701333483648711803212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43693547427137365650894620292574297053886232938660405489817567554345111564542659620428698593725772559720781307150849 : Int) * 427129375261662371045555092303594640688139342306981627156511280458198562686568640882300457115727701333483648711803212890625 = (43693547427137365650894620292574297053886232938660405489817567554345111564542659620428698593725772559720781307150849 : Int) * 427129375261662371045555092303594640688139342306981627156511280458198562686568640882300457115727701333483648711803212890625 := rfl
  have hBridge19 : (q11EdgeS003G037082E2LogP4 * (q11EdgeS003G037082E2LogY ^ 2)) = q11EdgeS003G037082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082E2LogY ^ 2) 4 q11EdgeS003G037082E2LogP4 q11EdgeS003G037082E2LogP5 q11EdgeS003G037082E2LogP4_exact hBridge19
theorem q11EdgeS003G037082E2LogP6_exact : (q11EdgeS003G037082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G037082E2LogP6 := by
  have hBridge1 : q11EdgeS003G037082E2LogP6 = N3.frac (5868144062401124321579571480365250745327390102692699298535170731096718524577248601010545321399338767591015226038755618197894077255244487681) (1434403474676924607438540499775528279968580827700022951183306195692934187659556732026086708550645811977579688935398644222145803167895329668212890625) := rfl
  have hBridge2 : q11EdgeS003G037082E2LogP5 = N3.frac (43693547427137365650894620292574297053886232938660405489817567554345111564542659620428698593725772559720781307150849) (427129375261662371045555092303594640688139342306981627156511280458198562686568640882300457115727701333483648711803212890625) := rfl
  have hBridge3 : q11EdgeS003G037082E2LogY = N3.frac (-366472786687) (1832550468865) := rfl
  have hInt4 : (1832550468865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832550468865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3358241220937331334388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366472786687 : Int) * (-366472786687 : Int) * (3358241220937331334388225 : Int) = (134302303382135404435969 : Int) * 1832550468865 * 1832550468865 := rfl
  have hBridge8 : (q11EdgeS003G037082E2LogY * q11EdgeS003G037082E2LogY) = N3.frac (134302303382135404435969) (3358241220937331334388225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082E2LogY ^ 2) = (q11EdgeS003G037082E2LogY * q11EdgeS003G037082E2LogY) := pow_two q11EdgeS003G037082E2LogY
  have hBridge10 : (q11EdgeS003G037082E2LogY ^ 2) = N3.frac (134302303382135404435969) (3358241220937331334388225) := hBridge9.trans hBridge8
  have hInt11 : (427129375261662371045555092303594640688139342306981627156511280458198562686568640882300457115727701333483648711803212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3358241220937331334388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1434403474676924607438540499775528279968580827700022951183306195692934187659556732026086708550645811977579688935398644222145803167895329668212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43693547427137365650894620292574297053886232938660405489817567554345111564542659620428698593725772559720781307150849 : Int) * (134302303382135404435969 : Int) * (1434403474676924607438540499775528279968580827700022951183306195692934187659556732026086708550645811977579688935398644222145803167895329668212890625 : Int) = (5868144062401124321579571480365250745327390102692699298535170731096718524577248601010545321399338767591015226038755618197894077255244487681 : Int) * 427129375261662371045555092303594640688139342306981627156511280458198562686568640882300457115727701333483648711803212890625 * 3358241220937331334388225 := rfl
  have hBridge15 : (q11EdgeS003G037082E2LogP5 * (q11EdgeS003G037082E2LogY ^ 2)) = N3.frac (5868144062401124321579571480365250745327390102692699298535170731096718524577248601010545321399338767591015226038755618197894077255244487681) (1434403474676924607438540499775528279968580827700022951183306195692934187659556732026086708550645811977579688935398644222145803167895329668212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1434403474676924607438540499775528279968580827700022951183306195692934187659556732026086708550645811977579688935398644222145803167895329668212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1434403474676924607438540499775528279968580827700022951183306195692934187659556732026086708550645811977579688935398644222145803167895329668212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5868144062401124321579571480365250745327390102692699298535170731096718524577248601010545321399338767591015226038755618197894077255244487681 : Int) * 1434403474676924607438540499775528279968580827700022951183306195692934187659556732026086708550645811977579688935398644222145803167895329668212890625 = (5868144062401124321579571480365250745327390102692699298535170731096718524577248601010545321399338767591015226038755618197894077255244487681 : Int) * 1434403474676924607438540499775528279968580827700022951183306195692934187659556732026086708550645811977579688935398644222145803167895329668212890625 := rfl
  have hBridge19 : (q11EdgeS003G037082E2LogP5 * (q11EdgeS003G037082E2LogY ^ 2)) = q11EdgeS003G037082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082E2LogY ^ 2) 5 q11EdgeS003G037082E2LogP5 q11EdgeS003G037082E2LogP6 q11EdgeS003G037082E2LogP5_exact hBridge19
def q11EdgeS003G037082E2LogPositive : QI := ⟨((-1207890354671 : Rat) / 1099511627776), ((-150986293865 : Rat) / 137438953472)⟩
theorem q11EdgeS003G037082E2LogPositive_exact : logPos q11EdgeS003G037082E2LogArgument q11EdgeS003G037082E2LogK = q11EdgeS003G037082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G037082E2LogArgument q11EdgeS003G037082E2LogK q11EdgeS003G037082E2LogDown q11EdgeS003G037082E2LogUp q11EdgeS003G037082E2LogY q11EdgeS003G037082E2LogH0 q11EdgeS003G037082E2LogP6 q11EdgeS003G037082E2LogPositive
    q11EdgeS003G037082E2LogDown_exact q11EdgeS003G037082E2LogUp_exact q11EdgeS003G037082E2LogY_exact q11EdgeS003G037082E2LogH0_exact q11EdgeS003G037082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082E2LogDown = N3.frac (733038841089) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G037082E2LogUp = N3.frac (366519420545) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G037082E2LogY = N3.frac (-366472786687) (1832550468865) := rfl
  have hBridge7 : q11EdgeS003G037082E2LogH0 = N3.frac (42863428889855844098902625964211643884865147886960728702649317344743887608419123071451376050321369007007635599492843139230116) (42285808150904574733509954138055869428125794888391181088494616765361657705970295447347745254457042432014881222468518076171875) := rfl
  have hBridge8 : q11EdgeS003G037082E2LogP6 = N3.frac (5868144062401124321579571480365250745327390102692699298535170731096718524577248601010545321399338767591015226038755618197894077255244487681) (1434403474676924607438540499775528279968580827700022951183306195692934187659556732026086708550645811977579688935398644222145803167895329668212890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (733038841089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 733038841088 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G037082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1832550468865 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1832550468864 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-366472786687 : Int) * 1 < (0 : Int) * 1832550468865 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 366472786686 rfl
  have hBridge16 : q11EdgeS003G037082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G037082E2LogY) = N3.frac (366472786687) (1832550468865) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-366472786687) (1832550468865))
  have hInt18 : (1832550468865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (42285808150904574733509954138055869428125794888391181088494616765361657705970295447347745254457042432014881222468518076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (77490877553275617101767098882838930460077144840922079249251931010391995520369505231799685486755831839790070470891967173190497315576171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-366472786687 : Int) * (42863428889855844098902625964211643884865147886960728702649317344743887608419123071451376050321369007007635599492843139230116 : Int) * (77490877553275617101767098882838930460077144840922079249251931010391995520369505231799685486755831839790070470891967173190497315576171875 : Int) = (-15708280232225533972637469775766681465539793329338867918592081527046495964167283874655600394782043641902922249233168069146229742274265692 : Int) * 1832550468865 * 42285808150904574733509954138055869428125794888391181088494616765361657705970295447347745254457042432014881222468518076171875 := rfl
  have hBridge22 : (q11EdgeS003G037082E2LogY * q11EdgeS003G037082E2LogH0) = N3.frac (-15708280232225533972637469775766681465539793329338867918592081527046495964167283874655600394782043641902922249233168069146229742274265692) (77490877553275617101767098882838930460077144840922079249251931010391995520369505231799685486755831839790070470891967173190497315576171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (77490877553275617101767098882838930460077144840922079249251931010391995520369505231799685486755831839790070470891967173190497315576171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77490877553275617101767098882838930460077144840922079249251931010391995520369505231799685486755831839790070470891967173190497315576171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-15708280232225533972637469775766681465539793329338867918592081527046495964167283874655600394782043641902922249233168069146229742274265692 : Int) * (77490877553275617101767098882838930460077144840922079249251931010391995520369505231799685486755831839790070470891967173190497315576171875 : Int) = (-31416560464451067945274939551533362931079586658677735837184163054092991928334567749311200789564087283805844498466336138292459484548531384 : Int) * 1 * 77490877553275617101767098882838930460077144840922079249251931010391995520369505231799685486755831839790070470891967173190497315576171875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G037082E2LogY * q11EdgeS003G037082E2LogH0)) = N3.frac (-31416560464451067945274939551533362931079586658677735837184163054092991928334567749311200789564087283805844498466336138292459484548531384) (77490877553275617101767098882838930460077144840922079249251931010391995520369505231799685486755831839790070470891967173190497315576171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1832550468865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1434403474676924607438540499775528279968580827700022951183306195692934187659556732026086708550645811977579688935398644222145803167895329668212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2628616760060783343757753459534935776709489783270326838762228775477945989163108586272472359165630587338062291826465638164978614811718588698727277601480712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (366472786687 : Int) * (5868144062401124321579571480365250745327390102692699298535170731096718524577248601010545321399338767591015226038755618197894077255244487681 : Int) * (2628616760060783343757753459534935776709489783270326838762228775477945989163108586272472359165630587338062291826465638164978614811718588698727277601480712890625 : Int) = (2150515107228912850531197890020763345239632395082536614344314154904333565423079393411506748206725732518231591789869975662759651526581911585951712302847 : Int) * 1832550468865 * 1434403474676924607438540499775528279968580827700022951183306195692934187659556732026086708550645811977579688935398644222145803167895329668212890625 := rfl
  have hBridge32 : ((-q11EdgeS003G037082E2LogY) * q11EdgeS003G037082E2LogP6) = N3.frac (2150515107228912850531197890020763345239632395082536614344314154904333565423079393411506748206725732518231591789869975662759651526581911585951712302847) (2628616760060783343757753459534935776709489783270326838762228775477945989163108586272472359165630587338062291826465638164978614811718588698727277601480712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1832550468865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1832550468865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3358241220937331334388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-366472786687 : Int) * (-366472786687 : Int) * (3358241220937331334388225 : Int) = (134302303382135404435969 : Int) * 1832550468865 * 1832550468865 := rfl
  have hBridge37 : (q11EdgeS003G037082E2LogY * q11EdgeS003G037082E2LogY) = N3.frac (134302303382135404435969) (3358241220937331334388225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G037082E2LogY ^ 2) = (q11EdgeS003G037082E2LogY * q11EdgeS003G037082E2LogY) := pow_two q11EdgeS003G037082E2LogY
  have hBridge39 : (q11EdgeS003G037082E2LogY ^ 2) = N3.frac (134302303382135404435969) (3358241220937331334388225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3358241220937331334388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3358241220937331334388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3358241220937331334388225 - (134302303382135404435969 : Int) * 1) * (3358241220937331334388225 : Int) = (3223938917555195929952256 : Int) * 1 * 3358241220937331334388225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G037082E2LogY ^ 2)) = N3.frac (3223938917555195929952256) (3358241220937331334388225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2628616760060783343757753459534935776709489783270326838762228775477945989163108586272472359165630587338062291826465638164978614811718588698727277601480712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3358241220937331334388225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2523493493934440632601868241250581307046993684270909715778140971362010400740838924850114524806026107522694746046639569866957473433906605346064328294400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3223938917555195929952256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2150515107228912850531197890020763345239632395082536614344314154904333565423079393411506748206725732518231591789869975662759651526581911585951712302847 : Int) * 3358241220937331334388225 * (2523493493934440632601868241250581307046993684270909715778140971362010400740838924850114524806026107522694746046639569866957473433906605346064328294400000000000 : Int) = (2150515107228912850531197890020763345239632395082536614344314154904333565423079393411506748206725732518231591789869975662759651526581911585951712302847 : Int) * 2628616760060783343757753459534935776709489783270326838762228775477945989163108586272472359165630587338062291826465638164978614811718588698727277601480712890625 * (3223938917555195929952256 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G037082E2LogY) * q11EdgeS003G037082E2LogP6) / ((1 : Rat) - (q11EdgeS003G037082E2LogY ^ 2))) = N3.frac (2150515107228912850531197890020763345239632395082536614344314154904333565423079393411506748206725732518231591789869975662759651526581911585951712302847) (2523493493934440632601868241250581307046993684270909715778140971362010400740838924850114524806026107522694746046639569866957473433906605346064328294400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2523493493934440632601868241250581307046993684270909715778140971362010400740838924850114524806026107522694746046639569866957473433906605346064328294400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1261746746967220316300934120625290653523496842135454857889070485681005200370419462425057262403013053761347373023319784933478736716953302673032164147200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2150515107228912850531197890020763345239632395082536614344314154904333565423079393411506748206725732518231591789869975662759651526581911585951712302847 : Int) * (1261746746967220316300934120625290653523496842135454857889070485681005200370419462425057262403013053761347373023319784933478736716953302673032164147200000000000 : Int) = (2150515107228912850531197890020763345239632395082536614344314154904333565423079393411506748206725732518231591789869975662759651526581911585951712302847 : Int) * 1 * 2523493493934440632601868241250581307046993684270909715778140971362010400740838924850114524806026107522694746046639569866957473433906605346064328294400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G037082E2LogY) * q11EdgeS003G037082E2LogP6) / ((1 : Rat) - (q11EdgeS003G037082E2LogY ^ 2)))) = N3.frac (2150515107228912850531197890020763345239632395082536614344314154904333565423079393411506748206725732518231591789869975662759651526581911585951712302847) (1261746746967220316300934120625290653523496842135454857889070485681005200370419462425057262403013053761347373023319784933478736716953302673032164147200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge61 : (q11EdgeS003G037082E2LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS003G037082E2LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge62 : (q11EdgeS003G037082E2LogK : Rat) = N3.frac (-1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-1 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hBridge66 : (q11EdgeS003G037082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((366519420545 : Int) * 1099511627776 - (733038841089 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G037082E2LogUp - q11EdgeS003G037082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (733038841089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (733038841089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (733038841089 : Int) = (1 : Int) * 1099511627776 * (733038841089 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G037082E2LogUp - q11EdgeS003G037082E2LogDown) / q11EdgeS003G037082E2LogDown) = N3.frac (1) (733038841089) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (77490877553275617101767098882838930460077144840922079249251931010391995520369505231799685486755831839790070470891967173190497315576171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1261746746967220316300934120625290653523496842135454857889070485681005200370419462425057262403013053761347373023319784933478736716953302673032164147200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2775842843327884695862055065375639437751693052698000687355955068498211440814922817335125977286628718274964220651303526853653220777297265880670761123840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-31416560464451067945274939551533362931079586658677735837184163054092991928334567749311200789564087283805844498466336138292459484548531384 : Int) * 1261746746967220316300934120625290653523496842135454857889070485681005200370419462425057262403013053761347373023319784933478736716953302673032164147200000000000 - (2150515107228912850531197890020763345239632395082536614344314154904333565423079393411506748206725732518231591789869975662759651526581911585951712302847 : Int) * 77490877553275617101767098882838930460077144840922079249251931010391995520369505231799685486755831839790070470891967173190497315576171875) * (2775842843327884695862055065375639437751693052698000687355955068498211440814922817335125977286628718274964220651303526853653220777297265880670761123840000000000 : Int) = (-1125389692920797008058555984830483059817021691724802341027606254881400618378455691071408755011728422043709275032251500639135378526281060102903299425135789706289 : Int) * 77490877553275617101767098882838930460077144840922079249251931010391995520369505231799685486755831839790070470891967173190497315576171875 * 1261746746967220316300934120625290653523496842135454857889070485681005200370419462425057262403013053761347373023319784933478736716953302673032164147200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G037082E2LogY * q11EdgeS003G037082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G037082E2LogY) * q11EdgeS003G037082E2LogP6) / ((1 : Rat) - (q11EdgeS003G037082E2LogY ^ 2))))) = N3.frac (-1125389692920797008058555984830483059817021691724802341027606254881400618378455691071408755011728422043709275032251500639135378526281060102903299425135789706289) (2775842843327884695862055065375639437751693052698000687355955068498211440814922817335125977286628718274964220651303526853653220777297265880670761123840000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G037082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2775842843327884695862055065375639437751693052698000687355955068498211440814922817335125977286628718274964220651303526853653220777297265880670761123840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (135539201334369369915139407489044894421469387338769564812302493579014230508541153190191698109698667884519737336489430022151036170766468060579627008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1125389692920797008058555984830483059817021691724802341027606254881400618378455691071408755011728422043709275032251500639135378526281060102903299425135789706289 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 2775842843327884695862055065375639437751693052698000687355955068498211440814922817335125977286628718274964220651303526853653220777297265880670761123840000000000) * (135539201334369369915139407489044894421469387338769564812302493579014230508541153190191698109698667884519737336489430022151036170766468060579627008000000000000000000000 : Int) = (-148899283859913197273606953869737716045825679433568761023085504951618635486239879571855761334824442352284479829402338639515271486088163705157052637690269535173982139469 : Int) * 2775842843327884695862055065375639437751693052698000687355955068498211440814922817335125977286628718274964220651303526853653220777297265880670761123840000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G037082E2LogY * q11EdgeS003G037082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G037082E2LogY) * q11EdgeS003G037082E2LogP6) / ((1 : Rat) - (q11EdgeS003G037082E2LogY ^ 2))))) + ((q11EdgeS003G037082E2LogK : Rat) * L2.hi)) = N3.frac (-148899283859913197273606953869737716045825679433568761023085504951618635486239879571855761334824442352284479829402338639515271486088163705157052637690269535173982139469) (135539201334369369915139407489044894421469387338769564812302493579014230508541153190191698109698667884519737336489430022151036170766468060579627008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (77490877553275617101767098882838930460077144840922079249251931010391995520369505231799685486755831839790070470891967173190497315576171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1261746746967220316300934120625290653523496842135454857889070485681005200370419462425057262403013053761347373023319784933478736716953302673032164147200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (13879214216639423479310275326878197188758465263490003436779775342491057204074614086675629886433143591374821103256517634268266103886486329403353805619200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-31416560464451067945274939551533362931079586658677735837184163054092991928334567749311200789564087283805844498466336138292459484548531384 : Int) * 1261746746967220316300934120625290653523496842135454857889070485681005200370419462425057262403013053761347373023319784933478736716953302673032164147200000000000 + (2150515107228912850531197890020763345239632395082536614344314154904333565423079393411506748206725732518231591789869975662759651526581911585951712302847 : Int) * 77490877553275617101767098882838930460077144840922079249251931010391995520369505231799685486755831839790070470891967173190497315576171875) * (13879214216639423479310275326878197188758465263490003436779775342491057204074614086675629886433143591374821103256517634268266103886486329403353805619200000000000 : Int) = (-5626948417292652681256697212466061718628314863352099013322225758832091683996940016049297120005493649670580259760162483818537428050692966929714442234741277868811 : Int) * 77490877553275617101767098882838930460077144840922079249251931010391995520369505231799685486755831839790070470891967173190497315576171875 * 1261746746967220316300934120625290653523496842135454857889070485681005200370419462425057262403013053761347373023319784933478736716953302673032164147200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G037082E2LogY * q11EdgeS003G037082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082E2LogY) * q11EdgeS003G037082E2LogP6) / ((1 : Rat) - (q11EdgeS003G037082E2LogY ^ 2))))) = N3.frac (-5626948417292652681256697212466061718628314863352099013322225758832091683996940016049297120005493649670580259760162483818537428050692966929714442234741277868811) (13879214216639423479310275326878197188758465263490003436779775342491057204074614086675629886433143591374821103256517634268266103886486329403353805619200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (13879214216639423479310275326878197188758465263490003436779775342491057204074614086675629886433143591374821103256517634268266103886486329403353805619200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (733038841089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4626404738879807826436758442292732396252821754496667812259925114163685734691538028891876628811047863791607034418839211422755367962162109801117935206400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5626948417292652681256697212466061718628314863352099013322225758832091683996940016049297120005493649670580259760162483818537428050692966929714442234741277868811 : Int) * 733038841089 + (1 : Int) * 13879214216639423479310275326878197188758465263490003436779775342491057204074614086675629886433143591374821103256517634268266103886486329403353805619200000000000) * (4626404738879807826436758442292732396252821754496667812259925114163685734691538028891876628811047863791607034418839211422755367962162109801117935206400000000000 : Int) = (-1875649472424572958869536643124217991665830037151278760729143641393502897428939460507807012234245452083711364545563160589173796190731919272068953700647092622937 : Int) * 13879214216639423479310275326878197188758465263490003436779775342491057204074614086675629886433143591374821103256517634268266103886486329403353805619200000000000 * 733038841089 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G037082E2LogY * q11EdgeS003G037082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082E2LogY) * q11EdgeS003G037082E2LogP6) / ((1 : Rat) - (q11EdgeS003G037082E2LogY ^ 2))))) + ((q11EdgeS003G037082E2LogUp - q11EdgeS003G037082E2LogDown) / q11EdgeS003G037082E2LogDown)) = N3.frac (-1875649472424572958869536643124217991665830037151278760729143641393502897428939460507807012234245452083711364545563160589173796190731919272068953700647092622937) (4626404738879807826436758442292732396252821754496667812259925114163685734691538028891876628811047863791607034418839211422755367962162109801117935206400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G037082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4626404738879807826436758442292732396252821754496667812259925114163685734691538028891876628811047863791607034418839211422755367962162109801117935206400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (45179733778123123305046469163014964807156462446256521604100831193004743502847051063397232703232889294839912445496476674050345390255489353526542336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1875649472424572958869536643124217991665830037151278760729143641393502897428939460507807012234245452083711364545563160589173796190731919272068953700647092622937 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 4626404738879807826436758442292732396252821754496667812259925114163685734691538028891876628811047863791607034418839211422755367962162109801117935206400000000000) * (45179733778123123305046469163014964807156462446256521604100831193004743502847051063397232703232889294839912445496476674050345390255489353526542336000000000000000000000 : Int) = (-49633094465901188922914397354377413331789130701498657254637359673033085516760168681581758350019669690168759189843093462457140218141152028240573854075063292349539118737 : Int) * 4626404738879807826436758442292732396252821754496667812259925114163685734691538028891876628811047863791607034418839211422755367962162109801117935206400000000000 * 1000000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G037082E2LogY * q11EdgeS003G037082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082E2LogY) * q11EdgeS003G037082E2LogP6) / ((1 : Rat) - (q11EdgeS003G037082E2LogY ^ 2))))) + ((q11EdgeS003G037082E2LogUp - q11EdgeS003G037082E2LogDown) / q11EdgeS003G037082E2LogDown)) + ((q11EdgeS003G037082E2LogK : Rat) * L2.lo)) = N3.frac (-49633094465901188922914397354377413331789130701498657254637359673033085516760168681581758350019669690168759189843093462457140218141152028240573854075063292349539118737) (45179733778123123305046469163014964807156462446256521604100831193004743502847051063397232703232889294839912445496476674050345390255489353526542336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (135539201334369369915139407489044894421469387338769564812302493579014230508541153190191698109698667884519737336489430022151036170766468060579627008000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1207890354671 : Int) * 135539201334369369915139407489044894421469387338769564812302493579014230508541153190191698109698667884519737336489430022151036170766468060579627008000000000000000000000 ≤ (-148899283859913197273606953869737716045825679433568761023085504951618635486239879571855761334824442352284479829402338639515271486088163705157052637690269535173982139469 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101650800548348992202972634064140625651092380556093849908085022066314984042655245867099050016999952424374356744033039357903413503524909136667928832672010468488753709056 rfl
  have hInt115 : (-148899283859913197273606953869737716045825679433568761023085504951618635486239879571855761334824442352284479829402338639515271486088163705157052637690269535173982139469 : Int) * 1099511627776 < ((-1207890354671 : Int)+1) * 135539201334369369915139407489044894421469387338769564812302493579014230508541153190191698109698667884519737336489430022151036170766468060579627008000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33888400786020377712166773424904268770377006782675714904217471512699246465885907323092648092698715460145380592456390664247622667241558923911698175327989531511246290943 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G037082E2LogY * q11EdgeS003G037082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G037082E2LogY) * q11EdgeS003G037082E2LogP6) / ((1 : Rat) - (q11EdgeS003G037082E2LogY ^ 2))))) + ((q11EdgeS003G037082E2LogK : Rat) * L2.hi))) = N3.frac (-1207890354671) 1099511627776 := root129_rdn_cert (-1207890354671 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (45179733778123123305046469163014964807156462446256521604100831193004743502847051063397232703232889294839912445496476674050345390255489353526542336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1207890350920 : Int)-1) * 45179733778123123305046469163014964807156462446256521604100831193004743502847051063397232703232889294839912445496476674050345390255489353526542336000000000000000000000 < (-49633094465901188922914397354377413331789130701498657254637359673033085516760168681581758350019669690168759189843093462457140218141152028240573854075063292349539118737 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11503002269823746508573343806853852372942582437536163706895722434736074670594674469865118877624077341115796950208441974703937575077371496384359994532475994092588761087 rfl
  have hInt119 : (-49633094465901188922914397354377413331789130701498657254637359673033085516760168681581758350019669690168759189843093462457140218141152028240573854075063292349539118737 : Int) * 1099511627776 ≤ (-1207890350920 : Int) * 45179733778123123305046469163014964807156462446256521604100831193004743502847051063397232703232889294839912445496476674050345390255489353526542336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33676731508299376796473125356161112434213880008720357897205108758268668832252376593532113825608811953724115495288034699346407815178117857142182341467524005907411238912 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G037082E2LogY * q11EdgeS003G037082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082E2LogY) * q11EdgeS003G037082E2LogP6) / ((1 : Rat) - (q11EdgeS003G037082E2LogY ^ 2))))) + ((q11EdgeS003G037082E2LogUp - q11EdgeS003G037082E2LogDown) / q11EdgeS003G037082E2LogDown)) + ((q11EdgeS003G037082E2LogK : Rat) * L2.lo))) = N3.frac (-1207890350920) 1099511627776 := root129_rup_cert (-1207890350920 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G037082E2LogPositive.lo = N3.frac (-1207890354671) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G037082E2LogPositive.hi = N3.frac (-150986293865) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1207890354671 : Int) * 1099511627776 = (-1207890354671 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G037082E2LogY * q11EdgeS003G037082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G037082E2LogY) * q11EdgeS003G037082E2LogP6) / ((1 : Rat) - (q11EdgeS003G037082E2LogY ^ 2))))) + ((q11EdgeS003G037082E2LogK : Rat) * L2.hi))) = q11EdgeS003G037082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1207890350920 : Int) * 137438953472 = (-150986293865 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G037082E2LogY * q11EdgeS003G037082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G037082E2LogY) * q11EdgeS003G037082E2LogP6) / ((1 : Rat) - (q11EdgeS003G037082E2LogY ^ 2))))) + ((q11EdgeS003G037082E2LogUp - q11EdgeS003G037082E2LogDown) / q11EdgeS003G037082E2LogDown)) + ((q11EdgeS003G037082E2LogK : Rat) * L2.lo))) = q11EdgeS003G037082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G037082E2LogValue : QI := ⟨((-1207890354671 : Rat) / 1099511627776), ((-150986293865 : Rat) / 137438953472)⟩
theorem q11EdgeS003G037082E2LogValue_exact : logI q11EdgeS003G037082E2LogArgument = q11EdgeS003G037082E2LogValue := by
  refine q11LogI082_exact q11EdgeS003G037082E2LogArgument q11EdgeS003G037082E2LogK q11EdgeS003G037082E2LogPositive q11EdgeS003G037082E2LogValue q11EdgeS003G037082E2LogK_exact q11EdgeS003G037082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082E2LogArgument = N3.frac (9273335242254449393245071172036494622984001) (27818825840013550286627689322685000025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27818825840013550286627689322685000025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27818825840013550286627689322685000024999999 rfl
  have hInt7 : (0 : Int) * 27818825840013550286627689322685000025000000 < (9273335242254449393245071172036494622984001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9273335242254449393245071172036494622984000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G037082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G037082E2LogPositive.lo = N3.frac (-1207890354671) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G037082E2LogPositive.hi = N3.frac (-150986293865) (137438953472) := rfl
  have hBridge11 : q11EdgeS003G037082E2LogValue.lo = N3.frac (-1207890354671) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G037082E2LogValue.hi = N3.frac (-150986293865) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1207890354671 : Int) * 1099511627776 = (-1207890354671 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G037082E2LogPositive.lo = q11EdgeS003G037082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-150986293865 : Int) * 137438953472 = (-150986293865 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS003G037082E2LogPositive.hi = q11EdgeS003G037082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G037082E2AtanMagnitude : Rat := ((1442080824358279492001 : Rat) / 2682114490150000000000)
def q11EdgeS003G037082E2AtanReduced : Rat := ((1442080824358279492001 : Rat) / 2682114490150000000000)
def q11EdgeS003G037082E2AtanRatio : Rat := ((202047158566558984002 : Rat) / 6806309804658279492001)
def q11EdgeS003G037082E2AtanDown : Rat := ((16319650925 : Rat) / 549755813888)
def q11EdgeS003G037082E2AtanUp : Rat := ((32639301851 : Rat) / 1099511627776)
def q11EdgeS003G037082E2AtanIndex : Nat := 2
theorem q11EdgeS003G037082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G037082E2AtanArgument = q11EdgeS003G037082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS003G037082E2AtanArgument = N3.frac (1442080824358279492001) (2682114490150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt5 : (0 : Int) * 2682114490150000000000 ≤ (1442080824358279492001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1442080824358279492001 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G037082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G037082E2AtanMagnitude = N3.frac (1442080824358279492001) (2682114490150000000000) := rfl
  have hInt8 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1442080824358279492001 : Int) * 2682114490150000000000 = (1442080824358279492001 : Int) * 2682114490150000000000 := rfl
  have hBridge11 : q11EdgeS003G037082E2AtanArgument = q11EdgeS003G037082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G037082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS003G037082E2AtanMagnitude = q11EdgeS003G037082E2AtanReduced := by
  have hBridge1 : q11EdgeS003G037082E2AtanMagnitude = N3.frac (1442080824358279492001) (2682114490150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (1442080824358279492001 : Int) * 1 ≤ (1 : Int) * 2682114490150000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1240033665791720507999 rfl
  have hBridge6 : q11EdgeS003G037082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G037082E2AtanReduced = N3.frac (1442080824358279492001) (2682114490150000000000) := rfl
  have hInt8 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1442080824358279492001 : Int) * 2682114490150000000000 = (1442080824358279492001 : Int) * 2682114490150000000000 := rfl
  have hBridge11 : q11EdgeS003G037082E2AtanMagnitude = q11EdgeS003G037082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G037082E2AtanIndex_exact : atIdx q11EdgeS003G037082E2AtanReduced = q11EdgeS003G037082E2AtanIndex := by
  have hBridge1 : q11EdgeS003G037082E2AtanReduced = N3.frac (1442080824358279492001) (2682114490150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt12 : (1 : Int) * 2682114490150000000000 ≤ (1442080824358279492001 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8854532104716235936008 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G037082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt24 : (3 : Int) * 2682114490150000000000 ≤ (1442080824358279492001 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3490303124416235936008 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G037082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (1442080824358279492001 : Int) * 8 < (5 : Int) * 2682114490150000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1873925855883764063991 rfl
  have hBridge37 : q11EdgeS003G037082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS003G037082E2AtanIndex]
theorem q11EdgeS003G037082E2AtanRatio_exact : (q11EdgeS003G037082E2AtanReduced - (q11EdgeS003G037082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS003G037082E2AtanReduced * ((q11EdgeS003G037082E2AtanIndex : Rat) / 4)) = q11EdgeS003G037082E2AtanRatio := by
  have hBridge1 : q11EdgeS003G037082E2AtanReduced = N3.frac (1442080824358279492001) (2682114490150000000000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS003G037082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS003G037082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G037082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G037082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1442080824358279492001 : Int) * 2 - (1 : Int) * 2682114490150000000000) * (2682114490150000000000 : Int) = (101023579283279492001 : Int) * 2682114490150000000000 * 2 := rfl
  have hBridge16 : (q11EdgeS003G037082E2AtanReduced - ((q11EdgeS003G037082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (101023579283279492001) (2682114490150000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5364228980300000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1442080824358279492001 : Int) * (1 : Int) * (5364228980300000000000 : Int) = (1442080824358279492001 : Int) * 2682114490150000000000 * 2 := rfl
  have hBridge22 : (q11EdgeS003G037082E2AtanReduced * ((q11EdgeS003G037082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (1442080824358279492001) (5364228980300000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5364228980300000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5364228980300000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5364228980300000000000 + (1442080824358279492001 : Int) * 1) * (5364228980300000000000 : Int) = (6806309804658279492001 : Int) * 1 * 5364228980300000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G037082E2AtanReduced * ((q11EdgeS003G037082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (6806309804658279492001) (5364228980300000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2682114490150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5364228980300000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6806309804658279492001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6806309804658279492001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (101023579283279492001 : Int) * 5364228980300000000000 * (6806309804658279492001 : Int) = (202047158566558984002 : Int) * 2682114490150000000000 * (6806309804658279492001 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G037082E2AtanReduced - ((q11EdgeS003G037082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G037082E2AtanReduced * ((q11EdgeS003G037082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (202047158566558984002) (6806309804658279492001) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G037082E2AtanRatio = N3.frac (202047158566558984002) (6806309804658279492001) := rfl
  have hInt35 : (6806309804658279492001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6806309804658279492001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (202047158566558984002 : Int) * 6806309804658279492001 = (202047158566558984002 : Int) * 6806309804658279492001 := rfl
  have hBridge38 : ((q11EdgeS003G037082E2AtanReduced - ((q11EdgeS003G037082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G037082E2AtanReduced * ((q11EdgeS003G037082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G037082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G037082E2AtanDown_exact : rdn q11EdgeS003G037082E2AtanRatio = q11EdgeS003G037082E2AtanDown := by
  have hBridge1 : q11EdgeS003G037082E2AtanRatio = N3.frac (202047158566558984002) (6806309804658279492001) := rfl
  have hInt2 : 0 < (6806309804658279492001 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (32639301850 : Int) * 6806309804658279492001 ≤ (202047158566558984002 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4176730898070463337702 rfl
  have hInt4 : (202047158566558984002 : Int) * 1099511627776 < ((32639301850 : Int)+1) * 6806309804658279492001 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2629578906587816154298 rfl
  have hBridge5 : (rdn q11EdgeS003G037082E2AtanRatio) = N3.frac (32639301850) 1099511627776 := root129_rdn_cert (32639301850 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G037082E2AtanDown = N3.frac (16319650925) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32639301850 : Int) * 549755813888 = (16319650925 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G037082E2AtanRatio) = q11EdgeS003G037082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G037082E2AtanUp_exact : rup q11EdgeS003G037082E2AtanRatio = q11EdgeS003G037082E2AtanUp := by
  have hBridge1 : q11EdgeS003G037082E2AtanRatio = N3.frac (202047158566558984002) (6806309804658279492001) := rfl
  have hInt2 : 0 < (6806309804658279492001 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((32639301851 : Int)-1) * 6806309804658279492001 < (202047158566558984002 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4176730898070463337701 rfl
  have hInt4 : (202047158566558984002 : Int) * 1099511627776 ≤ (32639301851 : Int) * 6806309804658279492001 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2629578906587816154299 rfl
  have hBridge5 : (rup q11EdgeS003G037082E2AtanRatio) = N3.frac (32639301851) 1099511627776 := root129_rup_cert (32639301851 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G037082E2AtanUp = N3.frac (32639301851) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32639301851 : Int) * 1099511627776 = (32639301851 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G037082E2AtanRatio) = q11EdgeS003G037082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G037082E2AtanH0 : Rat := ((1747044725131079862521923307330167897134084456987524869066731316059308894094558070195782145921542399771963486174537078857 : Rat) / (693 * 2 ^ 390))
def q11EdgeS003G037082E2AtanH1 : Rat := ((1926376123114557268789414876861424870031410359259612114807154496421005244979532322236786847627551 : Rat) / (693 * 2 ^ 312))
def q11EdgeS003G037082E2AtanH2 : Rat := ((19119606909405204859407902199223765716000794094654662146094988829526676637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G037082E2AtanH3 : Rat := ((9036847841934509318019565700440814105765410549039 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G037082E2AtanH4 : Rat := ((3322149024883405550241359 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G037082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G037082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G037082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G037082E2AtanP1 : Rat := ((266331006313853355625 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G037082E2AtanP2 : Rat := ((70932204924149795978667946337072719140625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G037082E2AtanP3 : Rat := ((18891445517509279395017950755970658259395811960678322509765625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G037082E2AtanP4 : Rat := ((5031377695401580563887354243098179672579492150425787345348725801354663238525390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G037082E2AtanP5 : Rat := ((1340011884761379298688731518147532572666292445960240682998276194363301951680863469852242374420166015625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G037082E2AtanP6 : Rat := ((356886713741021445177084041389007155841285451168096574597268508802280607964404786764548992045758773771004736423492431640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G037082E2AtanH6_exact : hsum (-q11EdgeS003G037082E2AtanDown ^ 2) 6 0 = q11EdgeS003G037082E2AtanH6 := by
  have hBridge1 : q11EdgeS003G037082E2AtanDown = N3.frac (16319650925) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16319650925 : Int) * (16319650925 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (266331006313853355625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G037082E2AtanDown * q11EdgeS003G037082E2AtanDown) = N3.frac (266331006313853355625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082E2AtanDown ^ 2) = (q11EdgeS003G037082E2AtanDown * q11EdgeS003G037082E2AtanDown) := pow_two q11EdgeS003G037082E2AtanDown
  have hBridge8 : (q11EdgeS003G037082E2AtanDown ^ 2) = N3.frac (266331006313853355625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082E2AtanDown ^ 2)) = N3.frac (-266331006313853355625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (266331006313853355625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G037082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G037082E2AtanH5_exact : hsum (-q11EdgeS003G037082E2AtanDown ^ 2) 5 1 = q11EdgeS003G037082E2AtanH5 := by
  have hBridge1 : q11EdgeS003G037082E2AtanDown = N3.frac (16319650925) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16319650925 : Int) * (16319650925 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (266331006313853355625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G037082E2AtanDown * q11EdgeS003G037082E2AtanDown) = N3.frac (266331006313853355625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082E2AtanDown ^ 2) = (q11EdgeS003G037082E2AtanDown * q11EdgeS003G037082E2AtanDown) := pow_two q11EdgeS003G037082E2AtanDown
  have hBridge8 : (q11EdgeS003G037082E2AtanDown ^ 2) = N3.frac (266331006313853355625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082E2AtanDown ^ 2)) = N3.frac (-266331006313853355625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (266331006313853355625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-266331006313853355625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G037082E2AtanDown ^ 2)) * q11EdgeS003G037082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G037082E2AtanDown ^ 2)) * q11EdgeS003G037082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G037082E2AtanDown ^ 2)) * q11EdgeS003G037082E2AtanH6)) = q11EdgeS003G037082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082E2AtanDown ^ 2) 5 0 q11EdgeS003G037082E2AtanH6 q11EdgeS003G037082E2AtanH5 q11EdgeS003G037082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_26765ef2bed9dd18 : q11EdgeS003G037082E2AtanH4 = N3.frac (3322149024883405550241359) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G037082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082E2AtanH4_exact : hsum (-q11EdgeS003G037082E2AtanDown ^ 2) 4 2 = q11EdgeS003G037082E2AtanH4 := by
  have hBridge1 : q11EdgeS003G037082E2AtanDown = N3.frac (16319650925) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16319650925 : Int) * (16319650925 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (266331006313853355625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G037082E2AtanDown * q11EdgeS003G037082E2AtanDown) = N3.frac (266331006313853355625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082E2AtanDown ^ 2) = (q11EdgeS003G037082E2AtanDown * q11EdgeS003G037082E2AtanDown) := pow_two q11EdgeS003G037082E2AtanDown
  have hBridge8 : (q11EdgeS003G037082E2AtanDown ^ 2) = N3.frac (266331006313853355625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082E2AtanDown ^ 2)) = N3.frac (-266331006313853355625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (266331006313853355625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082E2AtanH4 = N3.frac (3322149024883405550241359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_26765ef2bed9dd18
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-266331006313853355625 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-266331006313853355625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G037082E2AtanDown ^ 2)) * q11EdgeS003G037082E2AtanH5) = N3.frac (-266331006313853355625) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-266331006313853355625 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322149024883405550241359 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G037082E2AtanDown ^ 2)) * q11EdgeS003G037082E2AtanH5)) = N3.frac (3322149024883405550241359) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322149024883405550241359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322149024883405550241359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G037082E2AtanDown ^ 2)) * q11EdgeS003G037082E2AtanH5)) = q11EdgeS003G037082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082E2AtanDown ^ 2) 4 1 q11EdgeS003G037082E2AtanH5 q11EdgeS003G037082E2AtanH4 q11EdgeS003G037082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_eeaa6d49e1dea1d4 : q11EdgeS003G037082E2AtanH3 = N3.frac (9036847841934509318019565700440814105765410549039) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G037082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082E2AtanH3_exact : hsum (-q11EdgeS003G037082E2AtanDown ^ 2) 3 3 = q11EdgeS003G037082E2AtanH3 := by
  have hBridge1 : q11EdgeS003G037082E2AtanDown = N3.frac (16319650925) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16319650925 : Int) * (16319650925 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (266331006313853355625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G037082E2AtanDown * q11EdgeS003G037082E2AtanDown) = N3.frac (266331006313853355625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082E2AtanDown ^ 2) = (q11EdgeS003G037082E2AtanDown * q11EdgeS003G037082E2AtanDown) := pow_two q11EdgeS003G037082E2AtanDown
  have hBridge8 : (q11EdgeS003G037082E2AtanDown ^ 2) = N3.frac (266331006313853355625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082E2AtanDown ^ 2)) = N3.frac (-266331006313853355625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (266331006313853355625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082E2AtanH3 = N3.frac (9036847841934509318019565700440814105765410549039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_eeaa6d49e1dea1d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082E2AtanH4 = N3.frac (3322149024883405550241359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_26765ef2bed9dd18
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-266331006313853355625 : Int) * (3322149024883405550241359 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-884791292921784052247743141598154050810294375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082E2AtanDown ^ 2)) * q11EdgeS003G037082E2AtanH4) = N3.frac (-884791292921784052247743141598154050810294375) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-884791292921784052247743141598154050810294375 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9036847841934509318019565700440814105765410549039 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G037082E2AtanDown ^ 2)) * q11EdgeS003G037082E2AtanH4)) = N3.frac (9036847841934509318019565700440814105765410549039) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9036847841934509318019565700440814105765410549039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9036847841934509318019565700440814105765410549039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G037082E2AtanDown ^ 2)) * q11EdgeS003G037082E2AtanH4)) = q11EdgeS003G037082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082E2AtanDown ^ 2) 3 2 q11EdgeS003G037082E2AtanH4 q11EdgeS003G037082E2AtanH3 q11EdgeS003G037082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fbf6d401cde895ed : q11EdgeS003G037082E2AtanH2 = N3.frac (19119606909405204859407902199223765716000794094654662146094988829526676637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G037082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082E2AtanH2_exact : hsum (-q11EdgeS003G037082E2AtanDown ^ 2) 2 4 = q11EdgeS003G037082E2AtanH2 := by
  have hBridge1 : q11EdgeS003G037082E2AtanDown = N3.frac (16319650925) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16319650925 : Int) * (16319650925 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (266331006313853355625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G037082E2AtanDown * q11EdgeS003G037082E2AtanDown) = N3.frac (266331006313853355625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082E2AtanDown ^ 2) = (q11EdgeS003G037082E2AtanDown * q11EdgeS003G037082E2AtanDown) := pow_two q11EdgeS003G037082E2AtanDown
  have hBridge8 : (q11EdgeS003G037082E2AtanDown ^ 2) = N3.frac (266331006313853355625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082E2AtanDown ^ 2)) = N3.frac (-266331006313853355625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (266331006313853355625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082E2AtanH2 = N3.frac (19119606909405204859407902199223765716000794094654662146094988829526676637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fbf6d401cde895ed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082E2AtanH3 = N3.frac (9036847841934509318019565700440814105765410549039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_eeaa6d49e1dea1d4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-266331006313853355625 : Int) * (9036847841934509318019565700440814105765410549039 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-2406792779647591872248210201629767638735995240329876963105663768994375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082E2AtanDown ^ 2)) * q11EdgeS003G037082E2AtanH3) = N3.frac (-2406792779647591872248210201629767638735995240329876963105663768994375) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-2406792779647591872248210201629767638735995240329876963105663768994375 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19119606909405204859407902199223765716000794094654662146094988829526676637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G037082E2AtanDown ^ 2)) * q11EdgeS003G037082E2AtanH3)) = N3.frac (19119606909405204859407902199223765716000794094654662146094988829526676637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19119606909405204859407902199223765716000794094654662146094988829526676637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19119606909405204859407902199223765716000794094654662146094988829526676637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G037082E2AtanDown ^ 2)) * q11EdgeS003G037082E2AtanH3)) = q11EdgeS003G037082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082E2AtanDown ^ 2) 2 3 q11EdgeS003G037082E2AtanH3 q11EdgeS003G037082E2AtanH2 q11EdgeS003G037082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_34951496ba5899f1 : q11EdgeS003G037082E2AtanH1 = N3.frac (1926376123114557268789414876861424870031410359259612114807154496421005244979532322236786847627551) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G037082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082E2AtanH1_exact : hsum (-q11EdgeS003G037082E2AtanDown ^ 2) 1 5 = q11EdgeS003G037082E2AtanH1 := by
  have hBridge1 : q11EdgeS003G037082E2AtanDown = N3.frac (16319650925) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16319650925 : Int) * (16319650925 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (266331006313853355625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G037082E2AtanDown * q11EdgeS003G037082E2AtanDown) = N3.frac (266331006313853355625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082E2AtanDown ^ 2) = (q11EdgeS003G037082E2AtanDown * q11EdgeS003G037082E2AtanDown) := pow_two q11EdgeS003G037082E2AtanDown
  have hBridge8 : (q11EdgeS003G037082E2AtanDown ^ 2) = N3.frac (266331006313853355625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082E2AtanDown ^ 2)) = N3.frac (-266331006313853355625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (266331006313853355625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082E2AtanH1 = N3.frac (1926376123114557268789414876861424870031410359259612114807154496421005244979532322236786847627551) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_34951496ba5899f1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082E2AtanH2 = N3.frac (19119606909405204859407902199223765716000794094654662146094988829526676637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fbf6d401cde895ed
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-266331006313853355625 : Int) * (19119606909405204859407902199223765716000794094654662146094988829526676637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-1018428829701438371717990815006920879623799585648783074746329387325835705342549072995348006625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082E2AtanDown ^ 2)) * q11EdgeS003G037082E2AtanH2) = N3.frac (-1018428829701438371717990815006920879623799585648783074746329387325835705342549072995348006625) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-1018428829701438371717990815006920879623799585648783074746329387325835705342549072995348006625 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1926376123114557268789414876861424870031410359259612114807154496421005244979532322236786847627551 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G037082E2AtanDown ^ 2)) * q11EdgeS003G037082E2AtanH2)) = N3.frac (1926376123114557268789414876861424870031410359259612114807154496421005244979532322236786847627551) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1926376123114557268789414876861424870031410359259612114807154496421005244979532322236786847627551 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1926376123114557268789414876861424870031410359259612114807154496421005244979532322236786847627551 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G037082E2AtanDown ^ 2)) * q11EdgeS003G037082E2AtanH2)) = q11EdgeS003G037082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082E2AtanDown ^ 2) 1 4 q11EdgeS003G037082E2AtanH2 q11EdgeS003G037082E2AtanH1 q11EdgeS003G037082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0bb6e130f319c139 : q11EdgeS003G037082E2AtanH0 = N3.frac (1747044725131079862521923307330167897134084456987524869066731316059308894094558070195782145921542399771963486174537078857) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G037082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082E2AtanH0_exact : hsum (-q11EdgeS003G037082E2AtanDown ^ 2) 0 6 = q11EdgeS003G037082E2AtanH0 := by
  have hBridge1 : q11EdgeS003G037082E2AtanDown = N3.frac (16319650925) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16319650925 : Int) * (16319650925 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (266331006313853355625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G037082E2AtanDown * q11EdgeS003G037082E2AtanDown) = N3.frac (266331006313853355625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G037082E2AtanDown ^ 2) = (q11EdgeS003G037082E2AtanDown * q11EdgeS003G037082E2AtanDown) := pow_two q11EdgeS003G037082E2AtanDown
  have hBridge8 : (q11EdgeS003G037082E2AtanDown ^ 2) = N3.frac (266331006313853355625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G037082E2AtanDown ^ 2)) = N3.frac (-266331006313853355625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (266331006313853355625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G037082E2AtanH0 = N3.frac (1747044725131079862521923307330167897134084456987524869066731316059308894094558070195782145921542399771963486174537078857) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0bb6e130f319c139
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G037082E2AtanH1 = N3.frac (1926376123114557268789414876861424870031410359259612114807154496421005244979532322236786847627551) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_34951496ba5899f1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-266331006313853355625 : Int) * (1926376123114557268789414876861424870031410359259612114807154496421005244979532322236786847627551 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-513053691408079501076679191401662348812139136158621550111393005797357914886214841663391015113378729092078451550824375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G037082E2AtanDown ^ 2)) * q11EdgeS003G037082E2AtanH1) = N3.frac (-513053691408079501076679191401662348812139136158621550111393005797357914886214841663391015113378729092078451550824375) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-513053691408079501076679191401662348812139136158621550111393005797357914886214841663391015113378729092078451550824375 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1747044725131079862521923307330167897134084456987524869066731316059308894094558070195782145921542399771963486174537078857 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G037082E2AtanDown ^ 2)) * q11EdgeS003G037082E2AtanH1)) = N3.frac (1747044725131079862521923307330167897134084456987524869066731316059308894094558070195782145921542399771963486174537078857) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1747044725131079862521923307330167897134084456987524869066731316059308894094558070195782145921542399771963486174537078857 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1747044725131079862521923307330167897134084456987524869066731316059308894094558070195782145921542399771963486174537078857 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G037082E2AtanDown ^ 2)) * q11EdgeS003G037082E2AtanH1)) = q11EdgeS003G037082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G037082E2AtanDown ^ 2) 0 5 q11EdgeS003G037082E2AtanH1 q11EdgeS003G037082E2AtanH0 q11EdgeS003G037082E2AtanH1_exact hBridge33
theorem q11EdgeS003G037082E2AtanP0_exact : (q11EdgeS003G037082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G037082E2AtanP0 := by
  have hBridge1 : q11EdgeS003G037082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G037082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9a9fc17ee99702c9 : q11EdgeS003G037082E2AtanP1 = N3.frac (266331006313853355625) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G037082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082E2AtanP1_exact : (q11EdgeS003G037082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G037082E2AtanP1 := by
  have hBridge1 : q11EdgeS003G037082E2AtanP1 = N3.frac (266331006313853355625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9a9fc17ee99702c9
  have hBridge2 : q11EdgeS003G037082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G037082E2AtanDown = N3.frac (16319650925) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16319650925 : Int) * (16319650925 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (266331006313853355625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G037082E2AtanDown * q11EdgeS003G037082E2AtanDown) = N3.frac (266331006313853355625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082E2AtanDown ^ 2) = (q11EdgeS003G037082E2AtanDown * q11EdgeS003G037082E2AtanDown) := pow_two q11EdgeS003G037082E2AtanDown
  have hBridge10 : (q11EdgeS003G037082E2AtanDown ^ 2) = N3.frac (266331006313853355625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (266331006313853355625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (266331006313853355625 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082E2AtanP0 * (q11EdgeS003G037082E2AtanDown ^ 2)) = N3.frac (266331006313853355625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (266331006313853355625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (266331006313853355625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082E2AtanP0 * (q11EdgeS003G037082E2AtanDown ^ 2)) = q11EdgeS003G037082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082E2AtanDown ^ 2) 0 q11EdgeS003G037082E2AtanP0 q11EdgeS003G037082E2AtanP1 q11EdgeS003G037082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2f780f0766267559 : q11EdgeS003G037082E2AtanP2 = N3.frac (70932204924149795978667946337072719140625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G037082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082E2AtanP2_exact : (q11EdgeS003G037082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G037082E2AtanP2 := by
  have hBridge1 : q11EdgeS003G037082E2AtanP2 = N3.frac (70932204924149795978667946337072719140625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2f780f0766267559
  have hBridge2 : q11EdgeS003G037082E2AtanP1 = N3.frac (266331006313853355625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9a9fc17ee99702c9
  have hBridge3 : q11EdgeS003G037082E2AtanDown = N3.frac (16319650925) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16319650925 : Int) * (16319650925 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (266331006313853355625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G037082E2AtanDown * q11EdgeS003G037082E2AtanDown) = N3.frac (266331006313853355625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082E2AtanDown ^ 2) = (q11EdgeS003G037082E2AtanDown * q11EdgeS003G037082E2AtanDown) := pow_two q11EdgeS003G037082E2AtanDown
  have hBridge10 : (q11EdgeS003G037082E2AtanDown ^ 2) = N3.frac (266331006313853355625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (266331006313853355625 : Int) * (266331006313853355625 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (70932204924149795978667946337072719140625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082E2AtanP1 * (q11EdgeS003G037082E2AtanDown ^ 2)) = N3.frac (70932204924149795978667946337072719140625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (70932204924149795978667946337072719140625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (70932204924149795978667946337072719140625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082E2AtanP1 * (q11EdgeS003G037082E2AtanDown ^ 2)) = q11EdgeS003G037082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082E2AtanDown ^ 2) 1 q11EdgeS003G037082E2AtanP1 q11EdgeS003G037082E2AtanP2 q11EdgeS003G037082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_14a3b87aecf72d43 : q11EdgeS003G037082E2AtanP3 = N3.frac (18891445517509279395017950755970658259395811960678322509765625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G037082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082E2AtanP3_exact : (q11EdgeS003G037082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G037082E2AtanP3 := by
  have hBridge1 : q11EdgeS003G037082E2AtanP3 = N3.frac (18891445517509279395017950755970658259395811960678322509765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_14a3b87aecf72d43
  have hBridge2 : q11EdgeS003G037082E2AtanP2 = N3.frac (70932204924149795978667946337072719140625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2f780f0766267559
  have hBridge3 : q11EdgeS003G037082E2AtanDown = N3.frac (16319650925) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16319650925 : Int) * (16319650925 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (266331006313853355625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G037082E2AtanDown * q11EdgeS003G037082E2AtanDown) = N3.frac (266331006313853355625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082E2AtanDown ^ 2) = (q11EdgeS003G037082E2AtanDown * q11EdgeS003G037082E2AtanDown) := pow_two q11EdgeS003G037082E2AtanDown
  have hBridge10 : (q11EdgeS003G037082E2AtanDown ^ 2) = N3.frac (266331006313853355625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (70932204924149795978667946337072719140625 : Int) * (266331006313853355625 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (18891445517509279395017950755970658259395811960678322509765625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082E2AtanP2 * (q11EdgeS003G037082E2AtanDown ^ 2)) = N3.frac (18891445517509279395017950755970658259395811960678322509765625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18891445517509279395017950755970658259395811960678322509765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (18891445517509279395017950755970658259395811960678322509765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082E2AtanP2 * (q11EdgeS003G037082E2AtanDown ^ 2)) = q11EdgeS003G037082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082E2AtanDown ^ 2) 2 q11EdgeS003G037082E2AtanP2 q11EdgeS003G037082E2AtanP3 q11EdgeS003G037082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_56a9267d1446f44e : q11EdgeS003G037082E2AtanP4 = N3.frac (5031377695401580563887354243098179672579492150425787345348725801354663238525390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G037082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082E2AtanP4_exact : (q11EdgeS003G037082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G037082E2AtanP4 := by
  have hBridge1 : q11EdgeS003G037082E2AtanP4 = N3.frac (5031377695401580563887354243098179672579492150425787345348725801354663238525390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_56a9267d1446f44e
  have hBridge2 : q11EdgeS003G037082E2AtanP3 = N3.frac (18891445517509279395017950755970658259395811960678322509765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_14a3b87aecf72d43
  have hBridge3 : q11EdgeS003G037082E2AtanDown = N3.frac (16319650925) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16319650925 : Int) * (16319650925 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (266331006313853355625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G037082E2AtanDown * q11EdgeS003G037082E2AtanDown) = N3.frac (266331006313853355625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082E2AtanDown ^ 2) = (q11EdgeS003G037082E2AtanDown * q11EdgeS003G037082E2AtanDown) := pow_two q11EdgeS003G037082E2AtanDown
  have hBridge10 : (q11EdgeS003G037082E2AtanDown ^ 2) = N3.frac (266331006313853355625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18891445517509279395017950755970658259395811960678322509765625 : Int) * (266331006313853355625 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (5031377695401580563887354243098179672579492150425787345348725801354663238525390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082E2AtanP3 * (q11EdgeS003G037082E2AtanDown ^ 2)) = N3.frac (5031377695401580563887354243098179672579492150425787345348725801354663238525390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5031377695401580563887354243098179672579492150425787345348725801354663238525390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (5031377695401580563887354243098179672579492150425787345348725801354663238525390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082E2AtanP3 * (q11EdgeS003G037082E2AtanDown ^ 2)) = q11EdgeS003G037082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082E2AtanDown ^ 2) 3 q11EdgeS003G037082E2AtanP3 q11EdgeS003G037082E2AtanP4 q11EdgeS003G037082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d6b5c5999578f55d : q11EdgeS003G037082E2AtanP5 = N3.frac (1340011884761379298688731518147532572666292445960240682998276194363301951680863469852242374420166015625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G037082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082E2AtanP5_exact : (q11EdgeS003G037082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G037082E2AtanP5 := by
  have hBridge1 : q11EdgeS003G037082E2AtanP5 = N3.frac (1340011884761379298688731518147532572666292445960240682998276194363301951680863469852242374420166015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d6b5c5999578f55d
  have hBridge2 : q11EdgeS003G037082E2AtanP4 = N3.frac (5031377695401580563887354243098179672579492150425787345348725801354663238525390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_56a9267d1446f44e
  have hBridge3 : q11EdgeS003G037082E2AtanDown = N3.frac (16319650925) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16319650925 : Int) * (16319650925 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (266331006313853355625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G037082E2AtanDown * q11EdgeS003G037082E2AtanDown) = N3.frac (266331006313853355625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082E2AtanDown ^ 2) = (q11EdgeS003G037082E2AtanDown * q11EdgeS003G037082E2AtanDown) := pow_two q11EdgeS003G037082E2AtanDown
  have hBridge10 : (q11EdgeS003G037082E2AtanDown ^ 2) = N3.frac (266331006313853355625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5031377695401580563887354243098179672579492150425787345348725801354663238525390625 : Int) * (266331006313853355625 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1340011884761379298688731518147532572666292445960240682998276194363301951680863469852242374420166015625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082E2AtanP4 * (q11EdgeS003G037082E2AtanDown ^ 2)) = N3.frac (1340011884761379298688731518147532572666292445960240682998276194363301951680863469852242374420166015625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1340011884761379298688731518147532572666292445960240682998276194363301951680863469852242374420166015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1340011884761379298688731518147532572666292445960240682998276194363301951680863469852242374420166015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082E2AtanP4 * (q11EdgeS003G037082E2AtanDown ^ 2)) = q11EdgeS003G037082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082E2AtanDown ^ 2) 4 q11EdgeS003G037082E2AtanP4 q11EdgeS003G037082E2AtanP5 q11EdgeS003G037082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_52fd771a6b8b97ce : q11EdgeS003G037082E2AtanP6 = N3.frac (356886713741021445177084041389007155841285451168096574597268508802280607964404786764548992045758773771004736423492431640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G037082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082E2AtanP6_exact : (q11EdgeS003G037082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G037082E2AtanP6 := by
  have hBridge1 : q11EdgeS003G037082E2AtanP6 = N3.frac (356886713741021445177084041389007155841285451168096574597268508802280607964404786764548992045758773771004736423492431640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_52fd771a6b8b97ce
  have hBridge2 : q11EdgeS003G037082E2AtanP5 = N3.frac (1340011884761379298688731518147532572666292445960240682998276194363301951680863469852242374420166015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d6b5c5999578f55d
  have hBridge3 : q11EdgeS003G037082E2AtanDown = N3.frac (16319650925) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16319650925 : Int) * (16319650925 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (266331006313853355625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G037082E2AtanDown * q11EdgeS003G037082E2AtanDown) = N3.frac (266331006313853355625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G037082E2AtanDown ^ 2) = (q11EdgeS003G037082E2AtanDown * q11EdgeS003G037082E2AtanDown) := pow_two q11EdgeS003G037082E2AtanDown
  have hBridge10 : (q11EdgeS003G037082E2AtanDown ^ 2) = N3.frac (266331006313853355625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1340011884761379298688731518147532572666292445960240682998276194363301951680863469852242374420166015625 : Int) * (266331006313853355625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (356886713741021445177084041389007155841285451168096574597268508802280607964404786764548992045758773771004736423492431640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G037082E2AtanP5 * (q11EdgeS003G037082E2AtanDown ^ 2)) = N3.frac (356886713741021445177084041389007155841285451168096574597268508802280607964404786764548992045758773771004736423492431640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (356886713741021445177084041389007155841285451168096574597268508802280607964404786764548992045758773771004736423492431640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (356886713741021445177084041389007155841285451168096574597268508802280607964404786764548992045758773771004736423492431640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G037082E2AtanP5 * (q11EdgeS003G037082E2AtanDown ^ 2)) = q11EdgeS003G037082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G037082E2AtanDown ^ 2) 5 q11EdgeS003G037082E2AtanP5 q11EdgeS003G037082E2AtanP6 q11EdgeS003G037082E2AtanP5_exact hBridge19
def q11EdgeS003G037082E2AtanSeries : QI := ⟨((112020602034710590080704114472361194228732077740358463066702161153788830367481982048687510174949375643468291809631364883619331571653773915929944013238960575 : Rat) / (9009 * 2 ^ 507)), ((112020602038143675133917755728562085050752707108906637776506261575142722384260368627262696264410720974639769024361076274691434117803493394704513185885978177 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS003G037082E2AtanShifted : QI := ⟨((887946643618465578753147212877107132013669379276799271609322074132355126111298855529190903089040278593269464171034733948329963658299798737940918150972531863435245595131339 : Rat) / (4295825958251953125 * 2 ^ 507)), ((177589328724020520255118231006825305817455372350971456564084437564930854959436725660041021324542998021690032311768469504442886521688034358277250523816658551906317145210993 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS003G037082E2AtanPositive : QI := ⟨((887946643618465578753147212877107132013669379276799271609322074132355126111298855529190903089040278593269464171034733948329963658299798737940918150972531863435245595131339 : Rat) / (4295825958251953125 * 2 ^ 507)), ((177589328724020520255118231006825305817455372350971456564084437564930854959436725660041021324542998021690032311768469504442886521688034358277250523816658551906317145210993 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS003G037082E2AtanValue : QI := ⟨((33900978549 : Rat) / 68719476736), ((271207828393 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_6cbc79c83a623d21 : q11EdgeS003G037082E2AtanSeries.lo = N3.frac (112020602034710590080704114472361194228732077740358463066702161153788830367481982048687510174949375643468291809631364883619331571653773915929944013238960575) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G037082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b0ca2581335ff309 : q11EdgeS003G037082E2AtanSeries.hi = N3.frac (112020602038143675133917755728562085050752707108906637776506261575142722384260368627262696264410720974639769024361076274691434117803493394704513185885978177) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G037082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082E2AtanSeries_exact : atser q11EdgeS003G037082E2AtanRatio = q11EdgeS003G037082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G037082E2AtanRatio q11EdgeS003G037082E2AtanDown q11EdgeS003G037082E2AtanUp q11EdgeS003G037082E2AtanH0 q11EdgeS003G037082E2AtanP6 q11EdgeS003G037082E2AtanSeries
    q11EdgeS003G037082E2AtanDown_exact q11EdgeS003G037082E2AtanUp_exact q11EdgeS003G037082E2AtanH0_exact q11EdgeS003G037082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082E2AtanDown = N3.frac (16319650925) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G037082E2AtanUp = N3.frac (32639301851) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G037082E2AtanH0 = N3.frac (1747044725131079862521923307330167897134084456987524869066731316059308894094558070195782145921542399771963486174537078857) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0bb6e130f319c139
  have hBridge7 : q11EdgeS003G037082E2AtanP6 = N3.frac (356886713741021445177084041389007155841285451168096574597268508802280607964404786764548992045758773771004736423492431640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_52fd771a6b8b97ce
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (16319650925 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16319650925 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G037082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (16319650925 : Int) * (1747044725131079862521923307330167897134084456987524869066731316059308894094558070195782145921542399771963486174537078857 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (28511160064501798224654778535249833802869566257504582942925385608853767748370981647736811028786984401865243696214508750415437992725 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G037082E2AtanDown * q11EdgeS003G037082E2AtanH0) = N3.frac (28511160064501798224654778535249833802869566257504582942925385608853767748370981647736811028786984401865243696214508750415437992725) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16319650925 : Int) * (356886713741021445177084041389007155841285451168096574597268508802280607964404786764548992045758773771004736423492431640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (5824266588023870838229036364856848915656853266344469594115644522148509365875860945396499715247384814698843184953029453754425048828125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G037082E2AtanDown * q11EdgeS003G037082E2AtanP6) = N3.frac (5824266588023870838229036364856848915656853266344469594115644522148509365875860945396499715247384814698843184953029453754425048828125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5824266588023870838229036364856848915656853266344469594115644522148509365875860945396499715247384814698843184953029453754425048828125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (5824266588023870838229036364856848915656853266344469594115644522148509365875860945396499715247384814698843184953029453754425048828125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G037082E2AtanDown * q11EdgeS003G037082E2AtanP6) / (13 : Rat)) = N3.frac (5824266588023870838229036364856848915656853266344469594115644522148509365875860945396499715247384814698843184953029453754425048828125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((28511160064501798224654778535249833802869566257504582942925385608853767748370981647736811028786984401865243696214508750415437992725 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (5824266588023870838229036364856848915656853266344469594115644522148509365875860945396499715247384814698843184953029453754425048828125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (112020602034710590080704114472361194228732077740358463066702161153788830367481982048687510174949375643468291809631364883619331571653773915929944013238960575 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G037082E2AtanDown * q11EdgeS003G037082E2AtanH0) - ((q11EdgeS003G037082E2AtanDown * q11EdgeS003G037082E2AtanP6) / (13 : Rat))) = N3.frac (112020602034710590080704114472361194228732077740358463066702161153788830367481982048687510174949375643468291809631364883619331571653773915929944013238960575) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((28511160064501798224654778535249833802869566257504582942925385608853767748370981647736811028786984401865243696214508750415437992725 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (5824266588023870838229036364856848915656853266344469594115644522148509365875860945396499715247384814698843184953029453754425048828125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (112020602034710590088776547963362279210517522142050055663802559780942265224926265356385344156053318913787840414964240236791928225998672738833577130914741825 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G037082E2AtanDown * q11EdgeS003G037082E2AtanH0) + ((q11EdgeS003G037082E2AtanDown * q11EdgeS003G037082E2AtanP6) / (13 : Rat))) = N3.frac (112020602034710590088776547963362279210517522142050055663802559780942265224926265356385344156053318913787840414964240236791928225998672738833577130914741825) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((32639301851 : Int) * 549755813888 - (16319650925 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G037082E2AtanUp - q11EdgeS003G037082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((112020602034710590088776547963362279210517522142050055663802559780942265224926265356385344156053318913787840414964240236791928225998672738833577130914741825 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (112020602038143675133917755728562085050752707108906637776506261575142722384260368627262696264410720974639769024361076274691434117803493394704513185885978177 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G037082E2AtanDown * q11EdgeS003G037082E2AtanH0) + ((q11EdgeS003G037082E2AtanDown * q11EdgeS003G037082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G037082E2AtanUp - q11EdgeS003G037082E2AtanDown)) = N3.frac (112020602038143675133917755728562085050752707108906637776506261575142722384260368627262696264410720974639769024361076274691434117803493394704513185885978177) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G037082E2AtanSeries.lo = N3.frac (112020602034710590080704114472361194228732077740358463066702161153788830367481982048687510174949375643468291809631364883619331571653773915929944013238960575) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6cbc79c83a623d21
  have hBridge52 : q11EdgeS003G037082E2AtanSeries.hi = N3.frac (112020602038143675133917755728562085050752707108906637776506261575142722384260368627262696264410720974639769024361076274691434117803493394704513185885978177) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b0ca2581335ff309
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (112020602034710590080704114472361194228732077740358463066702161153788830367481982048687510174949375643468291809631364883619331571653773915929944013238960575 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (112020602034710590080704114472361194228732077740358463066702161153788830367481982048687510174949375643468291809631364883619331571653773915929944013238960575 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G037082E2AtanDown * q11EdgeS003G037082E2AtanH0) - ((q11EdgeS003G037082E2AtanDown * q11EdgeS003G037082E2AtanP6) / (13 : Rat))) = q11EdgeS003G037082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (112020602038143675133917755728562085050752707108906637776506261575142722384260368627262696264410720974639769024361076274691434117803493394704513185885978177 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (112020602038143675133917755728562085050752707108906637776506261575142722384260368627262696264410720974639769024361076274691434117803493394704513185885978177 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G037082E2AtanDown * q11EdgeS003G037082E2AtanH0) + ((q11EdgeS003G037082E2AtanDown * q11EdgeS003G037082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G037082E2AtanUp - q11EdgeS003G037082E2AtanDown)) = q11EdgeS003G037082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_71a7b2a7863c556c : q11EdgeS003G037082E2AtanShifted.lo = N3.frac (887946643618465578753147212877107132013669379276799271609322074132355126111298855529190903089040278593269464171034733948329963658299798737940918150972531863435245595131339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G037082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_db98688d57999985 : q11EdgeS003G037082E2AtanShifted.hi = N3.frac (177589328724020520255118231006825305817455372350971456564084437564930854959436725660041021324542998021690032311768469504442886521688034358277250523816658551906317145210993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G037082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082E2AtanShifted_exact : atanS q11EdgeS003G037082E2AtanReduced = q11EdgeS003G037082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G037082E2AtanReduced q11EdgeS003G037082E2AtanRatio q11EdgeS003G037082E2AtanIndex q11EdgeS003G037082E2AtanSeries q11EdgeS003G037082E2AtanShifted
    q11EdgeS003G037082E2AtanIndex_exact q11EdgeS003G037082E2AtanRatio_exact q11EdgeS003G037082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G037082E2AtanSeries.lo = N3.frac (112020602034710590080704114472361194228732077740358463066702161153788830367481982048687510174949375643468291809631364883619331571653773915929944013238960575) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6cbc79c83a623d21
  have hBridge9 : q11EdgeS003G037082E2AtanSeries.hi = N3.frac (112020602038143675133917755728562085050752707108906637776506261575142722384260368627262696264410720974639769024361076274691434117803493394704513185885978177) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b0ca2581335ff309
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (112020602034710590080704114472361194228732077740358463066702161153788830367481982048687510174949375643468291809631364883619331571653773915929944013238960575 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (887946643618465578753147212877107132013669379276799271609322074132355126111298855529190903089040278593269464171034733948329963658299798737940918150972531863435245595131339 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS003G037082E2AtanSeries.lo) = N3.frac (887946643618465578753147212877107132013669379276799271609322074132355126111298855529190903089040278593269464171034733948329963658299798737940918150972531863435245595131339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (112020602038143675133917755728562085050752707108906637776506261575142722384260368627262696264410720974639769024361076274691434117803493394704513185885978177 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (177589328724020520255118231006825305817455372350971456564084437564930854959436725660041021324542998021690032311768469504442886521688034358277250523816658551906317145210993 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS003G037082E2AtanSeries.hi) = N3.frac (177589328724020520255118231006825305817455372350971456564084437564930854959436725660041021324542998021690032311768469504442886521688034358277250523816658551906317145210993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G037082E2AtanShifted.lo = N3.frac (887946643618465578753147212877107132013669379276799271609322074132355126111298855529190903089040278593269464171034733948329963658299798737940918150972531863435245595131339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_71a7b2a7863c556c
  have hBridge21 : q11EdgeS003G037082E2AtanShifted.hi = N3.frac (177589328724020520255118231006825305817455372350971456564084437564930854959436725660041021324542998021690032311768469504442886521688034358277250523816658551906317145210993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_db98688d57999985
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (887946643618465578753147212877107132013669379276799271609322074132355126111298855529190903089040278593269464171034733948329963658299798737940918150972531863435245595131339 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (887946643618465578753147212877107132013669379276799271609322074132355126111298855529190903089040278593269464171034733948329963658299798737940918150972531863435245595131339 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS003G037082E2AtanSeries.lo) = q11EdgeS003G037082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (177589328724020520255118231006825305817455372350971456564084437564930854959436725660041021324542998021690032311768469504442886521688034358277250523816658551906317145210993 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (177589328724020520255118231006825305817455372350971456564084437564930854959436725660041021324542998021690032311768469504442886521688034358277250523816658551906317145210993 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS003G037082E2AtanSeries.hi) = q11EdgeS003G037082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G037082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b23997898d262292 : q11EdgeS003G037082E2AtanPositive.lo = N3.frac (887946643618465578753147212877107132013669379276799271609322074132355126111298855529190903089040278593269464171034733948329963658299798737940918150972531863435245595131339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G037082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_85539503d86393c5 : q11EdgeS003G037082E2AtanPositive.hi = N3.frac (177589328724020520255118231006825305817455372350971456564084437564930854959436725660041021324542998021690032311768469504442886521688034358277250523816658551906317145210993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G037082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G037082E2AtanPositive_exact : atanP q11EdgeS003G037082E2AtanMagnitude = q11EdgeS003G037082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G037082E2AtanMagnitude q11EdgeS003G037082E2AtanReduced q11EdgeS003G037082E2AtanShifted q11EdgeS003G037082E2AtanPositive
    q11EdgeS003G037082E2AtanReduced_exact q11EdgeS003G037082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082E2AtanMagnitude = N3.frac (1442080824358279492001) (2682114490150000000000) := rfl
  have hInt5 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (1442080824358279492001 : Int) * 1 ≤ (1 : Int) * 2682114490150000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1240033665791720507999 rfl
  have hBridge8 : q11EdgeS003G037082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G037082E2AtanShifted.lo = N3.frac (887946643618465578753147212877107132013669379276799271609322074132355126111298855529190903089040278593269464171034733948329963658299798737940918150972531863435245595131339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_71a7b2a7863c556c
  have hBridge10 : q11EdgeS003G037082E2AtanShifted.hi = N3.frac (177589328724020520255118231006825305817455372350971456564084437564930854959436725660041021324542998021690032311768469504442886521688034358277250523816658551906317145210993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_db98688d57999985
  have hBridge11 : q11EdgeS003G037082E2AtanPositive.lo = N3.frac (887946643618465578753147212877107132013669379276799271609322074132355126111298855529190903089040278593269464171034733948329963658299798737940918150972531863435245595131339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b23997898d262292
  have hBridge12 : q11EdgeS003G037082E2AtanPositive.hi = N3.frac (177589328724020520255118231006825305817455372350971456564084437564930854959436725660041021324542998021690032311768469504442886521688034358277250523816658551906317145210993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_85539503d86393c5
  have hInt13 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (887946643618465578753147212877107132013669379276799271609322074132355126111298855529190903089040278593269464171034733948329963658299798737940918150972531863435245595131339 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (887946643618465578753147212877107132013669379276799271609322074132355126111298855529190903089040278593269464171034733948329963658299798737940918150972531863435245595131339 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS003G037082E2AtanShifted.lo = q11EdgeS003G037082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (177589328724020520255118231006825305817455372350971456564084437564930854959436725660041021324542998021690032311768469504442886521688034358277250523816658551906317145210993 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (177589328724020520255118231006825305817455372350971456564084437564930854959436725660041021324542998021690032311768469504442886521688034358277250523816658551906317145210993 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS003G037082E2AtanShifted.hi = q11EdgeS003G037082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS003G037082E2AtanValue_exact : atanI q11EdgeS003G037082E2AtanArgument = q11EdgeS003G037082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G037082E2AtanArgument q11EdgeS003G037082E2AtanMagnitude q11EdgeS003G037082E2AtanPositive q11EdgeS003G037082E2AtanValue
    q11EdgeS003G037082E2AtanMagnitude_exact q11EdgeS003G037082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082E2AtanArgument = N3.frac (1442080824358279492001) (2682114490150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2682114490150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682114490149999999999 rfl
  have hInt7 : (0 : Int) * 2682114490150000000000 ≤ (1442080824358279492001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1442080824358279492001 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G037082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G037082E2AtanPositive.lo = N3.frac (887946643618465578753147212877107132013669379276799271609322074132355126111298855529190903089040278593269464171034733948329963658299798737940918150972531863435245595131339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b23997898d262292
  have hBridge10 : q11EdgeS003G037082E2AtanPositive.hi = N3.frac (177589328724020520255118231006825305817455372350971456564084437564930854959436725660041021324542998021690032311768469504442886521688034358277250523816658551906317145210993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_85539503d86393c5
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (542415656784 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (887946643618465578753147212877107132013669379276799271609322074132355126111298855529190903089040278593269464171034733948329963658299798737940918150972531863435245595131339 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1130274451340205730931225024787648344748682046190562405281565597730610193496217511543705222967527859234029057772691523825730180235226399937467606350929419473192404400472064 rfl
  have hInt13 : (887946643618465578753147212877107132013669379276799271609322074132355126111298855529190903089040278593269464171034733948329963658299798737940918150972531863435245595131339 : Int) * 1099511627776 < ((542415656784 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 669650840806787805869850779577576311154621676514636000996203685422348142185527670642780388712408087529419314865564621176835631790034922451291958166446580526807595599527935 rfl
  have hBridge14 : (rdn q11EdgeS003G037082E2AtanPositive.lo) = N3.frac (542415656784) 1099511627776 := root129_rdn_cert (542415656784 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((542415656786 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (177589328724020520255118231006825305817455372350971456564084437564930854959436725660041021324542998021690032311768469504442886521688034358277250523816658551906317145210993 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 226054891510304905780987016246135527357668086711861432904459776426773936408836273416814580046226366422760204336428135511467145579906444722785983632473752188236276399341567 rfl
  have hInt17 : (177589328724020520255118231006825305817455372350971456564084437564930854959436725660041021324542998021690032311768469504442886521688034358277250523816658551906317145210993 : Int) * 1099511627776 ≤ (542415656786 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 133930166919093801579228144626909403822992657829178248351094080203817730727512763020482542289760822929929470191223093489046016825145819754965929271001447811763723600658432 rfl
  have hBridge18 : (rup q11EdgeS003G037082E2AtanPositive.hi) = N3.frac (542415656786) 1099511627776 := root129_rup_cert (542415656786 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G037082E2AtanValue.lo = N3.frac (33900978549) (68719476736) := rfl
  have hBridge20 : q11EdgeS003G037082E2AtanValue.hi = N3.frac (271207828393) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (542415656784 : Int) * 68719476736 = (33900978549 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G037082E2AtanPositive.lo) = q11EdgeS003G037082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (542415656786 : Int) * 549755813888 = (271207828393 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G037082E2AtanPositive.hi) = q11EdgeS003G037082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G037082E2 : EV := ⟨⟨((-47479805961 : Rat) / 274877906944), ((-94959611665 : Rat) / 549755813888)⟩, ⟨((-1207890354671 : Rat) / 2199023255552), ((-150986293865 : Rat) / 274877906944)⟩, ⟨((33900978549 : Rat) / 68719476736), ((271207828393 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G037082E2AtU_exact : edge q11EdgeS003G037082E2U q11EdgeS003G037082Y = q11EdgeS003G037082E2 := by
  refine q11Edge082_exact q11EdgeS003G037082E2U q11EdgeS003G037082Y q11EdgeS003G037082E2LogArgument q11EdgeS003G037082E2AtanArgument q11EdgeS003G037082E2LogValue q11EdgeS003G037082E2AtanValue q11EdgeS003G037082E2
    q11EdgeS003G037082E2LogArgument_exact q11EdgeS003G037082E2AtanArgument_exact q11EdgeS003G037082E2LogValue_exact q11EdgeS003G037082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G037082E2U = N3.frac (1442080824358279492001) (5274355490485406245000) := rfl
  have hBridge5 : q11EdgeS003G037082Y = N3.frac (536422898030000000) (1054871098097081249) := rfl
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
  have hInt17 : 0 < (5274355490485406245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5274355490485406244999 rfl
  have hInt18 : (0 : Int) * 5274355490485406245000 ≤ (1442080824358279492001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1442080824358279492001 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G037082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1054871098097081249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1054871098097081248 rfl
  have hInt22 : (0 : Int) * 1054871098097081249 ≤ (536422898030000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 536422898030000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G037082E2LogValue.lo = N3.frac (-1207890354671) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G037082E2LogValue.hi = N3.frac (-150986293865) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1207890354671 : Int) * (2199023255552 : Int) = (-1207890354671 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082E2LogValue.lo) = N3.frac (-1207890354671) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-150986293865 : Int) * (274877906944 : Int) = (-150986293865 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082E2LogValue.hi) = N3.frac (-150986293865) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G037082E2AtanValue.lo = N3.frac (33900978549) (68719476736) := rfl
  have hBridge37 : q11EdgeS003G037082E2AtanValue.hi = N3.frac (271207828393) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1207890354671 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3406913610223 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082E2LogValue.lo) - (1 : Rat)) = N3.frac (-3406913610223) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11598430381625783801625171722240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1442080824358279492001 : Int) * (-3406913610223 : Int) * (11598430381625783801625171722240000 : Int) = (-4913044787547825941313989360326223 : Int) * 5274355490485406245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082E2LogValue.lo) - (1 : Rat))) = N3.frac (-4913044787547825941313989360326223) (11598430381625783801625171722240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (566329608477821474688729088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (536422898030000000 : Int) * (33900978549 : Int) * (566329608477821474688729088 : Int) = (142072352807089409050546875 : Int) * 1054871098097081249 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS003G037082Y * q11EdgeS003G037082E2AtanValue.lo) = N3.frac (142072352807089409050546875) (566329608477821474688729088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11598430381625783801625171722240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (566329608477821474688729088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11598430381625783801625171722240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4913044787547825941313989360326223 : Int) * 566329608477821474688729088 + (142072352807089409050546875 : Int) * 11598430381625783801625171722240000) * (11598430381625783801625171722240000 : Int) = (-2003403002058634843958789360326223 : Int) * 11598430381625783801625171722240000 * 566329608477821474688729088 := rfl
  have hBridge57 : ((q11EdgeS003G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082E2AtanValue.lo)) = N3.frac (-2003403002058634843958789360326223) (11598430381625783801625171722240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-150986293865 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-425864200809 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082E2LogValue.hi) - (1 : Rat)) = N3.frac (-425864200809) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5274355490485406245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1449803797703222975203146465280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1442080824358279492001 : Int) * (-425864200809 : Int) * (1449803797703222975203146465280000 : Int) = (-614130597767322596143260373228809 : Int) * 5274355490485406245000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS003G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082E2LogValue.hi) - (1 : Rat))) = N3.frac (-614130597767322596143260373228809) (1449803797703222975203146465280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1054871098097081249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4530636867822571797509832704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (536422898030000000 : Int) * (271207828393 : Int) * (4530636867822571797509832704 : Int) = (1136578822460906076295234375 : Int) * 1054871098097081249 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G037082Y * q11EdgeS003G037082E2AtanValue.hi) = N3.frac (1136578822460906076295234375) (4530636867822571797509832704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1449803797703222975203146465280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4530636867822571797509832704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1449803797703222975203146465280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-614130597767322596143260373228809 : Int) * 4530636867822571797509832704 + (1136578822460906076295234375 : Int) * 1449803797703222975203146465280000) * (1449803797703222975203146465280000 : Int) = (-250425374579832651728785373228809 : Int) * 1449803797703222975203146465280000 * 4530636867822571797509832704 := rfl
  have hBridge77 : ((q11EdgeS003G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082E2AtanValue.hi)) = N3.frac (-250425374579832651728785373228809) (1449803797703222975203146465280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11598430381625783801625171722240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-189919223844 : Int) * 11598430381625783801625171722240000 ≤ (-2003403002058634843958789360326223 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2222902185280029866442307982589952 rfl
  have hInt80 : (-2003403002058634843958789360326223 : Int) * 1099511627776 < ((-189919223844 : Int)+1) * 11598430381625783801625171722240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9375528196345753935182863739650047 rfl
  have hBridge81 : (rdn ((q11EdgeS003G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082E2AtanValue.lo))) = N3.frac (-189919223844) 1099511627776 := root129_rdn_cert (-189919223844 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1449803797703222975203146465280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-189919223330 : Int)-1) * 1449803797703222975203146465280000 < (-250425374579832651728785373228809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1444018122105342439268080959881215 rfl
  have hInt84 : (-250425374579832651728785373228809 : Int) * 1099511627776 ≤ (-189919223330 : Int) * 1449803797703222975203146465280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5785675597880535935065505398784 rfl
  have hBridge85 : (rup ((q11EdgeS003G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082E2AtanValue.hi))) = N3.frac (-189919223330) 1099511627776 := root129_rup_cert (-189919223330 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G037082E2.g.lo = N3.frac (-47479805961) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-189919223844 : Int) * 274877906944 = (-47479805961 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082E2AtanValue.lo))) = q11EdgeS003G037082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G037082E2.g.hi = N3.frac (-94959611665) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-189919223330 : Int) * 549755813888 = (-94959611665 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G037082Y * q11EdgeS003G037082E2AtanValue.hi))) = q11EdgeS003G037082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G037082E2.l.lo = N3.frac (-1207890354671) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1207890354671 : Int) * 2199023255552 = (-1207890354671 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082E2LogValue.lo) = q11EdgeS003G037082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G037082E2.l.hi = N3.frac (-150986293865) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-150986293865 : Int) * 274877906944 = (-150986293865 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G037082E2LogValue.hi) = q11EdgeS003G037082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G037082E2.a.lo = N3.frac (33900978549) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (33900978549 : Int) * 68719476736 = (33900978549 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS003G037082E2AtanValue.lo = q11EdgeS003G037082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G037082E2.a.hi = N3.frac (271207828393) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (271207828393 : Int) * 549755813888 = (271207828393 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G037082E2AtanValue.hi = q11EdgeS003G037082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G037082E2_exact : edge (q11EdgeS003G037082X - 2) q11EdgeS003G037082Y = q11EdgeS003G037082E2 := by
  rw [q11EdgeS003G037082E2U_exact]
  exact q11EdgeS003G037082E2AtU_exact

end Li2Lean.P0.Q11Data
end
