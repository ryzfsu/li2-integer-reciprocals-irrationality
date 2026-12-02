/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G008.Coordinates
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
def q11EdgeS003G008082E2U : Rat := ((7697611597062689 : Rat) / 20200162032805000)
def q11EdgeS003G008082E2LogArgument : Rat := ((80246618623888011555812595910721 : Rat) / 408046546151576629896168025000000)
def q11EdgeS003G008082E2AtanArgument : Rat := ((7697611597062689 : Rat) / 4581854900000000)
theorem q11EdgeS003G008082E2U_exact : q11EdgeS003G008082X - 2 = q11EdgeS003G008082E2U := by
  have hBridge1 : q11EdgeS003G008082X = N3.frac (48097935662672689) (20200162032805000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((48097935662672689 : Int) * 1 - (2 : Int) * 20200162032805000) * (20200162032805000 : Int) = (7697611597062689 : Int) * 20200162032805000 * 1 := rfl
  have hBridge7 : (q11EdgeS003G008082X - (2 : Rat)) = N3.frac (7697611597062689) (20200162032805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G008082E2U = N3.frac (7697611597062689) (20200162032805000) := rfl
  have hInt9 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7697611597062689 : Int) * 20200162032805000 = (7697611597062689 : Int) * 20200162032805000 := rfl
  have hBridge12 : (q11EdgeS003G008082X - (2 : Rat)) = q11EdgeS003G008082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G008082E2LogArgument_exact : q11EdgeS003G008082E2U ^ 2 + q11EdgeS003G008082Y ^ 2 = q11EdgeS003G008082E2LogArgument := by
  have hBridge1 : q11EdgeS003G008082E2U = N3.frac (7697611597062689) (20200162032805000) := rfl
  have hInt2 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7697611597062689 : Int) * (7697611597062689 : Int) * (408046546151576629896168025000000 : Int) = (59253224299234001555812595910721 : Int) * 20200162032805000 * 20200162032805000 := rfl
  have hBridge6 : (q11EdgeS003G008082E2U * q11EdgeS003G008082E2U) = N3.frac (59253224299234001555812595910721) (408046546151576629896168025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082E2U ^ 2) = (q11EdgeS003G008082E2U * q11EdgeS003G008082E2U) := pow_two q11EdgeS003G008082E2U
  have hBridge8 : (q11EdgeS003G008082E2U ^ 2) = N3.frac (59253224299234001555812595910721) (408046546151576629896168025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082Y = N3.frac (916370980000) (4040032406561) := rfl
  have hInt10 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16321861846063065195846721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (916370980000 : Int) * (916370980000 : Int) * (16321861846063065195846721 : Int) = (839735772986160400000000 : Int) * 4040032406561 * 4040032406561 := rfl
  have hBridge14 : (q11EdgeS003G008082Y * q11EdgeS003G008082Y) = N3.frac (839735772986160400000000) (16321861846063065195846721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G008082Y ^ 2) = (q11EdgeS003G008082Y * q11EdgeS003G008082Y) := pow_two q11EdgeS003G008082Y
  have hBridge16 : (q11EdgeS003G008082Y ^ 2) = N3.frac (839735772986160400000000) (16321861846063065195846721) := hBridge15.trans hBridge14
  have hInt17 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16321861846063065195846721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((59253224299234001555812595910721 : Int) * 16321861846063065195846721 + (839735772986160400000000 : Int) * 408046546151576629896168025000000) * (408046546151576629896168025000000 : Int) = (80246618623888011555812595910721 : Int) * 408046546151576629896168025000000 * 16321861846063065195846721 := rfl
  have hBridge21 : ((q11EdgeS003G008082E2U ^ 2) + (q11EdgeS003G008082Y ^ 2)) = N3.frac (80246618623888011555812595910721) (408046546151576629896168025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G008082E2LogArgument = N3.frac (80246618623888011555812595910721) (408046546151576629896168025000000) := rfl
  have hInt23 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (80246618623888011555812595910721 : Int) * 408046546151576629896168025000000 = (80246618623888011555812595910721 : Int) * 408046546151576629896168025000000 := rfl
  have hBridge26 : ((q11EdgeS003G008082E2U ^ 2) + (q11EdgeS003G008082Y ^ 2)) = q11EdgeS003G008082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G008082E2AtanArgument_exact : q11EdgeS003G008082E2U / q11EdgeS003G008082Y = q11EdgeS003G008082E2AtanArgument := by
  have hBridge1 : q11EdgeS003G008082E2U = N3.frac (7697611597062689) (20200162032805000) := rfl
  have hBridge2 : q11EdgeS003G008082Y = N3.frac (916370980000) (4040032406561) := rfl
  have hInt3 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916370980000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7697611597062689 : Int) * 4040032406561 * (4581854900000000 : Int) = (7697611597062689 : Int) * 20200162032805000 * (916370980000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G008082E2U / q11EdgeS003G008082Y) = N3.frac (7697611597062689) (4581854900000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G008082E2AtanArgument = N3.frac (7697611597062689) (4581854900000000) := rfl
  have hInt10 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7697611597062689 : Int) * 4581854900000000 = (7697611597062689 : Int) * 4581854900000000 := rfl
  have hBridge13 : (q11EdgeS003G008082E2U / q11EdgeS003G008082Y) = q11EdgeS003G008082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G008082E2LogK : Int := -2
def q11EdgeS003G008082E2LogDown : Rat := ((216230454831 : Rat) / 274877906944)
def q11EdgeS003G008082E2LogUp : Rat := ((864921819325 : Rat) / 1099511627776)
def q11EdgeS003G008082E2LogY : Rat := ((-58647452113 : Rat) / 491108361775)
theorem q11EdgeS003G008082E2LogK_exact : logRed q11EdgeS003G008082E2LogArgument = q11EdgeS003G008082E2LogK := by
  have hBridge1 : q11EdgeS003G008082E2LogArgument = N3.frac (80246618623888011555812595910721) (408046546151576629896168025000000) := rfl
  have hInt2 : (408046546151576629896168025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11010862027001147661511379119681 : Int) * 80246618623888011555812595910721 + (-2165401114491451654606154973658 : Int) * 408046546151576629896168025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G008082E2LogArgument.num = (80246618623888011555812595910721 : Int) ∧ q11EdgeS003G008082E2LogArgument.den = (408046546151576629896168025000000 : Nat) := N3.canonical hInt2 (11010862027001147661511379119681) (-2165401114491451654606154973658) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 105 ≤ 80246618623888011555812595910721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (80246618623888011555812595910721 : Nat) < 2 ^ (105 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 80246618623888011555812595910721 = 105 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 108 ≤ 408046546151576629896168025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (408046546151576629896168025000000 : Nat) < 2 ^ (108 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 408046546151576629896168025000000 = 108 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51005818268947078737021003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80246618623888011555812595910721 : Int) * 8 * (51005818268947078737021003125000 : Int) = (80246618623888011555812595910721 : Int) * 408046546151576629896168025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G008082E2LogArgument / pow2z (-3 : Int)) = N3.frac (80246618623888011555812595910721) (51005818268947078737021003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt41 : 0 < (51005818268947078737021003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51005818268947078737021003124999 rfl
  have hInt42 : (4 : Int) * 51005818268947078737021003125000 < (80246618623888011555812595910721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36716582795875719719353775232162 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G008082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (105 : Int) - 108 = -3 := rfl
  have he : (Nat.log2 q11EdgeS003G008082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G008082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 80246618623888011555812595910721 : Int) - (Nat.log2 408046546151576629896168025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS003G008082E2LogArgument (-3) he hBridge43
theorem q11EdgeS003G008082E2LogDown_exact : rdn (q11EdgeS003G008082E2LogArgument / pow2z q11EdgeS003G008082E2LogK) = q11EdgeS003G008082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS003G008082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G008082E2LogK]
  have hBridge9 : pow2z q11EdgeS003G008082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G008082E2LogArgument = N3.frac (80246618623888011555812595910721) (408046546151576629896168025000000) := rfl
  have hInt11 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (102011636537894157474042006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (80246618623888011555812595910721 : Int) * 4 * (102011636537894157474042006250000 : Int) = (80246618623888011555812595910721 : Int) * 408046546151576629896168025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS003G008082E2LogArgument / pow2z q11EdgeS003G008082E2LogK) = N3.frac (80246618623888011555812595910721) (102011636537894157474042006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (102011636537894157474042006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (864921819324 : Int) * 102011636537894157474042006250000 ≤ (80246618623888011555812595910721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96937353464841254451989104786496 rfl
  have hInt19 : (80246618623888011555812595910721 : Int) * 1099511627776 < ((864921819324 : Int)+1) * 102011636537894157474042006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5074283073052903022052901463503 rfl
  have hBridge20 : (rdn (q11EdgeS003G008082E2LogArgument / pow2z q11EdgeS003G008082E2LogK)) = N3.frac (864921819324) 1099511627776 := root129_rdn_cert (864921819324 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS003G008082E2LogDown = N3.frac (216230454831) (274877906944) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (864921819324 : Int) * 274877906944 = (216230454831 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS003G008082E2LogArgument / pow2z q11EdgeS003G008082E2LogK)) = q11EdgeS003G008082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS003G008082E2LogUp_exact : rup (q11EdgeS003G008082E2LogArgument / pow2z q11EdgeS003G008082E2LogK) = q11EdgeS003G008082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS003G008082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G008082E2LogK]
  have hBridge16 : pow2z q11EdgeS003G008082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS003G008082E2LogArgument = N3.frac (80246618623888011555812595910721) (408046546151576629896168025000000) := rfl
  have hInt18 : (408046546151576629896168025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (102011636537894157474042006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80246618623888011555812595910721 : Int) * 4 * (102011636537894157474042006250000 : Int) = (80246618623888011555812595910721 : Int) * 408046546151576629896168025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G008082E2LogArgument / pow2z q11EdgeS003G008082E2LogK) = N3.frac (80246618623888011555812595910721) (102011636537894157474042006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (102011636537894157474042006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((864921819325 : Int)-1) * 102011636537894157474042006250000 < (80246618623888011555812595910721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96937353464841254451989104786495 rfl
  have hInt26 : (80246618623888011555812595910721 : Int) * 1099511627776 ≤ (864921819325 : Int) * 102011636537894157474042006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5074283073052903022052901463504 rfl
  have hBridge27 : (rup (q11EdgeS003G008082E2LogArgument / pow2z q11EdgeS003G008082E2LogK)) = N3.frac (864921819325) 1099511627776 := root129_rup_cert (864921819325 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS003G008082E2LogUp = N3.frac (864921819325) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (864921819325 : Int) * 1099511627776 = (864921819325 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS003G008082E2LogArgument / pow2z q11EdgeS003G008082E2LogK)) = q11EdgeS003G008082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS003G008082E2LogY_exact : logCoordinate q11EdgeS003G008082E2LogDown = q11EdgeS003G008082E2LogY := by
  have hBridge1 : q11EdgeS003G008082E2LogDown = N3.frac (216230454831) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((216230454831 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-58647452113 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G008082E2LogDown - (1 : Rat)) = N3.frac (-58647452113) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((216230454831 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (491108361775 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G008082E2LogDown + (1 : Rat)) = N3.frac (491108361775) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (491108361775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (491108361775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-58647452113 : Int) * 274877906944 * (491108361775 : Int) = (-58647452113 : Int) * 274877906944 * (491108361775 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G008082E2LogDown - (1 : Rat)) / (q11EdgeS003G008082E2LogDown + (1 : Rat))) = N3.frac (-58647452113) (491108361775) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G008082E2LogDown = ((q11EdgeS003G008082E2LogDown - (1 : Rat)) / (q11EdgeS003G008082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G008082E2LogDown = N3.frac (-58647452113) (491108361775) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G008082E2LogY = N3.frac (-58647452113) (491108361775) := rfl
  have hInt23 : (491108361775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (491108361775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-58647452113 : Int) * 491108361775 = (-58647452113 : Int) * 491108361775 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G008082E2LogDown = q11EdgeS003G008082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G008082E2LogH0 : Rat := ((568308108370431379529058794946002565277216265378874618151208826539530392351667535730881585063866037667754141349834063612 : Rat) / 565596249524399012081793551349118345870059836948121680026069740800750632418588628914001678368017554514340686798095703125)
def q11EdgeS003G008082E2LogH1 : Rat := ((788440240680396106912225015374945220635722562190557407570335456017639600433582507757945818993223 : Rat) / 2345048686522569269969120741865449134254155988153091018681673826263958285786265956111602783203125)
def q11EdgeS003G008082E2LogH2 : Rat := ((1964616581078838598598157884694645616300924633821901043058377138456832992 : Rat) / 9722931060425989341058087858644214597687257626623496388455935657470703125)
def q11EdgeS003G008082E2LogH3 : Rat := ((5823588116825880819374243913391253368498023501743 : Rat) / 40312761500052815211984397107924984167038958203125)
def q11EdgeS003G008082E2LogH4 : Rat := ((2684017365812686746139796 : Rat) / 23877554877527103833911875)
def q11EdgeS003G008082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G008082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G008082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G008082E2LogP1 : Rat := ((3439523639346628164769 : Rat) / 241187423005324281150625)
def q11EdgeS003G008082E2LogP2 : Rat := ((11830322865624273854452476033393125012823361 : Rat) / 58171373015949228300121785148520900673937890625)
def q11EdgeS003G008082E2LogP3 : Rat := ((40690675157417633518135015762603738448471143974027430214600368609 : Rat) / 14030203550398253017399838179861781526244238999456704745246660400390625)
def q11EdgeS003G008082E2LogP4 : Rat := ((139956539104912530734091336392783331976637903947411784367111912305721193750688587336321 : Rat) / 3383908638560706017271458501970345071073818164723075063032718364017255823645405420074462890625)
def q11EdgeS003G008082E2LogP5 : Rat := ((481383824732487428784577787188708647615483773269449115025986324036718607172162673319581179550541122406274849 : Rat) / 816156204219911994346022440619218392308888653604793189070807706783189945769969161492065913950963282127475738525390625)
def q11EdgeS003G008082E2LogP6 : Rat := ((1655731044766484554291388407481836529980922538983181615955998506492096374604748780209094656921080891057291246607207947118672594881 : Rat) / 196846611665607744297201448266912687169716037196170262050969810662298285971438333031614275490692325530087007893553587935152113437652587890625)
theorem q11EdgeS003G008082E2LogH6_exact : hsum (q11EdgeS003G008082E2LogY ^ 2) 6 0 = q11EdgeS003G008082E2LogH6 := by
  have hBridge1 : q11EdgeS003G008082E2LogY = N3.frac (-58647452113) (491108361775) := rfl
  have hInt2 : (491108361775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491108361775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241187423005324281150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58647452113 : Int) * (-58647452113 : Int) * (241187423005324281150625 : Int) = (3439523639346628164769 : Int) * 491108361775 * 491108361775 := rfl
  have hBridge6 : (q11EdgeS003G008082E2LogY * q11EdgeS003G008082E2LogY) = N3.frac (3439523639346628164769) (241187423005324281150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082E2LogY ^ 2) = (q11EdgeS003G008082E2LogY * q11EdgeS003G008082E2LogY) := pow_two q11EdgeS003G008082E2LogY
  have hBridge8 : (q11EdgeS003G008082E2LogY ^ 2) = N3.frac (3439523639346628164769) (241187423005324281150625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G008082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G008082E2LogH5_exact : hsum (q11EdgeS003G008082E2LogY ^ 2) 5 1 = q11EdgeS003G008082E2LogH5 := by
  have hBridge1 : q11EdgeS003G008082E2LogY = N3.frac (-58647452113) (491108361775) := rfl
  have hInt2 : (491108361775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491108361775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241187423005324281150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58647452113 : Int) * (-58647452113 : Int) * (241187423005324281150625 : Int) = (3439523639346628164769 : Int) * 491108361775 * 491108361775 := rfl
  have hBridge6 : (q11EdgeS003G008082E2LogY * q11EdgeS003G008082E2LogY) = N3.frac (3439523639346628164769) (241187423005324281150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082E2LogY ^ 2) = (q11EdgeS003G008082E2LogY * q11EdgeS003G008082E2LogY) := pow_two q11EdgeS003G008082E2LogY
  have hBridge8 : (q11EdgeS003G008082E2LogY ^ 2) = N3.frac (3439523639346628164769) (241187423005324281150625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (241187423005324281150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3439523639346628164769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 241187423005324281150625 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G008082E2LogY ^ 2) * q11EdgeS003G008082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G008082E2LogY ^ 2) * q11EdgeS003G008082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G008082E2LogY ^ 2) * q11EdgeS003G008082E2LogH6)) = q11EdgeS003G008082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082E2LogY ^ 2) 5 0 q11EdgeS003G008082E2LogH6 q11EdgeS003G008082E2LogH5 q11EdgeS003G008082E2LogH6_exact hBridge32
theorem q11EdgeS003G008082E2LogH4_exact : hsum (q11EdgeS003G008082E2LogY ^ 2) 4 2 = q11EdgeS003G008082E2LogH4 := by
  have hBridge1 : q11EdgeS003G008082E2LogY = N3.frac (-58647452113) (491108361775) := rfl
  have hInt2 : (491108361775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491108361775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241187423005324281150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58647452113 : Int) * (-58647452113 : Int) * (241187423005324281150625 : Int) = (3439523639346628164769 : Int) * 491108361775 * 491108361775 := rfl
  have hBridge6 : (q11EdgeS003G008082E2LogY * q11EdgeS003G008082E2LogY) = N3.frac (3439523639346628164769) (241187423005324281150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082E2LogY ^ 2) = (q11EdgeS003G008082E2LogY * q11EdgeS003G008082E2LogY) := pow_two q11EdgeS003G008082E2LogY
  have hBridge8 : (q11EdgeS003G008082E2LogY ^ 2) = N3.frac (3439523639346628164769) (241187423005324281150625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082E2LogH4 = N3.frac (2684017365812686746139796) (23877554877527103833911875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (241187423005324281150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2653061653058567092656875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3439523639346628164769 : Int) * (1 : Int) * (2653061653058567092656875 : Int) = (3439523639346628164769 : Int) * 241187423005324281150625 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G008082E2LogY ^ 2) * q11EdgeS003G008082E2LogH5) = N3.frac (3439523639346628164769) (2653061653058567092656875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2653061653058567092656875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23877554877527103833911875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2653061653058567092656875 + (3439523639346628164769 : Int) * 9) * (23877554877527103833911875 : Int) = (2684017365812686746139796 : Int) * 9 * 2653061653058567092656875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G008082E2LogY ^ 2) * q11EdgeS003G008082E2LogH5)) = N3.frac (2684017365812686746139796) (23877554877527103833911875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23877554877527103833911875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23877554877527103833911875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2684017365812686746139796 : Int) * 23877554877527103833911875 = (2684017365812686746139796 : Int) * 23877554877527103833911875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G008082E2LogY ^ 2) * q11EdgeS003G008082E2LogH5)) = q11EdgeS003G008082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082E2LogY ^ 2) 4 1 q11EdgeS003G008082E2LogH5 q11EdgeS003G008082E2LogH4 q11EdgeS003G008082E2LogH5_exact hBridge32
theorem q11EdgeS003G008082E2LogH3_exact : hsum (q11EdgeS003G008082E2LogY ^ 2) 3 3 = q11EdgeS003G008082E2LogH3 := by
  have hBridge1 : q11EdgeS003G008082E2LogY = N3.frac (-58647452113) (491108361775) := rfl
  have hInt2 : (491108361775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491108361775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241187423005324281150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58647452113 : Int) * (-58647452113 : Int) * (241187423005324281150625 : Int) = (3439523639346628164769 : Int) * 491108361775 * 491108361775 := rfl
  have hBridge6 : (q11EdgeS003G008082E2LogY * q11EdgeS003G008082E2LogY) = N3.frac (3439523639346628164769) (241187423005324281150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082E2LogY ^ 2) = (q11EdgeS003G008082E2LogY * q11EdgeS003G008082E2LogY) := pow_two q11EdgeS003G008082E2LogY
  have hBridge8 : (q11EdgeS003G008082E2LogY ^ 2) = N3.frac (3439523639346628164769) (241187423005324281150625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082E2LogH3 = N3.frac (5823588116825880819374243913391253368498023501743) (40312761500052815211984397107924984167038958203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082E2LogH4 = N3.frac (2684017365812686746139796) (23877554877527103833911875) := rfl
  have hInt19 : (241187423005324281150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23877554877527103833911875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5758965928578973601712056729703569166719851171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3439523639346628164769 : Int) * (2684017365812686746139796 : Int) * (5758965928578973601712056729703569166719851171875 : Int) = (9231741178129602523169597669669171682596047124 : Int) * 241187423005324281150625 * 23877554877527103833911875 := rfl
  have hBridge23 : ((q11EdgeS003G008082E2LogY ^ 2) * q11EdgeS003G008082E2LogH4) = N3.frac (9231741178129602523169597669669171682596047124) (5758965928578973601712056729703569166719851171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5758965928578973601712056729703569166719851171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40312761500052815211984397107924984167038958203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5758965928578973601712056729703569166719851171875 + (9231741178129602523169597669669171682596047124 : Int) * 7) * (40312761500052815211984397107924984167038958203125 : Int) = (5823588116825880819374243913391253368498023501743 : Int) * 7 * 5758965928578973601712056729703569166719851171875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G008082E2LogY ^ 2) * q11EdgeS003G008082E2LogH4)) = N3.frac (5823588116825880819374243913391253368498023501743) (40312761500052815211984397107924984167038958203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40312761500052815211984397107924984167038958203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40312761500052815211984397107924984167038958203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5823588116825880819374243913391253368498023501743 : Int) * 40312761500052815211984397107924984167038958203125 = (5823588116825880819374243913391253368498023501743 : Int) * 40312761500052815211984397107924984167038958203125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G008082E2LogY ^ 2) * q11EdgeS003G008082E2LogH4)) = q11EdgeS003G008082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082E2LogY ^ 2) 3 2 q11EdgeS003G008082E2LogH4 q11EdgeS003G008082E2LogH3 q11EdgeS003G008082E2LogH4_exact hBridge32
theorem q11EdgeS003G008082E2LogH2_exact : hsum (q11EdgeS003G008082E2LogY ^ 2) 2 4 = q11EdgeS003G008082E2LogH2 := by
  have hBridge1 : q11EdgeS003G008082E2LogY = N3.frac (-58647452113) (491108361775) := rfl
  have hInt2 : (491108361775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491108361775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241187423005324281150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58647452113 : Int) * (-58647452113 : Int) * (241187423005324281150625 : Int) = (3439523639346628164769 : Int) * 491108361775 * 491108361775 := rfl
  have hBridge6 : (q11EdgeS003G008082E2LogY * q11EdgeS003G008082E2LogY) = N3.frac (3439523639346628164769) (241187423005324281150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082E2LogY ^ 2) = (q11EdgeS003G008082E2LogY * q11EdgeS003G008082E2LogY) := pow_two q11EdgeS003G008082E2LogY
  have hBridge8 : (q11EdgeS003G008082E2LogY ^ 2) = N3.frac (3439523639346628164769) (241187423005324281150625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082E2LogH2 = N3.frac (1964616581078838598598157884694645616300924633821901043058377138456832992) (9722931060425989341058087858644214597687257626623496388455935657470703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082E2LogH3 = N3.frac (5823588116825880819374243913391253368498023501743) (40312761500052815211984397107924984167038958203125) := rfl
  have hInt19 : (241187423005324281150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40312761500052815211984397107924984167038958203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9722931060425989341058087858644214597687257626623496388455935657470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3439523639346628164769 : Int) * (5823588116825880819374243913391253368498023501743 : Int) * (9722931060425989341058087858644214597687257626623496388455935657470703125 : Int) = (20030368993640730386540312965802696763473108497201765367190006962692367 : Int) * 241187423005324281150625 * 40312761500052815211984397107924984167038958203125 := rfl
  have hBridge23 : ((q11EdgeS003G008082E2LogY ^ 2) * q11EdgeS003G008082E2LogH3) = N3.frac (20030368993640730386540312965802696763473108497201765367190006962692367) (9722931060425989341058087858644214597687257626623496388455935657470703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9722931060425989341058087858644214597687257626623496388455935657470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9722931060425989341058087858644214597687257626623496388455935657470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9722931060425989341058087858644214597687257626623496388455935657470703125 + (20030368993640730386540312965802696763473108497201765367190006962692367 : Int) * 5) * (9722931060425989341058087858644214597687257626623496388455935657470703125 : Int) = (1964616581078838598598157884694645616300924633821901043058377138456832992 : Int) * 5 * 9722931060425989341058087858644214597687257626623496388455935657470703125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G008082E2LogY ^ 2) * q11EdgeS003G008082E2LogH3)) = N3.frac (1964616581078838598598157884694645616300924633821901043058377138456832992) (9722931060425989341058087858644214597687257626623496388455935657470703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9722931060425989341058087858644214597687257626623496388455935657470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9722931060425989341058087858644214597687257626623496388455935657470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1964616581078838598598157884694645616300924633821901043058377138456832992 : Int) * 9722931060425989341058087858644214597687257626623496388455935657470703125 = (1964616581078838598598157884694645616300924633821901043058377138456832992 : Int) * 9722931060425989341058087858644214597687257626623496388455935657470703125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G008082E2LogY ^ 2) * q11EdgeS003G008082E2LogH3)) = q11EdgeS003G008082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082E2LogY ^ 2) 2 3 q11EdgeS003G008082E2LogH3 q11EdgeS003G008082E2LogH2 q11EdgeS003G008082E2LogH3_exact hBridge32
theorem q11EdgeS003G008082E2LogH1_exact : hsum (q11EdgeS003G008082E2LogY ^ 2) 1 5 = q11EdgeS003G008082E2LogH1 := by
  have hBridge1 : q11EdgeS003G008082E2LogY = N3.frac (-58647452113) (491108361775) := rfl
  have hInt2 : (491108361775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491108361775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241187423005324281150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58647452113 : Int) * (-58647452113 : Int) * (241187423005324281150625 : Int) = (3439523639346628164769 : Int) * 491108361775 * 491108361775 := rfl
  have hBridge6 : (q11EdgeS003G008082E2LogY * q11EdgeS003G008082E2LogY) = N3.frac (3439523639346628164769) (241187423005324281150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082E2LogY ^ 2) = (q11EdgeS003G008082E2LogY * q11EdgeS003G008082E2LogY) := pow_two q11EdgeS003G008082E2LogY
  have hBridge8 : (q11EdgeS003G008082E2LogY ^ 2) = N3.frac (3439523639346628164769) (241187423005324281150625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082E2LogH1 = N3.frac (788440240680396106912225015374945220635722562190557407570335456017639600433582507757945818993223) (2345048686522569269969120741865449134254155988153091018681673826263958285786265956111602783203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082E2LogH2 = N3.frac (1964616581078838598598157884694645616300924633821901043058377138456832992) (9722931060425989341058087858644214597687257626623496388455935657470703125) := rfl
  have hInt19 : (241187423005324281150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9722931060425989341058087858644214597687257626623496388455935657470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2345048686522569269969120741865449134254155988153091018681673826263958285786265956111602783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3439523639346628164769 : Int) * (1964616581078838598598157884694645616300924633821901043058377138456832992 : Int) * (2345048686522569269969120741865449134254155988153091018681673826263958285786265956111602783203125 : Int) = (6757345172873016922518101419795509217670566139527068009777513929653505171493855720744891258848 : Int) * 241187423005324281150625 * 9722931060425989341058087858644214597687257626623496388455935657470703125 := rfl
  have hBridge23 : ((q11EdgeS003G008082E2LogY ^ 2) * q11EdgeS003G008082E2LogH2) = N3.frac (6757345172873016922518101419795509217670566139527068009777513929653505171493855720744891258848) (2345048686522569269969120741865449134254155988153091018681673826263958285786265956111602783203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2345048686522569269969120741865449134254155988153091018681673826263958285786265956111602783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2345048686522569269969120741865449134254155988153091018681673826263958285786265956111602783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2345048686522569269969120741865449134254155988153091018681673826263958285786265956111602783203125 + (6757345172873016922518101419795509217670566139527068009777513929653505171493855720744891258848 : Int) * 3) * (2345048686522569269969120741865449134254155988153091018681673826263958285786265956111602783203125 : Int) = (788440240680396106912225015374945220635722562190557407570335456017639600433582507757945818993223 : Int) * 3 * 2345048686522569269969120741865449134254155988153091018681673826263958285786265956111602783203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G008082E2LogY ^ 2) * q11EdgeS003G008082E2LogH2)) = N3.frac (788440240680396106912225015374945220635722562190557407570335456017639600433582507757945818993223) (2345048686522569269969120741865449134254155988153091018681673826263958285786265956111602783203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2345048686522569269969120741865449134254155988153091018681673826263958285786265956111602783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2345048686522569269969120741865449134254155988153091018681673826263958285786265956111602783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (788440240680396106912225015374945220635722562190557407570335456017639600433582507757945818993223 : Int) * 2345048686522569269969120741865449134254155988153091018681673826263958285786265956111602783203125 = (788440240680396106912225015374945220635722562190557407570335456017639600433582507757945818993223 : Int) * 2345048686522569269969120741865449134254155988153091018681673826263958285786265956111602783203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G008082E2LogY ^ 2) * q11EdgeS003G008082E2LogH2)) = q11EdgeS003G008082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082E2LogY ^ 2) 1 4 q11EdgeS003G008082E2LogH2 q11EdgeS003G008082E2LogH1 q11EdgeS003G008082E2LogH2_exact hBridge32
theorem q11EdgeS003G008082E2LogH0_exact : hsum (q11EdgeS003G008082E2LogY ^ 2) 0 6 = q11EdgeS003G008082E2LogH0 := by
  have hBridge1 : q11EdgeS003G008082E2LogY = N3.frac (-58647452113) (491108361775) := rfl
  have hInt2 : (491108361775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491108361775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (241187423005324281150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58647452113 : Int) * (-58647452113 : Int) * (241187423005324281150625 : Int) = (3439523639346628164769 : Int) * 491108361775 * 491108361775 := rfl
  have hBridge6 : (q11EdgeS003G008082E2LogY * q11EdgeS003G008082E2LogY) = N3.frac (3439523639346628164769) (241187423005324281150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082E2LogY ^ 2) = (q11EdgeS003G008082E2LogY * q11EdgeS003G008082E2LogY) := pow_two q11EdgeS003G008082E2LogY
  have hBridge8 : (q11EdgeS003G008082E2LogY ^ 2) = N3.frac (3439523639346628164769) (241187423005324281150625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082E2LogH0 = N3.frac (568308108370431379529058794946002565277216265378874618151208826539530392351667535730881585063866037667754141349834063612) (565596249524399012081793551349118345870059836948121680026069740800750632418588628914001678368017554514340686798095703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082E2LogH1 = N3.frac (788440240680396106912225015374945220635722562190557407570335456017639600433582507757945818993223) (2345048686522569269969120741865449134254155988153091018681673826263958285786265956111602783203125) := rfl
  have hInt19 : (241187423005324281150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2345048686522569269969120741865449134254155988153091018681673826263958285786265956111602783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (565596249524399012081793551349118345870059836948121680026069740800750632418588628914001678368017554514340686798095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3439523639346628164769 : Int) * (788440240680396106912225015374945220635722562190557407570335456017639600433582507757945818993223 : Int) * (565596249524399012081793551349118345870059836948121680026069740800750632418588628914001678368017554514340686798095703125 : Int) = (2711858846032367447265243596884219407156428430752938125139085738779759933078906816879906695848483153413454551738360487 : Int) * 241187423005324281150625 * 2345048686522569269969120741865449134254155988153091018681673826263958285786265956111602783203125 := rfl
  have hBridge23 : ((q11EdgeS003G008082E2LogY ^ 2) * q11EdgeS003G008082E2LogH1) = N3.frac (2711858846032367447265243596884219407156428430752938125139085738779759933078906816879906695848483153413454551738360487) (565596249524399012081793551349118345870059836948121680026069740800750632418588628914001678368017554514340686798095703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (565596249524399012081793551349118345870059836948121680026069740800750632418588628914001678368017554514340686798095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (565596249524399012081793551349118345870059836948121680026069740800750632418588628914001678368017554514340686798095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 565596249524399012081793551349118345870059836948121680026069740800750632418588628914001678368017554514340686798095703125 + (2711858846032367447265243596884219407156428430752938125139085738779759933078906816879906695848483153413454551738360487 : Int) * 1) * (565596249524399012081793551349118345870059836948121680026069740800750632418588628914001678368017554514340686798095703125 : Int) = (568308108370431379529058794946002565277216265378874618151208826539530392351667535730881585063866037667754141349834063612 : Int) * 1 * 565596249524399012081793551349118345870059836948121680026069740800750632418588628914001678368017554514340686798095703125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G008082E2LogY ^ 2) * q11EdgeS003G008082E2LogH1)) = N3.frac (568308108370431379529058794946002565277216265378874618151208826539530392351667535730881585063866037667754141349834063612) (565596249524399012081793551349118345870059836948121680026069740800750632418588628914001678368017554514340686798095703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (565596249524399012081793551349118345870059836948121680026069740800750632418588628914001678368017554514340686798095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (565596249524399012081793551349118345870059836948121680026069740800750632418588628914001678368017554514340686798095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (568308108370431379529058794946002565277216265378874618151208826539530392351667535730881585063866037667754141349834063612 : Int) * 565596249524399012081793551349118345870059836948121680026069740800750632418588628914001678368017554514340686798095703125 = (568308108370431379529058794946002565277216265378874618151208826539530392351667535730881585063866037667754141349834063612 : Int) * 565596249524399012081793551349118345870059836948121680026069740800750632418588628914001678368017554514340686798095703125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G008082E2LogY ^ 2) * q11EdgeS003G008082E2LogH1)) = q11EdgeS003G008082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082E2LogY ^ 2) 0 5 q11EdgeS003G008082E2LogH1 q11EdgeS003G008082E2LogH0 q11EdgeS003G008082E2LogH1_exact hBridge32
theorem q11EdgeS003G008082E2LogP0_exact : (q11EdgeS003G008082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G008082E2LogP0 := by
  have hBridge1 : q11EdgeS003G008082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G008082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G008082E2LogP1_exact : (q11EdgeS003G008082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G008082E2LogP1 := by
  have hBridge1 : q11EdgeS003G008082E2LogP1 = N3.frac (3439523639346628164769) (241187423005324281150625) := rfl
  have hBridge2 : q11EdgeS003G008082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G008082E2LogY = N3.frac (-58647452113) (491108361775) := rfl
  have hInt4 : (491108361775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491108361775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241187423005324281150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58647452113 : Int) * (-58647452113 : Int) * (241187423005324281150625 : Int) = (3439523639346628164769 : Int) * 491108361775 * 491108361775 := rfl
  have hBridge8 : (q11EdgeS003G008082E2LogY * q11EdgeS003G008082E2LogY) = N3.frac (3439523639346628164769) (241187423005324281150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082E2LogY ^ 2) = (q11EdgeS003G008082E2LogY * q11EdgeS003G008082E2LogY) := pow_two q11EdgeS003G008082E2LogY
  have hBridge10 : (q11EdgeS003G008082E2LogY ^ 2) = N3.frac (3439523639346628164769) (241187423005324281150625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241187423005324281150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (241187423005324281150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3439523639346628164769 : Int) * (241187423005324281150625 : Int) = (3439523639346628164769 : Int) * 1 * 241187423005324281150625 := rfl
  have hBridge15 : (q11EdgeS003G008082E2LogP0 * (q11EdgeS003G008082E2LogY ^ 2)) = N3.frac (3439523639346628164769) (241187423005324281150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (241187423005324281150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (241187423005324281150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3439523639346628164769 : Int) * 241187423005324281150625 = (3439523639346628164769 : Int) * 241187423005324281150625 := rfl
  have hBridge19 : (q11EdgeS003G008082E2LogP0 * (q11EdgeS003G008082E2LogY ^ 2)) = q11EdgeS003G008082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082E2LogY ^ 2) 0 q11EdgeS003G008082E2LogP0 q11EdgeS003G008082E2LogP1 q11EdgeS003G008082E2LogP0_exact hBridge19
theorem q11EdgeS003G008082E2LogP2_exact : (q11EdgeS003G008082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G008082E2LogP2 := by
  have hBridge1 : q11EdgeS003G008082E2LogP2 = N3.frac (11830322865624273854452476033393125012823361) (58171373015949228300121785148520900673937890625) := rfl
  have hBridge2 : q11EdgeS003G008082E2LogP1 = N3.frac (3439523639346628164769) (241187423005324281150625) := rfl
  have hBridge3 : q11EdgeS003G008082E2LogY = N3.frac (-58647452113) (491108361775) := rfl
  have hInt4 : (491108361775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491108361775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241187423005324281150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58647452113 : Int) * (-58647452113 : Int) * (241187423005324281150625 : Int) = (3439523639346628164769 : Int) * 491108361775 * 491108361775 := rfl
  have hBridge8 : (q11EdgeS003G008082E2LogY * q11EdgeS003G008082E2LogY) = N3.frac (3439523639346628164769) (241187423005324281150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082E2LogY ^ 2) = (q11EdgeS003G008082E2LogY * q11EdgeS003G008082E2LogY) := pow_two q11EdgeS003G008082E2LogY
  have hBridge10 : (q11EdgeS003G008082E2LogY ^ 2) = N3.frac (3439523639346628164769) (241187423005324281150625) := hBridge9.trans hBridge8
  have hInt11 : (241187423005324281150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241187423005324281150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58171373015949228300121785148520900673937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3439523639346628164769 : Int) * (3439523639346628164769 : Int) * (58171373015949228300121785148520900673937890625 : Int) = (11830322865624273854452476033393125012823361 : Int) * 241187423005324281150625 * 241187423005324281150625 := rfl
  have hBridge15 : (q11EdgeS003G008082E2LogP1 * (q11EdgeS003G008082E2LogY ^ 2)) = N3.frac (11830322865624273854452476033393125012823361) (58171373015949228300121785148520900673937890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58171373015949228300121785148520900673937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58171373015949228300121785148520900673937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11830322865624273854452476033393125012823361 : Int) * 58171373015949228300121785148520900673937890625 = (11830322865624273854452476033393125012823361 : Int) * 58171373015949228300121785148520900673937890625 := rfl
  have hBridge19 : (q11EdgeS003G008082E2LogP1 * (q11EdgeS003G008082E2LogY ^ 2)) = q11EdgeS003G008082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082E2LogY ^ 2) 1 q11EdgeS003G008082E2LogP1 q11EdgeS003G008082E2LogP2 q11EdgeS003G008082E2LogP1_exact hBridge19
theorem q11EdgeS003G008082E2LogP3_exact : (q11EdgeS003G008082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G008082E2LogP3 := by
  have hBridge1 : q11EdgeS003G008082E2LogP3 = N3.frac (40690675157417633518135015762603738448471143974027430214600368609) (14030203550398253017399838179861781526244238999456704745246660400390625) := rfl
  have hBridge2 : q11EdgeS003G008082E2LogP2 = N3.frac (11830322865624273854452476033393125012823361) (58171373015949228300121785148520900673937890625) := rfl
  have hBridge3 : q11EdgeS003G008082E2LogY = N3.frac (-58647452113) (491108361775) := rfl
  have hInt4 : (491108361775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491108361775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241187423005324281150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58647452113 : Int) * (-58647452113 : Int) * (241187423005324281150625 : Int) = (3439523639346628164769 : Int) * 491108361775 * 491108361775 := rfl
  have hBridge8 : (q11EdgeS003G008082E2LogY * q11EdgeS003G008082E2LogY) = N3.frac (3439523639346628164769) (241187423005324281150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082E2LogY ^ 2) = (q11EdgeS003G008082E2LogY * q11EdgeS003G008082E2LogY) := pow_two q11EdgeS003G008082E2LogY
  have hBridge10 : (q11EdgeS003G008082E2LogY ^ 2) = N3.frac (3439523639346628164769) (241187423005324281150625) := hBridge9.trans hBridge8
  have hInt11 : (58171373015949228300121785148520900673937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241187423005324281150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14030203550398253017399838179861781526244238999456704745246660400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11830322865624273854452476033393125012823361 : Int) * (3439523639346628164769 : Int) * (14030203550398253017399838179861781526244238999456704745246660400390625 : Int) = (40690675157417633518135015762603738448471143974027430214600368609 : Int) * 58171373015949228300121785148520900673937890625 * 241187423005324281150625 := rfl
  have hBridge15 : (q11EdgeS003G008082E2LogP2 * (q11EdgeS003G008082E2LogY ^ 2)) = N3.frac (40690675157417633518135015762603738448471143974027430214600368609) (14030203550398253017399838179861781526244238999456704745246660400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14030203550398253017399838179861781526244238999456704745246660400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14030203550398253017399838179861781526244238999456704745246660400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40690675157417633518135015762603738448471143974027430214600368609 : Int) * 14030203550398253017399838179861781526244238999456704745246660400390625 = (40690675157417633518135015762603738448471143974027430214600368609 : Int) * 14030203550398253017399838179861781526244238999456704745246660400390625 := rfl
  have hBridge19 : (q11EdgeS003G008082E2LogP2 * (q11EdgeS003G008082E2LogY ^ 2)) = q11EdgeS003G008082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082E2LogY ^ 2) 2 q11EdgeS003G008082E2LogP2 q11EdgeS003G008082E2LogP3 q11EdgeS003G008082E2LogP2_exact hBridge19
theorem q11EdgeS003G008082E2LogP4_exact : (q11EdgeS003G008082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G008082E2LogP4 := by
  have hBridge1 : q11EdgeS003G008082E2LogP4 = N3.frac (139956539104912530734091336392783331976637903947411784367111912305721193750688587336321) (3383908638560706017271458501970345071073818164723075063032718364017255823645405420074462890625) := rfl
  have hBridge2 : q11EdgeS003G008082E2LogP3 = N3.frac (40690675157417633518135015762603738448471143974027430214600368609) (14030203550398253017399838179861781526244238999456704745246660400390625) := rfl
  have hBridge3 : q11EdgeS003G008082E2LogY = N3.frac (-58647452113) (491108361775) := rfl
  have hInt4 : (491108361775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491108361775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241187423005324281150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58647452113 : Int) * (-58647452113 : Int) * (241187423005324281150625 : Int) = (3439523639346628164769 : Int) * 491108361775 * 491108361775 := rfl
  have hBridge8 : (q11EdgeS003G008082E2LogY * q11EdgeS003G008082E2LogY) = N3.frac (3439523639346628164769) (241187423005324281150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082E2LogY ^ 2) = (q11EdgeS003G008082E2LogY * q11EdgeS003G008082E2LogY) := pow_two q11EdgeS003G008082E2LogY
  have hBridge10 : (q11EdgeS003G008082E2LogY ^ 2) = N3.frac (3439523639346628164769) (241187423005324281150625) := hBridge9.trans hBridge8
  have hInt11 : (14030203550398253017399838179861781526244238999456704745246660400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241187423005324281150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3383908638560706017271458501970345071073818164723075063032718364017255823645405420074462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40690675157417633518135015762603738448471143974027430214600368609 : Int) * (3439523639346628164769 : Int) * (3383908638560706017271458501970345071073818164723075063032718364017255823645405420074462890625 : Int) = (139956539104912530734091336392783331976637903947411784367111912305721193750688587336321 : Int) * 14030203550398253017399838179861781526244238999456704745246660400390625 * 241187423005324281150625 := rfl
  have hBridge15 : (q11EdgeS003G008082E2LogP3 * (q11EdgeS003G008082E2LogY ^ 2)) = N3.frac (139956539104912530734091336392783331976637903947411784367111912305721193750688587336321) (3383908638560706017271458501970345071073818164723075063032718364017255823645405420074462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3383908638560706017271458501970345071073818164723075063032718364017255823645405420074462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3383908638560706017271458501970345071073818164723075063032718364017255823645405420074462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (139956539104912530734091336392783331976637903947411784367111912305721193750688587336321 : Int) * 3383908638560706017271458501970345071073818164723075063032718364017255823645405420074462890625 = (139956539104912530734091336392783331976637903947411784367111912305721193750688587336321 : Int) * 3383908638560706017271458501970345071073818164723075063032718364017255823645405420074462890625 := rfl
  have hBridge19 : (q11EdgeS003G008082E2LogP3 * (q11EdgeS003G008082E2LogY ^ 2)) = q11EdgeS003G008082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082E2LogY ^ 2) 3 q11EdgeS003G008082E2LogP3 q11EdgeS003G008082E2LogP4 q11EdgeS003G008082E2LogP3_exact hBridge19
theorem q11EdgeS003G008082E2LogP5_exact : (q11EdgeS003G008082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G008082E2LogP5 := by
  have hBridge1 : q11EdgeS003G008082E2LogP5 = N3.frac (481383824732487428784577787188708647615483773269449115025986324036718607172162673319581179550541122406274849) (816156204219911994346022440619218392308888653604793189070807706783189945769969161492065913950963282127475738525390625) := rfl
  have hBridge2 : q11EdgeS003G008082E2LogP4 = N3.frac (139956539104912530734091336392783331976637903947411784367111912305721193750688587336321) (3383908638560706017271458501970345071073818164723075063032718364017255823645405420074462890625) := rfl
  have hBridge3 : q11EdgeS003G008082E2LogY = N3.frac (-58647452113) (491108361775) := rfl
  have hInt4 : (491108361775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491108361775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241187423005324281150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58647452113 : Int) * (-58647452113 : Int) * (241187423005324281150625 : Int) = (3439523639346628164769 : Int) * 491108361775 * 491108361775 := rfl
  have hBridge8 : (q11EdgeS003G008082E2LogY * q11EdgeS003G008082E2LogY) = N3.frac (3439523639346628164769) (241187423005324281150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082E2LogY ^ 2) = (q11EdgeS003G008082E2LogY * q11EdgeS003G008082E2LogY) := pow_two q11EdgeS003G008082E2LogY
  have hBridge10 : (q11EdgeS003G008082E2LogY ^ 2) = N3.frac (3439523639346628164769) (241187423005324281150625) := hBridge9.trans hBridge8
  have hInt11 : (3383908638560706017271458501970345071073818164723075063032718364017255823645405420074462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241187423005324281150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (816156204219911994346022440619218392308888653604793189070807706783189945769969161492065913950963282127475738525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (139956539104912530734091336392783331976637903947411784367111912305721193750688587336321 : Int) * (3439523639346628164769 : Int) * (816156204219911994346022440619218392308888653604793189070807706783189945769969161492065913950963282127475738525390625 : Int) = (481383824732487428784577787188708647615483773269449115025986324036718607172162673319581179550541122406274849 : Int) * 3383908638560706017271458501970345071073818164723075063032718364017255823645405420074462890625 * 241187423005324281150625 := rfl
  have hBridge15 : (q11EdgeS003G008082E2LogP4 * (q11EdgeS003G008082E2LogY ^ 2)) = N3.frac (481383824732487428784577787188708647615483773269449115025986324036718607172162673319581179550541122406274849) (816156204219911994346022440619218392308888653604793189070807706783189945769969161492065913950963282127475738525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (816156204219911994346022440619218392308888653604793189070807706783189945769969161492065913950963282127475738525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (816156204219911994346022440619218392308888653604793189070807706783189945769969161492065913950963282127475738525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (481383824732487428784577787188708647615483773269449115025986324036718607172162673319581179550541122406274849 : Int) * 816156204219911994346022440619218392308888653604793189070807706783189945769969161492065913950963282127475738525390625 = (481383824732487428784577787188708647615483773269449115025986324036718607172162673319581179550541122406274849 : Int) * 816156204219911994346022440619218392308888653604793189070807706783189945769969161492065913950963282127475738525390625 := rfl
  have hBridge19 : (q11EdgeS003G008082E2LogP4 * (q11EdgeS003G008082E2LogY ^ 2)) = q11EdgeS003G008082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082E2LogY ^ 2) 4 q11EdgeS003G008082E2LogP4 q11EdgeS003G008082E2LogP5 q11EdgeS003G008082E2LogP4_exact hBridge19
theorem q11EdgeS003G008082E2LogP6_exact : (q11EdgeS003G008082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G008082E2LogP6 := by
  have hBridge1 : q11EdgeS003G008082E2LogP6 = N3.frac (1655731044766484554291388407481836529980922538983181615955998506492096374604748780209094656921080891057291246607207947118672594881) (196846611665607744297201448266912687169716037196170262050969810662298285971438333031614275490692325530087007893553587935152113437652587890625) := rfl
  have hBridge2 : q11EdgeS003G008082E2LogP5 = N3.frac (481383824732487428784577787188708647615483773269449115025986324036718607172162673319581179550541122406274849) (816156204219911994346022440619218392308888653604793189070807706783189945769969161492065913950963282127475738525390625) := rfl
  have hBridge3 : q11EdgeS003G008082E2LogY = N3.frac (-58647452113) (491108361775) := rfl
  have hInt4 : (491108361775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491108361775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (241187423005324281150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58647452113 : Int) * (-58647452113 : Int) * (241187423005324281150625 : Int) = (3439523639346628164769 : Int) * 491108361775 * 491108361775 := rfl
  have hBridge8 : (q11EdgeS003G008082E2LogY * q11EdgeS003G008082E2LogY) = N3.frac (3439523639346628164769) (241187423005324281150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082E2LogY ^ 2) = (q11EdgeS003G008082E2LogY * q11EdgeS003G008082E2LogY) := pow_two q11EdgeS003G008082E2LogY
  have hBridge10 : (q11EdgeS003G008082E2LogY ^ 2) = N3.frac (3439523639346628164769) (241187423005324281150625) := hBridge9.trans hBridge8
  have hInt11 : (816156204219911994346022440619218392308888653604793189070807706783189945769969161492065913950963282127475738525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (241187423005324281150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (196846611665607744297201448266912687169716037196170262050969810662298285971438333031614275490692325530087007893553587935152113437652587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (481383824732487428784577787188708647615483773269449115025986324036718607172162673319581179550541122406274849 : Int) * (3439523639346628164769 : Int) * (196846611665607744297201448266912687169716037196170262050969810662298285971438333031614275490692325530087007893553587935152113437652587890625 : Int) = (1655731044766484554291388407481836529980922538983181615955998506492096374604748780209094656921080891057291246607207947118672594881 : Int) * 816156204219911994346022440619218392308888653604793189070807706783189945769969161492065913950963282127475738525390625 * 241187423005324281150625 := rfl
  have hBridge15 : (q11EdgeS003G008082E2LogP5 * (q11EdgeS003G008082E2LogY ^ 2)) = N3.frac (1655731044766484554291388407481836529980922538983181615955998506492096374604748780209094656921080891057291246607207947118672594881) (196846611665607744297201448266912687169716037196170262050969810662298285971438333031614275490692325530087007893553587935152113437652587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (196846611665607744297201448266912687169716037196170262050969810662298285971438333031614275490692325530087007893553587935152113437652587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (196846611665607744297201448266912687169716037196170262050969810662298285971438333031614275490692325530087007893553587935152113437652587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1655731044766484554291388407481836529980922538983181615955998506492096374604748780209094656921080891057291246607207947118672594881 : Int) * 196846611665607744297201448266912687169716037196170262050969810662298285971438333031614275490692325530087007893553587935152113437652587890625 = (1655731044766484554291388407481836529980922538983181615955998506492096374604748780209094656921080891057291246607207947118672594881 : Int) * 196846611665607744297201448266912687169716037196170262050969810662298285971438333031614275490692325530087007893553587935152113437652587890625 := rfl
  have hBridge19 : (q11EdgeS003G008082E2LogP5 * (q11EdgeS003G008082E2LogY ^ 2)) = q11EdgeS003G008082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082E2LogY ^ 2) 5 q11EdgeS003G008082E2LogP5 q11EdgeS003G008082E2LogP6 q11EdgeS003G008082E2LogP5_exact hBridge19
def q11EdgeS003G008082E2LogPositive : QI := ⟨((-1788110060279 : Rat) / 1099511627776), ((-1788110060273 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G008082E2LogPositive_exact : logPos q11EdgeS003G008082E2LogArgument q11EdgeS003G008082E2LogK = q11EdgeS003G008082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G008082E2LogArgument q11EdgeS003G008082E2LogK q11EdgeS003G008082E2LogDown q11EdgeS003G008082E2LogUp q11EdgeS003G008082E2LogY q11EdgeS003G008082E2LogH0 q11EdgeS003G008082E2LogP6 q11EdgeS003G008082E2LogPositive
    q11EdgeS003G008082E2LogDown_exact q11EdgeS003G008082E2LogUp_exact q11EdgeS003G008082E2LogY_exact q11EdgeS003G008082E2LogH0_exact q11EdgeS003G008082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082E2LogDown = N3.frac (216230454831) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G008082E2LogUp = N3.frac (864921819325) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G008082E2LogY = N3.frac (-58647452113) (491108361775) := rfl
  have hBridge7 : q11EdgeS003G008082E2LogH0 = N3.frac (568308108370431379529058794946002565277216265378874618151208826539530392351667535730881585063866037667754141349834063612) (565596249524399012081793551349118345870059836948121680026069740800750632418588628914001678368017554514340686798095703125) := rfl
  have hBridge8 : q11EdgeS003G008082E2LogP6 = N3.frac (1655731044766484554291388407481836529980922538983181615955998506492096374604748780209094656921080891057291246607207947118672594881) (196846611665607744297201448266912687169716037196170262050969810662298285971438333031614275490692325530087007893553587935152113437652587890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (216230454831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 216230454830 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G008082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (491108361775 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 491108361774 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-58647452113 : Int) * 1 < (0 : Int) * 491108361775 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58647452112 rfl
  have hBridge16 : q11EdgeS003G008082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G008082E2LogY) = N3.frac (58647452113) (491108361775) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-58647452113) (491108361775))
  have hInt18 : (491108361775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (565596249524399012081793551349118345870059836948121680026069740800750632418588628914001678368017554514340686798095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (277769047530011721714918063306824851930842923544815653940963849696555519777388267603598761622917556751979610437641150951385498046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-58647452113 : Int) * (568308108370431379529058794946002565277216265378874618151208826539530392351667535730881585063866037667754141349834063612 : Int) * (277769047530011721714918063306824851930842923544815653940963849696555519777388267603598761622917556751979610437641150951385498046875 : Int) = (-33329822571084488796083004168557171867870697493752248969854180247540032186952523257473594215306619490766665209071826426180965812156 : Int) * 491108361775 * 565596249524399012081793551349118345870059836948121680026069740800750632418588628914001678368017554514340686798095703125 := rfl
  have hBridge22 : (q11EdgeS003G008082E2LogY * q11EdgeS003G008082E2LogH0) = N3.frac (-33329822571084488796083004168557171867870697493752248969854180247540032186952523257473594215306619490766665209071826426180965812156) (277769047530011721714918063306824851930842923544815653940963849696555519777388267603598761622917556751979610437641150951385498046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (277769047530011721714918063306824851930842923544815653940963849696555519777388267603598761622917556751979610437641150951385498046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (277769047530011721714918063306824851930842923544815653940963849696555519777388267603598761622917556751979610437641150951385498046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-33329822571084488796083004168557171867870697493752248969854180247540032186952523257473594215306619490766665209071826426180965812156 : Int) * (277769047530011721714918063306824851930842923544815653940963849696555519777388267603598761622917556751979610437641150951385498046875 : Int) = (-66659645142168977592166008337114343735741394987504497939708360495080064373905046514947188430613238981533330418143652852361931624312 : Int) * 1 * 277769047530011721714918063306824851930842923544815653940963849696555519777388267603598761622917556751979610437641150951385498046875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G008082E2LogY * q11EdgeS003G008082E2LogH0)) = N3.frac (-66659645142168977592166008337114343735741394987504497939708360495080064373905046514947188430613238981533330418143652852361931624312) (277769047530011721714918063306824851930842923544815653940963849696555519777388267603598761622917556751979610437641150951385498046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (491108361775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (196846611665607744297201448266912687169716037196170262050969810662298285971438333031614275490692325530087007893553587935152113437652587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96673016976056223411551701975520902732882304419356141699824235264343238979823544175592956119937442251646038919814596154005959365794526040554046630859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58647452113 : Int) * (1655731044766484554291388407481836529980922538983181615955998506492096374604748780209094656921080891057291246607207947118672594881 : Int) * (96673016976056223411551701975520902732882304419356141699824235264343238979823544175592956119937442251646038919814596154005959365794526040554046630859375 : Int) = (97104407159949862165158350276074338809350243408578519534161379124594741742612913389708041018863255578481858324890301799275387336408896433553 : Int) * 491108361775 * 196846611665607744297201448266912687169716037196170262050969810662298285971438333031614275490692325530087007893553587935152113437652587890625 := rfl
  have hBridge32 : ((-q11EdgeS003G008082E2LogY) * q11EdgeS003G008082E2LogP6) = N3.frac (97104407159949862165158350276074338809350243408578519534161379124594741742612913389708041018863255578481858324890301799275387336408896433553) (96673016976056223411551701975520902732882304419356141699824235264343238979823544175592956119937442251646038919814596154005959365794526040554046630859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (491108361775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (491108361775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (241187423005324281150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-58647452113 : Int) * (-58647452113 : Int) * (241187423005324281150625 : Int) = (3439523639346628164769 : Int) * 491108361775 * 491108361775 := rfl
  have hBridge37 : (q11EdgeS003G008082E2LogY * q11EdgeS003G008082E2LogY) = N3.frac (3439523639346628164769) (241187423005324281150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G008082E2LogY ^ 2) = (q11EdgeS003G008082E2LogY * q11EdgeS003G008082E2LogY) := pow_two q11EdgeS003G008082E2LogY
  have hBridge39 : (q11EdgeS003G008082E2LogY ^ 2) = N3.frac (3439523639346628164769) (241187423005324281150625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (241187423005324281150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (241187423005324281150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 241187423005324281150625 - (3439523639346628164769 : Int) * 1) * (241187423005324281150625 : Int) = (237747899365977652985856 : Int) * 1 * 241187423005324281150625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G008082E2LogY ^ 2)) = N3.frac (237747899365977652985856) (241187423005324281150625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (96673016976056223411551701975520902732882304419356141699824235264343238979823544175592956119937442251646038919814596154005959365794526040554046630859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (241187423005324281150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (95294383202234762439025711509086526712763889575913758775837599331405685460860269772324574012150229211360684012376492299792157245440000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (237747899365977652985856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (97104407159949862165158350276074338809350243408578519534161379124594741742612913389708041018863255578481858324890301799275387336408896433553 : Int) * 241187423005324281150625 * (95294383202234762439025711509086526712763889575913758775837599331405685460860269772324574012150229211360684012376492299792157245440000000000000000000000 : Int) = (97104407159949862165158350276074338809350243408578519534161379124594741742612913389708041018863255578481858324890301799275387336408896433553 : Int) * 96673016976056223411551701975520902732882304419356141699824235264343238979823544175592956119937442251646038919814596154005959365794526040554046630859375 * (237747899365977652985856 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G008082E2LogY) * q11EdgeS003G008082E2LogP6) / ((1 : Rat) - (q11EdgeS003G008082E2LogY ^ 2))) = N3.frac (97104407159949862165158350276074338809350243408578519534161379124594741742612913389708041018863255578481858324890301799275387336408896433553) (95294383202234762439025711509086526712763889575913758775837599331405685460860269772324574012150229211360684012376492299792157245440000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (95294383202234762439025711509086526712763889575913758775837599331405685460860269772324574012150229211360684012376492299792157245440000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (47647191601117381219512855754543263356381944787956879387918799665702842730430134886162287006075114605680342006188246149896078622720000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (97104407159949862165158350276074338809350243408578519534161379124594741742612913389708041018863255578481858324890301799275387336408896433553 : Int) * (47647191601117381219512855754543263356381944787956879387918799665702842730430134886162287006075114605680342006188246149896078622720000000000000000000000 : Int) = (97104407159949862165158350276074338809350243408578519534161379124594741742612913389708041018863255578481858324890301799275387336408896433553 : Int) * 1 * 95294383202234762439025711509086526712763889575913758775837599331405685460860269772324574012150229211360684012376492299792157245440000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G008082E2LogY) * q11EdgeS003G008082E2LogP6) / ((1 : Rat) - (q11EdgeS003G008082E2LogY ^ 2)))) = N3.frac (97104407159949862165158350276074338809350243408578519534161379124594741742612913389708041018863255578481858324890301799275387336408896433553) (47647191601117381219512855754543263356381944787956879387918799665702842730430134886162287006075114605680342006188246149896078622720000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS003G008082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS003G008082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS003G008082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS003G008082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((864921819325 : Int) * 274877906944 - (216230454831 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G008082E2LogUp - q11EdgeS003G008082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (864921819324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (216230454831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (864921819324 : Int) = (1 : Int) * 1099511627776 * (216230454831 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G008082E2LogUp - q11EdgeS003G008082E2LogDown) / q11EdgeS003G008082E2LogDown) = N3.frac (1) (864921819324) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (277769047530011721714918063306824851930842923544815653940963849696555519777388267603598761622917556751979610437641150951385498046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (47647191601117381219512855754543263356381944787956879387918799665702842730430134886162287006075114605680342006188246149896078622720000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2201300251971623012341493935859898767064845849203607827721848544555471334145872231740697659680670294782431800685896972125198832369664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-66659645142168977592166008337114343735741394987504497939708360495080064373905046514947188430613238981533330418143652852361931624312 : Int) * 47647191601117381219512855754543263356381944787956879387918799665702842730430134886162287006075114605680342006188246149896078622720000000000000000000000 - (97104407159949862165158350276074338809350243408578519534161379124594741742612913389708041018863255578481858324890301799275387336408896433553 : Int) * 277769047530011721714918063306824851930842923544815653940963849696555519777388267603598761622917556751979610437641150951385498046875) * (2201300251971623012341493935859898767064845849203607827721848544555471334145872231740697659680670294782431800685896972125198832369664000000000000000000000 : Int) = (-528273020172225263728008585934199910598363706343994258341810513357625682425181616742983286039507621905792236588176858567453988395852747460154635643287851 : Int) * 277769047530011721714918063306824851930842923544815653940963849696555519777388267603598761622917556751979610437641150951385498046875 * 47647191601117381219512855754543263356381944787956879387918799665702842730430134886162287006075114605680342006188246149896078622720000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G008082E2LogY * q11EdgeS003G008082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G008082E2LogY) * q11EdgeS003G008082E2LogP6) / ((1 : Rat) - (q11EdgeS003G008082E2LogY ^ 2))))) = N3.frac (-528273020172225263728008585934199910598363706343994258341810513357625682425181616742983286039507621905792236588176858567453988395852747460154635643287851) (2201300251971623012341493935859898767064845849203607827721848544555471334145872231740697659680670294782431800685896972125198832369664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G008082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2201300251971623012341493935859898767064845849203607827721848544555471334145872231740697659680670294782431800685896972125198832369664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (440260050394324602468298787171979753412969169840721565544369708911094266829174446348139531936134058956486360137179394425039766473932800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-528273020172225263728008585934199910598363706343994258341810513357625682425181616742983286039507621905792236588176858567453988395852747460154635643287851 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 2201300251971623012341493935859898767064845849203607827721848544555471334145872231740697659680670294782431800685896972125198832369664000000000000000000000) * (440260050394324602468298787171979753412969169840721565544369708911094266829174446348139531936134058956486360137179394425039766473932800000000000000000000 : Int) = (-715984629322456125441515129518678686148439316681785982994007021480071788546674483962400965043819711233675530306972010763357862591906189641440456183335791 : Int) * 2201300251971623012341493935859898767064845849203607827721848544555471334145872231740697659680670294782431800685896972125198832369664000000000000000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G008082E2LogY * q11EdgeS003G008082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G008082E2LogY) * q11EdgeS003G008082E2LogP6) / ((1 : Rat) - (q11EdgeS003G008082E2LogY ^ 2))))) + ((q11EdgeS003G008082E2LogK : Rat) * L2.hi)) = N3.frac (-715984629322456125441515129518678686148439316681785982994007021480071788546674483962400965043819711233675530306972010763357862591906189641440456183335791) (440260050394324602468298787171979753412969169840721565544369708911094266829174446348139531936134058956486360137179394425039766473932800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (277769047530011721714918063306824851930842923544815653940963849696555519777388267603598761622917556751979610437641150951385498046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (47647191601117381219512855754543263356381944787956879387918799665702842730430134886162287006075114605680342006188246149896078622720000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (11006501259858115061707469679299493835324229246018039138609242722777356670729361158703488298403351473912159003429484860625994161848320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-66659645142168977592166008337114343735741394987504497939708360495080064373905046514947188430613238981533330418143652852361931624312 : Int) * 47647191601117381219512855754543263356381944787956879387918799665702842730430134886162287006075114605680342006188246149896078622720000000000000000000000 + (97104407159949862165158350276074338809350243408578519534161379124594741742612913389708041018863255578481858324890301799275387336408896433553 : Int) * 277769047530011721714918063306824851930842923544815653940963849696555519777388267603598761622917556751979610437641150951385498046875) * (11006501259858115061707469679299493835324229246018039138609242722777356670729361158703488298403351473912159003429484860625994161848320000000000000000000000 : Int) = (-2641365100816264082532146093350696395164272187190051479254289290763345854970345313029829264211492994578246358863625674291170622547998508351352268064137769 : Int) * 277769047530011721714918063306824851930842923544815653940963849696555519777388267603598761622917556751979610437641150951385498046875 * 47647191601117381219512855754543263356381944787956879387918799665702842730430134886162287006075114605680342006188246149896078622720000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G008082E2LogY * q11EdgeS003G008082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082E2LogY) * q11EdgeS003G008082E2LogP6) / ((1 : Rat) - (q11EdgeS003G008082E2LogY ^ 2))))) = N3.frac (-2641365100816264082532146093350696395164272187190051479254289290763345854970345313029829264211492994578246358863625674291170622547998508351352268064137769) (11006501259858115061707469679299493835324229246018039138609242722777356670729361158703488298403351473912159003429484860625994161848320000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (11006501259858115061707469679299493835324229246018039138609242722777356670729361158703488298403351473912159003429484860625994161848320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (864921819324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (11006501259858115061707469679299493835324229246018039138609242722777356670729361158703488298403351473912159003429484860625994161848320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2641365100816264082532146093350696395164272187190051479254289290763345854970345313029829264211492994578246358863625674291170622547998508351352268064137769 : Int) * 864921819324 + (1 : Int) * 11006501259858115061707469679299493835324229246018039138609242722777356670729361158703488298403351473912159003429484860625994161848320000000000000000000000) * (11006501259858115061707469679299493835324229246018039138609242722777356670729361158703488298403351473912159003429484860625994161848320000000000000000000000 : Int) = (-2641365100803538653465666414169232649913899170095192675944017166773742726979252347896046183575209762865430030433183259250226739980318508351352268064137769 : Int) * 11006501259858115061707469679299493835324229246018039138609242722777356670729361158703488298403351473912159003429484860625994161848320000000000000000000000 * 864921819324 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G008082E2LogY * q11EdgeS003G008082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082E2LogY) * q11EdgeS003G008082E2LogP6) / ((1 : Rat) - (q11EdgeS003G008082E2LogY ^ 2))))) + ((q11EdgeS003G008082E2LogUp - q11EdgeS003G008082E2LogDown) / q11EdgeS003G008082E2LogDown)) = N3.frac (-2641365100803538653465666414169232649913899170095192675944017166773742726979252347896046183575209762865430030433183259250226739980318508351352268064137769) (11006501259858115061707469679299493835324229246018039138609242722777356670729361158703488298403351473912159003429484860625994161848320000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G008082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (11006501259858115061707469679299493835324229246018039138609242722777356670729361158703488298403351473912159003429484860625994161848320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (11006501259858115061707469679299493835324229246018039138609242722777356670729361158703488298403351473912159003429484860625994161848320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2641365100803538653465666414169232649913899170095192675944017166773742726979252347896046183575209762865430030433183259250226739980318508351352268064137769 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 11006501259858115061707469679299493835324229246018039138609242722777356670729361158703488298403351473912159003429484860625994161848320000000000000000000000) * (11006501259858115061707469679299493835324229246018039138609242722777356670729361158703488298403351473912159003429484860625994161848320000000000000000000000 : Int) = (-17899615733003815470841488719945484020509648616061271971414491678495372950242987877795599166131705711860950128569792532549079044791850542365338506107396649 : Int) * 11006501259858115061707469679299493835324229246018039138609242722777356670729361158703488298403351473912159003429484860625994161848320000000000000000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G008082E2LogY * q11EdgeS003G008082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082E2LogY) * q11EdgeS003G008082E2LogP6) / ((1 : Rat) - (q11EdgeS003G008082E2LogY ^ 2))))) + ((q11EdgeS003G008082E2LogUp - q11EdgeS003G008082E2LogDown) / q11EdgeS003G008082E2LogDown)) + ((q11EdgeS003G008082E2LogK : Rat) * L2.lo)) = N3.frac (-17899615733003815470841488719945484020509648616061271971414491678495372950242987877795599166131705711860950128569792532549079044791850542365338506107396649) (11006501259858115061707469679299493835324229246018039138609242722777356670729361158703488298403351473912159003429484860625994161848320000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (440260050394324602468298787171979753412969169840721565544369708911094266829174446348139531936134058956486360137179394425039766473932800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1788110060279 : Int) * 440260050394324602468298787171979753412969169840721565544369708911094266829174446348139531936134058956486360137179394425039766473932800000000000000000000 ≤ (-715984629322456125441515129518678686148439316681785982994007021480071788546674483962400965043819711233675530306972010763357862591906189641440456183335791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101628164540109771857439211244321217513570221797255409751323941476694242273938413300031871694909827694333158303177542641149314845305436480460151989469184 rfl
  have hInt115 : (-715984629322456125441515129518678686148439316681785982994007021480071788546674483962400965043819711233675530306972010763357862591906189641440456183335791 : Int) * 1099511627776 < ((-1788110060279 : Int)+1) * 440260050394324602468298787171979753412969169840721565544369708911094266829174446348139531936134058956486360137179394425039766473932800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 338631885854214830610859575927658535899398948043466155793045767434400024555236033048107660241224231262153201834001851783890451628627363519539848010530815 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G008082E2LogY * q11EdgeS003G008082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G008082E2LogY) * q11EdgeS003G008082E2LogP6) / ((1 : Rat) - (q11EdgeS003G008082E2LogY ^ 2))))) + ((q11EdgeS003G008082E2LogK : Rat) * L2.hi))) = N3.frac (-1788110060279) 1099511627776 := root129_rdn_cert (-1788110060279 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (11006501259858115061707469679299493835324229246018039138609242722777356670729361158703488298403351473912159003429484860625994161848320000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1788110060273 : Int)-1) * 11006501259858115061707469679299493835324229246018039138609242722777356670729361158703488298403351473912159003429484860625994161848320000000000000000000000 < (-17899615733003815470841488719945484020509648616061271971414491678495372950242987877795599166131705711860950128569792532549079044791850542365338506107396649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10826505314113710665843638608538268470594735586871758940861142174406896785933935189370505529047268170038876557069546964992781510217889868604192984322277375 rfl
  have hInt119 : (-17899615733003815470841488719945484020509648616061271971414491678495372950242987877795599166131705711860950128569792532549079044791850542365338506107396649 : Int) * 1099511627776 ≤ (-1788110060273 : Int) * 11006501259858115061707469679299493835324229246018039138609242722777356670729361158703488298403351473912159003429484860625994161848320000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 179995945744404395863831070761225364729493659146280197748100548370459884795425969332982769356083303873282446359937895633212651630430131395807015677722624 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G008082E2LogY * q11EdgeS003G008082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082E2LogY) * q11EdgeS003G008082E2LogP6) / ((1 : Rat) - (q11EdgeS003G008082E2LogY ^ 2))))) + ((q11EdgeS003G008082E2LogUp - q11EdgeS003G008082E2LogDown) / q11EdgeS003G008082E2LogDown)) + ((q11EdgeS003G008082E2LogK : Rat) * L2.lo))) = N3.frac (-1788110060273) 1099511627776 := root129_rup_cert (-1788110060273 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G008082E2LogPositive.lo = N3.frac (-1788110060279) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G008082E2LogPositive.hi = N3.frac (-1788110060273) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1788110060279 : Int) * 1099511627776 = (-1788110060279 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G008082E2LogY * q11EdgeS003G008082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G008082E2LogY) * q11EdgeS003G008082E2LogP6) / ((1 : Rat) - (q11EdgeS003G008082E2LogY ^ 2))))) + ((q11EdgeS003G008082E2LogK : Rat) * L2.hi))) = q11EdgeS003G008082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1788110060273 : Int) * 1099511627776 = (-1788110060273 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G008082E2LogY * q11EdgeS003G008082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G008082E2LogY) * q11EdgeS003G008082E2LogP6) / ((1 : Rat) - (q11EdgeS003G008082E2LogY ^ 2))))) + ((q11EdgeS003G008082E2LogUp - q11EdgeS003G008082E2LogDown) / q11EdgeS003G008082E2LogDown)) + ((q11EdgeS003G008082E2LogK : Rat) * L2.lo))) = q11EdgeS003G008082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G008082E2LogValue : QI := ⟨((-1788110060279 : Rat) / 1099511627776), ((-1788110060273 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G008082E2LogValue_exact : logI q11EdgeS003G008082E2LogArgument = q11EdgeS003G008082E2LogValue := by
  refine q11LogI082_exact q11EdgeS003G008082E2LogArgument q11EdgeS003G008082E2LogK q11EdgeS003G008082E2LogPositive q11EdgeS003G008082E2LogValue q11EdgeS003G008082E2LogK_exact q11EdgeS003G008082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082E2LogArgument = N3.frac (80246618623888011555812595910721) (408046546151576629896168025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (408046546151576629896168025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408046546151576629896168024999999 rfl
  have hInt7 : (0 : Int) * 408046546151576629896168025000000 < (80246618623888011555812595910721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80246618623888011555812595910720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G008082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G008082E2LogPositive.lo = N3.frac (-1788110060279) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G008082E2LogPositive.hi = N3.frac (-1788110060273) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G008082E2LogValue.lo = N3.frac (-1788110060279) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G008082E2LogValue.hi = N3.frac (-1788110060273) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1788110060279 : Int) * 1099511627776 = (-1788110060279 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G008082E2LogPositive.lo = q11EdgeS003G008082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1788110060273 : Int) * 1099511627776 = (-1788110060273 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G008082E2LogPositive.hi = q11EdgeS003G008082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G008082E2AtanMagnitude : Rat := ((7697611597062689 : Rat) / 4581854900000000)
def q11EdgeS003G008082E2AtanReduced : Rat := ((4581854900000000 : Rat) / 7697611597062689)
def q11EdgeS003G008082E2AtanRatio : Rat := ((1466098202937311 : Rat) / 19977078094125378)
def q11EdgeS003G008082E2AtanDown : Rat := ((40346040947 : Rat) / 549755813888)
def q11EdgeS003G008082E2AtanUp : Rat := ((80692081895 : Rat) / 1099511627776)
def q11EdgeS003G008082E2AtanIndex : Nat := 2
theorem q11EdgeS003G008082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G008082E2AtanArgument = q11EdgeS003G008082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS003G008082E2AtanArgument = N3.frac (7697611597062689) (4581854900000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4581854900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4581854899999999 rfl
  have hInt5 : (0 : Int) * 4581854900000000 ≤ (7697611597062689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7697611597062689 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G008082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G008082E2AtanMagnitude = N3.frac (7697611597062689) (4581854900000000) := rfl
  have hInt8 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7697611597062689 : Int) * 4581854900000000 = (7697611597062689 : Int) * 4581854900000000 := rfl
  have hBridge11 : q11EdgeS003G008082E2AtanArgument = q11EdgeS003G008082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G008082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS003G008082E2AtanMagnitude = q11EdgeS003G008082E2AtanReduced := by
  have hBridge1 : q11EdgeS003G008082E2AtanMagnitude = N3.frac (7697611597062689) (4581854900000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4581854900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4581854899999999 rfl
  have hInt5 : (1 : Int) * 4581854900000000 < (7697611597062689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3115756697062688 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G008082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4581854900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7697611597062689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7697611597062689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4581854900000000 * (7697611597062689 : Int) = (4581854900000000 : Int) * 1 * (7697611597062689 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G008082E2AtanMagnitude) = N3.frac (4581854900000000) (7697611597062689) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G008082E2AtanReduced = N3.frac (4581854900000000) (7697611597062689) := rfl
  have hInt14 : (7697611597062689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7697611597062689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4581854900000000 : Int) * 7697611597062689 = (4581854900000000 : Int) * 7697611597062689 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G008082E2AtanMagnitude) = q11EdgeS003G008082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G008082E2AtanIndex_exact : atIdx q11EdgeS003G008082E2AtanReduced = q11EdgeS003G008082E2AtanIndex := by
  have hBridge1 : q11EdgeS003G008082E2AtanReduced = N3.frac (4581854900000000) (7697611597062689) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (7697611597062689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7697611597062688 rfl
  have hInt12 : (1 : Int) * 7697611597062689 ≤ (4581854900000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28957227602937311 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G008082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (7697611597062689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7697611597062688 rfl
  have hInt24 : (3 : Int) * 7697611597062689 ≤ (4581854900000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13562004408811933 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G008082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (7697611597062689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7697611597062688 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (4581854900000000 : Int) * 8 < (5 : Int) * 7697611597062689 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1833218785313444 rfl
  have hBridge37 : q11EdgeS003G008082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS003G008082E2AtanIndex]
theorem q11EdgeS003G008082E2AtanRatio_exact : (q11EdgeS003G008082E2AtanReduced - (q11EdgeS003G008082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS003G008082E2AtanReduced * ((q11EdgeS003G008082E2AtanIndex : Rat) / 4)) = q11EdgeS003G008082E2AtanRatio := by
  have hBridge1 : q11EdgeS003G008082E2AtanReduced = N3.frac (4581854900000000) (7697611597062689) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS003G008082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS003G008082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G008082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G008082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7697611597062689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15395223194125378 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4581854900000000 : Int) * 2 - (1 : Int) * 7697611597062689) * (15395223194125378 : Int) = (1466098202937311 : Int) * 7697611597062689 * 2 := rfl
  have hBridge16 : (q11EdgeS003G008082E2AtanReduced - ((q11EdgeS003G008082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (1466098202937311) (15395223194125378) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7697611597062689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7697611597062689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4581854900000000 : Int) * (1 : Int) * (7697611597062689 : Int) = (2290927450000000 : Int) * 7697611597062689 * 2 := rfl
  have hBridge22 : (q11EdgeS003G008082E2AtanReduced * ((q11EdgeS003G008082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (2290927450000000) (7697611597062689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7697611597062689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7697611597062689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 7697611597062689 + (2290927450000000 : Int) * 1) * (7697611597062689 : Int) = (9988539047062689 : Int) * 1 * 7697611597062689 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G008082E2AtanReduced * ((q11EdgeS003G008082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (9988539047062689) (7697611597062689) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (15395223194125378 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7697611597062689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19977078094125378 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9988539047062689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1466098202937311 : Int) * 7697611597062689 * (19977078094125378 : Int) = (1466098202937311 : Int) * 15395223194125378 * (9988539047062689 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G008082E2AtanReduced - ((q11EdgeS003G008082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G008082E2AtanReduced * ((q11EdgeS003G008082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1466098202937311) (19977078094125378) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G008082E2AtanRatio = N3.frac (1466098202937311) (19977078094125378) := rfl
  have hInt35 : (19977078094125378 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19977078094125378 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1466098202937311 : Int) * 19977078094125378 = (1466098202937311 : Int) * 19977078094125378 := rfl
  have hBridge38 : ((q11EdgeS003G008082E2AtanReduced - ((q11EdgeS003G008082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G008082E2AtanReduced * ((q11EdgeS003G008082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G008082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G008082E2AtanDown_exact : rdn q11EdgeS003G008082E2AtanRatio = q11EdgeS003G008082E2AtanDown := by
  have hBridge1 : q11EdgeS003G008082E2AtanRatio = N3.frac (1466098202937311) (19977078094125378) := rfl
  have hInt2 : 0 < (19977078094125378 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (80692081894 : Int) * 19977078094125378 ≤ (1466098202937311 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17072760214644404 rfl
  have hInt4 : (1466098202937311 : Int) * 1099511627776 < ((80692081894 : Int)+1) * 19977078094125378 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2904317879480973 rfl
  have hBridge5 : (rdn q11EdgeS003G008082E2AtanRatio) = N3.frac (80692081894) 1099511627776 := root129_rdn_cert (80692081894 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G008082E2AtanDown = N3.frac (40346040947) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80692081894 : Int) * 549755813888 = (40346040947 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G008082E2AtanRatio) = q11EdgeS003G008082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G008082E2AtanUp_exact : rup q11EdgeS003G008082E2AtanRatio = q11EdgeS003G008082E2AtanUp := by
  have hBridge1 : q11EdgeS003G008082E2AtanRatio = N3.frac (1466098202937311) (19977078094125378) := rfl
  have hInt2 : 0 < (19977078094125378 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((80692081895 : Int)-1) * 19977078094125378 < (1466098202937311 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17072760214644403 rfl
  have hInt4 : (1466098202937311 : Int) * 1099511627776 ≤ (80692081895 : Int) * 19977078094125378 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2904317879480974 rfl
  have hBridge5 : (rup q11EdgeS003G008082E2AtanRatio) = N3.frac (80692081895) 1099511627776 := root129_rup_cert (80692081895 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G008082E2AtanUp = N3.frac (80692081895) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80692081895 : Int) * 1099511627776 = (80692081895 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G008082E2AtanRatio) = q11EdgeS003G008082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G008082E2AtanH0 : Rat := ((8722152300463254043959833442932545424590049932472355232807182325636744787745783928074608927347529759656443969644074686637 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G008082E2AtanH1 : Rat := ((9605949525916153381923643703396614141505327462845882817665827595731723999613271733393369374395547 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G008082E2AtanH2 : Rat := ((19058346385972107217793409156757236357729944875736999312412309253907532637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G008082E2AtanH3 : Rat := ((9005326372593655479411645677230926801776577062575 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G008082E2AtanH4 : Rat := ((3309895776759357224530703 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G008082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G008082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G008082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G008082E2AtanP1 : Rat := ((1627803020097000656809 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G008082E2AtanP2 : Rat := ((2649742672236916324200756653781377398062481 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G008082E2AtanP3 : Rat := ((4313259124347149327603106460014667925717419341597388101020083129 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G008082E2AtanP4 : Rat := ((7021136229073234171912391745097689734070124555427255273619983379075078886412779875361 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G008082E2AtanP5 : Rat := ((11429026758197877211971759654130454763022931253173942151450418163969465616878905926613387344021554155983049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G008082E2AtanP6 : Rat := ((18604204273763937385469640634458504141632252604952014397322613922186812432844388065095166522526886125585177023591299390070430641 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G008082E2AtanH6_exact : hsum (-q11EdgeS003G008082E2AtanDown ^ 2) 6 0 = q11EdgeS003G008082E2AtanH6 := by
  have hBridge1 : q11EdgeS003G008082E2AtanDown = N3.frac (40346040947) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40346040947 : Int) * (40346040947 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1627803020097000656809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G008082E2AtanDown * q11EdgeS003G008082E2AtanDown) = N3.frac (1627803020097000656809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082E2AtanDown ^ 2) = (q11EdgeS003G008082E2AtanDown * q11EdgeS003G008082E2AtanDown) := pow_two q11EdgeS003G008082E2AtanDown
  have hBridge8 : (q11EdgeS003G008082E2AtanDown ^ 2) = N3.frac (1627803020097000656809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082E2AtanDown ^ 2)) = N3.frac (-1627803020097000656809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1627803020097000656809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G008082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G008082E2AtanH5_exact : hsum (-q11EdgeS003G008082E2AtanDown ^ 2) 5 1 = q11EdgeS003G008082E2AtanH5 := by
  have hBridge1 : q11EdgeS003G008082E2AtanDown = N3.frac (40346040947) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40346040947 : Int) * (40346040947 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1627803020097000656809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G008082E2AtanDown * q11EdgeS003G008082E2AtanDown) = N3.frac (1627803020097000656809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082E2AtanDown ^ 2) = (q11EdgeS003G008082E2AtanDown * q11EdgeS003G008082E2AtanDown) := pow_two q11EdgeS003G008082E2AtanDown
  have hBridge8 : (q11EdgeS003G008082E2AtanDown ^ 2) = N3.frac (1627803020097000656809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082E2AtanDown ^ 2)) = N3.frac (-1627803020097000656809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1627803020097000656809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1627803020097000656809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G008082E2AtanDown ^ 2)) * q11EdgeS003G008082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G008082E2AtanDown ^ 2)) * q11EdgeS003G008082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G008082E2AtanDown ^ 2)) * q11EdgeS003G008082E2AtanH6)) = q11EdgeS003G008082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082E2AtanDown ^ 2) 5 0 q11EdgeS003G008082E2AtanH6 q11EdgeS003G008082E2AtanH5 q11EdgeS003G008082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4fc8d4d580a28412 : q11EdgeS003G008082E2AtanH4 = N3.frac (3309895776759357224530703) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G008082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082E2AtanH4_exact : hsum (-q11EdgeS003G008082E2AtanDown ^ 2) 4 2 = q11EdgeS003G008082E2AtanH4 := by
  have hBridge1 : q11EdgeS003G008082E2AtanDown = N3.frac (40346040947) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40346040947 : Int) * (40346040947 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1627803020097000656809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G008082E2AtanDown * q11EdgeS003G008082E2AtanDown) = N3.frac (1627803020097000656809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082E2AtanDown ^ 2) = (q11EdgeS003G008082E2AtanDown * q11EdgeS003G008082E2AtanDown) := pow_two q11EdgeS003G008082E2AtanDown
  have hBridge8 : (q11EdgeS003G008082E2AtanDown ^ 2) = N3.frac (1627803020097000656809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082E2AtanDown ^ 2)) = N3.frac (-1627803020097000656809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1627803020097000656809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082E2AtanH4 = N3.frac (3309895776759357224530703) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4fc8d4d580a28412
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1627803020097000656809 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1627803020097000656809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G008082E2AtanDown ^ 2)) * q11EdgeS003G008082E2AtanH5) = N3.frac (-1627803020097000656809) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1627803020097000656809 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3309895776759357224530703 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G008082E2AtanDown ^ 2)) * q11EdgeS003G008082E2AtanH5)) = N3.frac (3309895776759357224530703) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3309895776759357224530703 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3309895776759357224530703 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G008082E2AtanDown ^ 2)) * q11EdgeS003G008082E2AtanH5)) = q11EdgeS003G008082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082E2AtanDown ^ 2) 4 1 q11EdgeS003G008082E2AtanH5 q11EdgeS003G008082E2AtanH4 q11EdgeS003G008082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0dafe6b229307581 : q11EdgeS003G008082E2AtanH3 = N3.frac (9005326372593655479411645677230926801776577062575) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G008082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082E2AtanH3_exact : hsum (-q11EdgeS003G008082E2AtanDown ^ 2) 3 3 = q11EdgeS003G008082E2AtanH3 := by
  have hBridge1 : q11EdgeS003G008082E2AtanDown = N3.frac (40346040947) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40346040947 : Int) * (40346040947 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1627803020097000656809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G008082E2AtanDown * q11EdgeS003G008082E2AtanDown) = N3.frac (1627803020097000656809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082E2AtanDown ^ 2) = (q11EdgeS003G008082E2AtanDown * q11EdgeS003G008082E2AtanDown) := pow_two q11EdgeS003G008082E2AtanDown
  have hBridge8 : (q11EdgeS003G008082E2AtanDown ^ 2) = N3.frac (1627803020097000656809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082E2AtanDown ^ 2)) = N3.frac (-1627803020097000656809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1627803020097000656809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082E2AtanH3 = N3.frac (9005326372593655479411645677230926801776577062575) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0dafe6b229307581
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082E2AtanH4 = N3.frac (3309895776759357224530703) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4fc8d4d580a28412
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1627803020097000656809 : Int) * (3309895776759357224530703 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-5387858341615189567664889314439197477786506727 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082E2AtanDown ^ 2)) * q11EdgeS003G008082E2AtanH4) = N3.frac (-5387858341615189567664889314439197477786506727) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-5387858341615189567664889314439197477786506727 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9005326372593655479411645677230926801776577062575 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G008082E2AtanDown ^ 2)) * q11EdgeS003G008082E2AtanH4)) = N3.frac (9005326372593655479411645677230926801776577062575) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9005326372593655479411645677230926801776577062575 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9005326372593655479411645677230926801776577062575 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G008082E2AtanDown ^ 2)) * q11EdgeS003G008082E2AtanH4)) = q11EdgeS003G008082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082E2AtanDown ^ 2) 3 2 q11EdgeS003G008082E2AtanH4 q11EdgeS003G008082E2AtanH3 q11EdgeS003G008082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_00ce164e2a95ab4c : q11EdgeS003G008082E2AtanH2 = N3.frac (19058346385972107217793409156757236357729944875736999312412309253907532637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G008082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082E2AtanH2_exact : hsum (-q11EdgeS003G008082E2AtanDown ^ 2) 2 4 = q11EdgeS003G008082E2AtanH2 := by
  have hBridge1 : q11EdgeS003G008082E2AtanDown = N3.frac (40346040947) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40346040947 : Int) * (40346040947 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1627803020097000656809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G008082E2AtanDown * q11EdgeS003G008082E2AtanDown) = N3.frac (1627803020097000656809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082E2AtanDown ^ 2) = (q11EdgeS003G008082E2AtanDown * q11EdgeS003G008082E2AtanDown) := pow_two q11EdgeS003G008082E2AtanDown
  have hBridge8 : (q11EdgeS003G008082E2AtanDown ^ 2) = N3.frac (1627803020097000656809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082E2AtanDown ^ 2)) = N3.frac (-1627803020097000656809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1627803020097000656809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082E2AtanH2 = N3.frac (19058346385972107217793409156757236357729944875736999312412309253907532637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_00ce164e2a95ab4c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082E2AtanH3 = N3.frac (9005326372593655479411645677230926801776577062575) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0dafe6b229307581
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1627803020097000656809 : Int) * (9005326372593655479411645677230926801776577062575 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-14658897466267120195146818694935639292905839023862443699641578892823175 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082E2AtanDown ^ 2)) * q11EdgeS003G008082E2AtanH3) = N3.frac (-14658897466267120195146818694935639292905839023862443699641578892823175) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-14658897466267120195146818694935639292905839023862443699641578892823175 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19058346385972107217793409156757236357729944875736999312412309253907532637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G008082E2AtanDown ^ 2)) * q11EdgeS003G008082E2AtanH3)) = N3.frac (19058346385972107217793409156757236357729944875736999312412309253907532637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19058346385972107217793409156757236357729944875736999312412309253907532637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19058346385972107217793409156757236357729944875736999312412309253907532637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G008082E2AtanDown ^ 2)) * q11EdgeS003G008082E2AtanH3)) = q11EdgeS003G008082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082E2AtanDown ^ 2) 2 3 q11EdgeS003G008082E2AtanH3 q11EdgeS003G008082E2AtanH2 q11EdgeS003G008082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_14b768fd69067767 : q11EdgeS003G008082E2AtanH1 = N3.frac (9605949525916153381923643703396614141505327462845882817665827595731723999613271733393369374395547) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G008082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082E2AtanH1_exact : hsum (-q11EdgeS003G008082E2AtanDown ^ 2) 1 5 = q11EdgeS003G008082E2AtanH1 := by
  have hBridge1 : q11EdgeS003G008082E2AtanDown = N3.frac (40346040947) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40346040947 : Int) * (40346040947 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1627803020097000656809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G008082E2AtanDown * q11EdgeS003G008082E2AtanDown) = N3.frac (1627803020097000656809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082E2AtanDown ^ 2) = (q11EdgeS003G008082E2AtanDown * q11EdgeS003G008082E2AtanDown) := pow_two q11EdgeS003G008082E2AtanDown
  have hBridge8 : (q11EdgeS003G008082E2AtanDown ^ 2) = N3.frac (1627803020097000656809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082E2AtanDown ^ 2)) = N3.frac (-1627803020097000656809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1627803020097000656809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082E2AtanH1 = N3.frac (9605949525916153381923643703396614141505327462845882817665827595731723999613271733393369374395547) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_14b768fd69067767
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082E2AtanH2 = N3.frac (19058346385972107217793409156757236357729944875736999312412309253907532637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_00ce164e2a95ab4c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1627803020097000656809 : Int) * (19058346385972107217793409156757236357729944875736999312412309253907532637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-31023233805140153882020634985544813049843331380421671743676533309931403811102623155541603775333 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082E2AtanDown ^ 2)) * q11EdgeS003G008082E2AtanH2) = N3.frac (-31023233805140153882020634985544813049843331380421671743676533309931403811102623155541603775333) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-31023233805140153882020634985544813049843331380421671743676533309931403811102623155541603775333 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9605949525916153381923643703396614141505327462845882817665827595731723999613271733393369374395547 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G008082E2AtanDown ^ 2)) * q11EdgeS003G008082E2AtanH2)) = N3.frac (9605949525916153381923643703396614141505327462845882817665827595731723999613271733393369374395547) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9605949525916153381923643703396614141505327462845882817665827595731723999613271733393369374395547 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9605949525916153381923643703396614141505327462845882817665827595731723999613271733393369374395547 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G008082E2AtanDown ^ 2)) * q11EdgeS003G008082E2AtanH2)) = q11EdgeS003G008082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082E2AtanDown ^ 2) 1 4 q11EdgeS003G008082E2AtanH2 q11EdgeS003G008082E2AtanH1 q11EdgeS003G008082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_76f1ca88a03de0f5 : q11EdgeS003G008082E2AtanH0 = N3.frac (8722152300463254043959833442932545424590049932472355232807182325636744787745783928074608927347529759656443969644074686637) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G008082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082E2AtanH0_exact : hsum (-q11EdgeS003G008082E2AtanDown ^ 2) 0 6 = q11EdgeS003G008082E2AtanH0 := by
  have hBridge1 : q11EdgeS003G008082E2AtanDown = N3.frac (40346040947) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40346040947 : Int) * (40346040947 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1627803020097000656809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G008082E2AtanDown * q11EdgeS003G008082E2AtanDown) = N3.frac (1627803020097000656809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082E2AtanDown ^ 2) = (q11EdgeS003G008082E2AtanDown * q11EdgeS003G008082E2AtanDown) := pow_two q11EdgeS003G008082E2AtanDown
  have hBridge8 : (q11EdgeS003G008082E2AtanDown ^ 2) = N3.frac (1627803020097000656809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082E2AtanDown ^ 2)) = N3.frac (-1627803020097000656809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1627803020097000656809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082E2AtanH0 = N3.frac (8722152300463254043959833442932545424590049932472355232807182325636744787745783928074608927347529759656443969644074686637) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_76f1ca88a03de0f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082E2AtanH1 = N3.frac (9605949525916153381923643703396614141505327462845882817665827595731723999613271733393369374395547) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_14b768fd69067767
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1627803020097000656809 : Int) * (9605949525916153381923643703396614141505327462845882817665827595731723999613271733393369374395547 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-15636593649185666155166489675302372824433048146062220277031219688786472301437497112618757335749132848833853486364829523 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082E2AtanDown ^ 2)) * q11EdgeS003G008082E2AtanH1) = N3.frac (-15636593649185666155166489675302372824433048146062220277031219688786472301437497112618757335749132848833853486364829523) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-15636593649185666155166489675302372824433048146062220277031219688786472301437497112618757335749132848833853486364829523 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8722152300463254043959833442932545424590049932472355232807182325636744787745783928074608927347529759656443969644074686637 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G008082E2AtanDown ^ 2)) * q11EdgeS003G008082E2AtanH1)) = N3.frac (8722152300463254043959833442932545424590049932472355232807182325636744787745783928074608927347529759656443969644074686637) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8722152300463254043959833442932545424590049932472355232807182325636744787745783928074608927347529759656443969644074686637 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8722152300463254043959833442932545424590049932472355232807182325636744787745783928074608927347529759656443969644074686637 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G008082E2AtanDown ^ 2)) * q11EdgeS003G008082E2AtanH1)) = q11EdgeS003G008082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082E2AtanDown ^ 2) 0 5 q11EdgeS003G008082E2AtanH1 q11EdgeS003G008082E2AtanH0 q11EdgeS003G008082E2AtanH1_exact hBridge33
theorem q11EdgeS003G008082E2AtanP0_exact : (q11EdgeS003G008082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G008082E2AtanP0 := by
  have hBridge1 : q11EdgeS003G008082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G008082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2217080cd4b37aba : q11EdgeS003G008082E2AtanP1 = N3.frac (1627803020097000656809) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G008082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082E2AtanP1_exact : (q11EdgeS003G008082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G008082E2AtanP1 := by
  have hBridge1 : q11EdgeS003G008082E2AtanP1 = N3.frac (1627803020097000656809) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2217080cd4b37aba
  have hBridge2 : q11EdgeS003G008082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G008082E2AtanDown = N3.frac (40346040947) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40346040947 : Int) * (40346040947 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1627803020097000656809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G008082E2AtanDown * q11EdgeS003G008082E2AtanDown) = N3.frac (1627803020097000656809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082E2AtanDown ^ 2) = (q11EdgeS003G008082E2AtanDown * q11EdgeS003G008082E2AtanDown) := pow_two q11EdgeS003G008082E2AtanDown
  have hBridge10 : (q11EdgeS003G008082E2AtanDown ^ 2) = N3.frac (1627803020097000656809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1627803020097000656809 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1627803020097000656809 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082E2AtanP0 * (q11EdgeS003G008082E2AtanDown ^ 2)) = N3.frac (1627803020097000656809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1627803020097000656809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1627803020097000656809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082E2AtanP0 * (q11EdgeS003G008082E2AtanDown ^ 2)) = q11EdgeS003G008082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082E2AtanDown ^ 2) 0 q11EdgeS003G008082E2AtanP0 q11EdgeS003G008082E2AtanP1 q11EdgeS003G008082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_46a88de4b45e257a : q11EdgeS003G008082E2AtanP2 = N3.frac (2649742672236916324200756653781377398062481) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G008082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082E2AtanP2_exact : (q11EdgeS003G008082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G008082E2AtanP2 := by
  have hBridge1 : q11EdgeS003G008082E2AtanP2 = N3.frac (2649742672236916324200756653781377398062481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_46a88de4b45e257a
  have hBridge2 : q11EdgeS003G008082E2AtanP1 = N3.frac (1627803020097000656809) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2217080cd4b37aba
  have hBridge3 : q11EdgeS003G008082E2AtanDown = N3.frac (40346040947) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40346040947 : Int) * (40346040947 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1627803020097000656809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G008082E2AtanDown * q11EdgeS003G008082E2AtanDown) = N3.frac (1627803020097000656809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082E2AtanDown ^ 2) = (q11EdgeS003G008082E2AtanDown * q11EdgeS003G008082E2AtanDown) := pow_two q11EdgeS003G008082E2AtanDown
  have hBridge10 : (q11EdgeS003G008082E2AtanDown ^ 2) = N3.frac (1627803020097000656809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1627803020097000656809 : Int) * (1627803020097000656809 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2649742672236916324200756653781377398062481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082E2AtanP1 * (q11EdgeS003G008082E2AtanDown ^ 2)) = N3.frac (2649742672236916324200756653781377398062481) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2649742672236916324200756653781377398062481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2649742672236916324200756653781377398062481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082E2AtanP1 * (q11EdgeS003G008082E2AtanDown ^ 2)) = q11EdgeS003G008082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082E2AtanDown ^ 2) 1 q11EdgeS003G008082E2AtanP1 q11EdgeS003G008082E2AtanP2 q11EdgeS003G008082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_949f31d098fc07a6 : q11EdgeS003G008082E2AtanP3 = N3.frac (4313259124347149327603106460014667925717419341597388101020083129) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G008082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082E2AtanP3_exact : (q11EdgeS003G008082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G008082E2AtanP3 := by
  have hBridge1 : q11EdgeS003G008082E2AtanP3 = N3.frac (4313259124347149327603106460014667925717419341597388101020083129) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_949f31d098fc07a6
  have hBridge2 : q11EdgeS003G008082E2AtanP2 = N3.frac (2649742672236916324200756653781377398062481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_46a88de4b45e257a
  have hBridge3 : q11EdgeS003G008082E2AtanDown = N3.frac (40346040947) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40346040947 : Int) * (40346040947 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1627803020097000656809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G008082E2AtanDown * q11EdgeS003G008082E2AtanDown) = N3.frac (1627803020097000656809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082E2AtanDown ^ 2) = (q11EdgeS003G008082E2AtanDown * q11EdgeS003G008082E2AtanDown) := pow_two q11EdgeS003G008082E2AtanDown
  have hBridge10 : (q11EdgeS003G008082E2AtanDown ^ 2) = N3.frac (1627803020097000656809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2649742672236916324200756653781377398062481 : Int) * (1627803020097000656809 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (4313259124347149327603106460014667925717419341597388101020083129 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082E2AtanP2 * (q11EdgeS003G008082E2AtanDown ^ 2)) = N3.frac (4313259124347149327603106460014667925717419341597388101020083129) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4313259124347149327603106460014667925717419341597388101020083129 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (4313259124347149327603106460014667925717419341597388101020083129 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082E2AtanP2 * (q11EdgeS003G008082E2AtanDown ^ 2)) = q11EdgeS003G008082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082E2AtanDown ^ 2) 2 q11EdgeS003G008082E2AtanP2 q11EdgeS003G008082E2AtanP3 q11EdgeS003G008082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1ab916f0a4738aeb : q11EdgeS003G008082E2AtanP4 = N3.frac (7021136229073234171912391745097689734070124555427255273619983379075078886412779875361) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G008082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082E2AtanP4_exact : (q11EdgeS003G008082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G008082E2AtanP4 := by
  have hBridge1 : q11EdgeS003G008082E2AtanP4 = N3.frac (7021136229073234171912391745097689734070124555427255273619983379075078886412779875361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1ab916f0a4738aeb
  have hBridge2 : q11EdgeS003G008082E2AtanP3 = N3.frac (4313259124347149327603106460014667925717419341597388101020083129) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_949f31d098fc07a6
  have hBridge3 : q11EdgeS003G008082E2AtanDown = N3.frac (40346040947) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40346040947 : Int) * (40346040947 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1627803020097000656809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G008082E2AtanDown * q11EdgeS003G008082E2AtanDown) = N3.frac (1627803020097000656809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082E2AtanDown ^ 2) = (q11EdgeS003G008082E2AtanDown * q11EdgeS003G008082E2AtanDown) := pow_two q11EdgeS003G008082E2AtanDown
  have hBridge10 : (q11EdgeS003G008082E2AtanDown ^ 2) = N3.frac (1627803020097000656809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4313259124347149327603106460014667925717419341597388101020083129 : Int) * (1627803020097000656809 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (7021136229073234171912391745097689734070124555427255273619983379075078886412779875361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082E2AtanP3 * (q11EdgeS003G008082E2AtanDown ^ 2)) = N3.frac (7021136229073234171912391745097689734070124555427255273619983379075078886412779875361) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7021136229073234171912391745097689734070124555427255273619983379075078886412779875361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (7021136229073234171912391745097689734070124555427255273619983379075078886412779875361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082E2AtanP3 * (q11EdgeS003G008082E2AtanDown ^ 2)) = q11EdgeS003G008082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082E2AtanDown ^ 2) 3 q11EdgeS003G008082E2AtanP3 q11EdgeS003G008082E2AtanP4 q11EdgeS003G008082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f980bec9ed1c23f2 : q11EdgeS003G008082E2AtanP5 = N3.frac (11429026758197877211971759654130454763022931253173942151450418163969465616878905926613387344021554155983049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G008082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082E2AtanP5_exact : (q11EdgeS003G008082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G008082E2AtanP5 := by
  have hBridge1 : q11EdgeS003G008082E2AtanP5 = N3.frac (11429026758197877211971759654130454763022931253173942151450418163969465616878905926613387344021554155983049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f980bec9ed1c23f2
  have hBridge2 : q11EdgeS003G008082E2AtanP4 = N3.frac (7021136229073234171912391745097689734070124555427255273619983379075078886412779875361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1ab916f0a4738aeb
  have hBridge3 : q11EdgeS003G008082E2AtanDown = N3.frac (40346040947) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40346040947 : Int) * (40346040947 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1627803020097000656809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G008082E2AtanDown * q11EdgeS003G008082E2AtanDown) = N3.frac (1627803020097000656809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082E2AtanDown ^ 2) = (q11EdgeS003G008082E2AtanDown * q11EdgeS003G008082E2AtanDown) := pow_two q11EdgeS003G008082E2AtanDown
  have hBridge10 : (q11EdgeS003G008082E2AtanDown ^ 2) = N3.frac (1627803020097000656809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7021136229073234171912391745097689734070124555427255273619983379075078886412779875361 : Int) * (1627803020097000656809 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (11429026758197877211971759654130454763022931253173942151450418163969465616878905926613387344021554155983049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082E2AtanP4 * (q11EdgeS003G008082E2AtanDown ^ 2)) = N3.frac (11429026758197877211971759654130454763022931253173942151450418163969465616878905926613387344021554155983049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11429026758197877211971759654130454763022931253173942151450418163969465616878905926613387344021554155983049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (11429026758197877211971759654130454763022931253173942151450418163969465616878905926613387344021554155983049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082E2AtanP4 * (q11EdgeS003G008082E2AtanDown ^ 2)) = q11EdgeS003G008082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082E2AtanDown ^ 2) 4 q11EdgeS003G008082E2AtanP4 q11EdgeS003G008082E2AtanP5 q11EdgeS003G008082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_34892554cc43d82f : q11EdgeS003G008082E2AtanP6 = N3.frac (18604204273763937385469640634458504141632252604952014397322613922186812432844388065095166522526886125585177023591299390070430641) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G008082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082E2AtanP6_exact : (q11EdgeS003G008082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G008082E2AtanP6 := by
  have hBridge1 : q11EdgeS003G008082E2AtanP6 = N3.frac (18604204273763937385469640634458504141632252604952014397322613922186812432844388065095166522526886125585177023591299390070430641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_34892554cc43d82f
  have hBridge2 : q11EdgeS003G008082E2AtanP5 = N3.frac (11429026758197877211971759654130454763022931253173942151450418163969465616878905926613387344021554155983049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f980bec9ed1c23f2
  have hBridge3 : q11EdgeS003G008082E2AtanDown = N3.frac (40346040947) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40346040947 : Int) * (40346040947 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1627803020097000656809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G008082E2AtanDown * q11EdgeS003G008082E2AtanDown) = N3.frac (1627803020097000656809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082E2AtanDown ^ 2) = (q11EdgeS003G008082E2AtanDown * q11EdgeS003G008082E2AtanDown) := pow_two q11EdgeS003G008082E2AtanDown
  have hBridge10 : (q11EdgeS003G008082E2AtanDown ^ 2) = N3.frac (1627803020097000656809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11429026758197877211971759654130454763022931253173942151450418163969465616878905926613387344021554155983049 : Int) * (1627803020097000656809 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (18604204273763937385469640634458504141632252604952014397322613922186812432844388065095166522526886125585177023591299390070430641 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082E2AtanP5 * (q11EdgeS003G008082E2AtanDown ^ 2)) = N3.frac (18604204273763937385469640634458504141632252604952014397322613922186812432844388065095166522526886125585177023591299390070430641) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18604204273763937385469640634458504141632252604952014397322613922186812432844388065095166522526886125585177023591299390070430641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (18604204273763937385469640634458504141632252604952014397322613922186812432844388065095166522526886125585177023591299390070430641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082E2AtanP5 * (q11EdgeS003G008082E2AtanDown ^ 2)) = q11EdgeS003G008082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082E2AtanDown ^ 2) 5 q11EdgeS003G008082E2AtanP5 q11EdgeS003G008082E2AtanP6 q11EdgeS003G008082E2AtanP5_exact hBridge19
def q11EdgeS003G008082E2AtanSeries : QI := ⟨((1382635185943961153202831593238904105400340232680292156376930702104371904877294968446161013218908581800077810720072426210639629178265174287174888851451623653 : Rat) / (45045 * 2 ^ 507)), ((1382635185961131780128030422396157007690066129752995252641629746698191953140105206996892732472889667774028943464741138071691311940270057660328169192845002523 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G008082E2AtanShifted : QI := ⟨((966389424663464529978362268426451970562013022844695145732267849768592056294698538356446482307347936176767117337988355029924714188542366249263432569122176789315677724037589 : Rat) / (4295825958251953125 * 2 ^ 507)), ((193277884933020409713935553618697913667268883135282027543376323681387427324602500269808539390011520339592217720225953877501856808081249360085523901491049566730230719429743 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS003G008082E2AtanPositive : QI := ⟨((372185322548925316115482625772547165847609847673602898186305862028393264916234942420831254255005260702562978226987256435247879897478616250439470531580604343022819078718353 : Rat) / (859165191650390625 * 2 ^ 507)), ((1860926612746264099177728254990508394696386010221555606195659597393837396940877521512517277596144694944941290456477376267641211202448242528374368656362399371393369089289771 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G008082E2AtanValue : QI := ⟨((284193802109 : Rat) / 274877906944), ((568387604219 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_de06074c726e16fb : q11EdgeS003G008082E2AtanSeries.lo = N3.frac (1382635185943961153202831593238904105400340232680292156376930702104371904877294968446161013218908581800077810720072426210639629178265174287174888851451623653) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G008082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_29e4f119a13ee592 : q11EdgeS003G008082E2AtanSeries.hi = N3.frac (1382635185961131780128030422396157007690066129752995252641629746698191953140105206996892732472889667774028943464741138071691311940270057660328169192845002523) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G008082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082E2AtanSeries_exact : atser q11EdgeS003G008082E2AtanRatio = q11EdgeS003G008082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G008082E2AtanRatio q11EdgeS003G008082E2AtanDown q11EdgeS003G008082E2AtanUp q11EdgeS003G008082E2AtanH0 q11EdgeS003G008082E2AtanP6 q11EdgeS003G008082E2AtanSeries
    q11EdgeS003G008082E2AtanDown_exact q11EdgeS003G008082E2AtanUp_exact q11EdgeS003G008082E2AtanH0_exact q11EdgeS003G008082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082E2AtanDown = N3.frac (40346040947) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G008082E2AtanUp = N3.frac (80692081895) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G008082E2AtanH0 = N3.frac (8722152300463254043959833442932545424590049932472355232807182325636744787745783928074608927347529759656443969644074686637) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_76f1ca88a03de0f5
  have hBridge7 : q11EdgeS003G008082E2AtanP6 = N3.frac (18604204273763937385469640634458504141632252604952014397322613922186812432844388065095166522526886125585177023591299390070430641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_34892554cc43d82f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (40346040947 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40346040947 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G008082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (40346040947 : Int) * (8722152300463254043959833442932545424590049932472355232807182325636744787745783928074608927347529759656443969644074686637 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (351904313860460694726466778111856465459447655264304229168368295865834793054180222188712674653775183782399957051671062322982595725239 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G008082E2AtanDown * q11EdgeS003G008082E2AtanH0) = N3.frac (351904313860460694726466778111856465459447655264304229168368295865834793054180222188712674653775183782399957051671062322982595725239) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (40346040947 : Int) * (18604204273763937385469640634458504141632252604952014397322613922186812432844388065095166522526886125585177023591299390070430641 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (750605987415632215566102243863237867270663951015241387844511708473621406198948368553487689969653345531265736530058150184717719855709457027 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G008082E2AtanDown * q11EdgeS003G008082E2AtanP6) = N3.frac (750605987415632215566102243863237867270663951015241387844511708473621406198948368553487689969653345531265736530058150184717719855709457027) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (750605987415632215566102243863237867270663951015241387844511708473621406198948368553487689969653345531265736530058150184717719855709457027 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (750605987415632215566102243863237867270663951015241387844511708473621406198948368553487689969653345531265736530058150184717719855709457027 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G008082E2AtanDown * q11EdgeS003G008082E2AtanP6) / (13 : Rat)) = N3.frac (750605987415632215566102243863237867270663951015241387844511708473621406198948368553487689969653345531265736530058150184717719855709457027) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((351904313860460694726466778111856465459447655264304229168368295865834793054180222188712674653775183782399957051671062322982595725239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (750605987415632215566102243863237867270663951015241387844511708473621406198948368553487689969653345531265736530058150184717719855709457027 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1382635185943961153202831593238904105400340232680292156376930702104371904877294968446161013218908581800077810720072426210639629178265174287174888851451623653 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G008082E2AtanDown * q11EdgeS003G008082E2AtanH0) - ((q11EdgeS003G008082E2AtanDown * q11EdgeS003G008082E2AtanP6) / (13 : Rat))) = N3.frac (1382635185943961153202831593238904105400340232680292156376930702104371904877294968446161013218908581800077810720072426210639629178265174287174888851451623653) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((351904313860460694726466778111856465459447655264304229168368295865834793054180222188712674653775183782399957051671062322982595725239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (750605987415632215566102243863237867270663951015241387844511708473621406198948368553487689969653345531265736530058150184717719855709457027 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1382635185943966354902324383570157978488890204918712342078111237727189667343434690642505971931102657469769300417756957882193782481245954380973488917988820763 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G008082E2AtanDown * q11EdgeS003G008082E2AtanH0) + ((q11EdgeS003G008082E2AtanDown * q11EdgeS003G008082E2AtanP6) / (13 : Rat))) = N3.frac (1382635185943966354902324383570157978488890204918712342078111237727189667343434690642505971931102657469769300417756957882193782481245954380973488917988820763) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((80692081895 : Int) * 549755813888 - (40346040947 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G008082E2AtanUp - q11EdgeS003G008082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1382635185943966354902324383570157978488890204918712342078111237727189667343434690642505971931102657469769300417756957882193782481245954380973488917988820763 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1382635185961131780128030422396157007690066129752995252641629746698191953140105206996892732472889667774028943464741138071691311940270057660328169192845002523 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G008082E2AtanDown * q11EdgeS003G008082E2AtanH0) + ((q11EdgeS003G008082E2AtanDown * q11EdgeS003G008082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G008082E2AtanUp - q11EdgeS003G008082E2AtanDown)) = N3.frac (1382635185961131780128030422396157007690066129752995252641629746698191953140105206996892732472889667774028943464741138071691311940270057660328169192845002523) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G008082E2AtanSeries.lo = N3.frac (1382635185943961153202831593238904105400340232680292156376930702104371904877294968446161013218908581800077810720072426210639629178265174287174888851451623653) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_de06074c726e16fb
  have hBridge52 : q11EdgeS003G008082E2AtanSeries.hi = N3.frac (1382635185961131780128030422396157007690066129752995252641629746698191953140105206996892732472889667774028943464741138071691311940270057660328169192845002523) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_29e4f119a13ee592
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1382635185943961153202831593238904105400340232680292156376930702104371904877294968446161013218908581800077810720072426210639629178265174287174888851451623653 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1382635185943961153202831593238904105400340232680292156376930702104371904877294968446161013218908581800077810720072426210639629178265174287174888851451623653 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G008082E2AtanDown * q11EdgeS003G008082E2AtanH0) - ((q11EdgeS003G008082E2AtanDown * q11EdgeS003G008082E2AtanP6) / (13 : Rat))) = q11EdgeS003G008082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1382635185961131780128030422396157007690066129752995252641629746698191953140105206996892732472889667774028943464741138071691311940270057660328169192845002523 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1382635185961131780128030422396157007690066129752995252641629746698191953140105206996892732472889667774028943464741138071691311940270057660328169192845002523 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G008082E2AtanDown * q11EdgeS003G008082E2AtanH0) + ((q11EdgeS003G008082E2AtanDown * q11EdgeS003G008082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G008082E2AtanUp - q11EdgeS003G008082E2AtanDown)) = q11EdgeS003G008082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e12a1bacd0970936 : q11EdgeS003G008082E2AtanShifted.lo = N3.frac (966389424663464529978362268426451970562013022844695145732267849768592056294698538356446482307347936176767117337988355029924714188542366249263432569122176789315677724037589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G008082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ed38eaea66bcba54 : q11EdgeS003G008082E2AtanShifted.hi = N3.frac (193277884933020409713935553618697913667268883135282027543376323681387427324602500269808539390011520339592217720225953877501856808081249360085523901491049566730230719429743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G008082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082E2AtanShifted_exact : atanS q11EdgeS003G008082E2AtanReduced = q11EdgeS003G008082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G008082E2AtanReduced q11EdgeS003G008082E2AtanRatio q11EdgeS003G008082E2AtanIndex q11EdgeS003G008082E2AtanSeries q11EdgeS003G008082E2AtanShifted
    q11EdgeS003G008082E2AtanIndex_exact q11EdgeS003G008082E2AtanRatio_exact q11EdgeS003G008082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G008082E2AtanSeries.lo = N3.frac (1382635185943961153202831593238904105400340232680292156376930702104371904877294968446161013218908581800077810720072426210639629178265174287174888851451623653) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_de06074c726e16fb
  have hBridge9 : q11EdgeS003G008082E2AtanSeries.hi = N3.frac (1382635185961131780128030422396157007690066129752995252641629746698191953140105206996892732472889667774028943464741138071691311940270057660328169192845002523) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_29e4f119a13ee592
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1382635185943961153202831593238904105400340232680292156376930702104371904877294968446161013218908581800077810720072426210639629178265174287174888851451623653 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (966389424663464529978362268426451970562013022844695145732267849768592056294698538356446482307347936176767117337988355029924714188542366249263432569122176789315677724037589 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS003G008082E2AtanSeries.lo) = N3.frac (966389424663464529978362268426451970562013022844695145732267849768592056294698538356446482307347936176767117337988355029924714188542366249263432569122176789315677724037589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1382635185961131780128030422396157007690066129752995252641629746698191953140105206996892732472889667774028943464741138071691311940270057660328169192845002523 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (193277884933020409713935553618697913667268883135282027543376323681387427324602500269808539390011520339592217720225953877501856808081249360085523901491049566730230719429743 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS003G008082E2AtanSeries.hi) = N3.frac (193277884933020409713935553618697913667268883135282027543376323681387427324602500269808539390011520339592217720225953877501856808081249360085523901491049566730230719429743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G008082E2AtanShifted.lo = N3.frac (966389424663464529978362268426451970562013022844695145732267849768592056294698538356446482307347936176767117337988355029924714188542366249263432569122176789315677724037589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e12a1bacd0970936
  have hBridge21 : q11EdgeS003G008082E2AtanShifted.hi = N3.frac (193277884933020409713935553618697913667268883135282027543376323681387427324602500269808539390011520339592217720225953877501856808081249360085523901491049566730230719429743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ed38eaea66bcba54
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (966389424663464529978362268426451970562013022844695145732267849768592056294698538356446482307347936176767117337988355029924714188542366249263432569122176789315677724037589 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (966389424663464529978362268426451970562013022844695145732267849768592056294698538356446482307347936176767117337988355029924714188542366249263432569122176789315677724037589 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS003G008082E2AtanSeries.lo) = q11EdgeS003G008082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (193277884933020409713935553618697913667268883135282027543376323681387427324602500269808539390011520339592217720225953877501856808081249360085523901491049566730230719429743 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (193277884933020409713935553618697913667268883135282027543376323681387427324602500269808539390011520339592217720225953877501856808081249360085523901491049566730230719429743 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS003G008082E2AtanSeries.hi) = q11EdgeS003G008082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G008082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f939596fc736b263 : q11EdgeS003G008082E2AtanPositive.lo = N3.frac (372185322548925316115482625772547165847609847673602898186305862028393264916234942420831254255005260702562978226987256435247879897478616250439470531580604343022819078718353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G008082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_82549d451b3c3be8 : q11EdgeS003G008082E2AtanPositive.hi = N3.frac (1860926612746264099177728254990508394696386010221555606195659597393837396940877521512517277596144694944941290456477376267641211202448242528374368656362399371393369089289771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G008082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082E2AtanPositive_exact : atanP q11EdgeS003G008082E2AtanMagnitude = q11EdgeS003G008082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G008082E2AtanMagnitude q11EdgeS003G008082E2AtanReduced q11EdgeS003G008082E2AtanShifted q11EdgeS003G008082E2AtanPositive
    q11EdgeS003G008082E2AtanReduced_exact q11EdgeS003G008082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082E2AtanMagnitude = N3.frac (7697611597062689) (4581854900000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4581854900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4581854899999999 rfl
  have hInt7 : (1 : Int) * 4581854900000000 < (7697611597062689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3115756697062688 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G008082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G008082E2AtanShifted.lo = N3.frac (966389424663464529978362268426451970562013022844695145732267849768592056294698538356446482307347936176767117337988355029924714188542366249263432569122176789315677724037589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e12a1bacd0970936
  have hBridge24 : q11EdgeS003G008082E2AtanShifted.hi = N3.frac (193277884933020409713935553618697913667268883135282027543376323681387427324602500269808539390011520339592217720225953877501856808081249360085523901491049566730230719429743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ed38eaea66bcba54
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) - (193277884933020409713935553618697913667268883135282027543376323681387427324602500269808539390011520339592217720225953877501856808081249360085523901491049566730230719429743 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (372185322548925316115482625772547165847609847673602898186305862028393264916234942420831254255005260702562978226987256435247879897478616250439470531580604343022819078718353 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G008082E2AtanShifted.hi) = N3.frac (372185322548925316115482625772547165847609847673602898186305862028393264916234942420831254255005260702562978226987256435247879897478616250439470531580604343022819078718353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (966389424663464529978362268426451970562013022844695145732267849768592056294698538356446482307347936176767117337988355029924714188542366249263432569122176789315677724037589 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1860926612746264099177728254990508394696386010221555606195659597393837396940877521512517277596144694944941290456477376267641211202448242528374368656362399371393369089289771 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G008082E2AtanShifted.lo) = N3.frac (1860926612746264099177728254990508394696386010221555606195659597393837396940877521512517277596144694944941290456477376267641211202448242528374368656362399371393369089289771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G008082E2AtanPositive.lo = N3.frac (372185322548925316115482625772547165847609847673602898186305862028393264916234942420831254255005260702562978226987256435247879897478616250439470531580604343022819078718353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f939596fc736b263
  have hBridge46 : q11EdgeS003G008082E2AtanPositive.hi = N3.frac (1860926612746264099177728254990508394696386010221555606195659597393837396940877521512517277596144694944941290456477376267641211202448242528374368656362399371393369089289771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_82549d451b3c3be8
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (372185322548925316115482625772547165847609847673602898186305862028393264916234942420831254255005260702562978226987256435247879897478616250439470531580604343022819078718353 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (372185322548925316115482625772547165847609847673602898186305862028393264916234942420831254255005260702562978226987256435247879897478616250439470531580604343022819078718353 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G008082E2AtanShifted.hi) = q11EdgeS003G008082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1860926612746264099177728254990508394696386010221555606195659597393837396940877521512517277596144694944941290456477376267641211202448242528374368656362399371393369089289771 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1860926612746264099177728254990508394696386010221555606195659597393837396940877521512517277596144694944941290456477376267641211202448242528374368656362399371393369089289771 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G008082E2AtanShifted.lo) = q11EdgeS003G008082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G008082E2AtanValue_exact : atanI q11EdgeS003G008082E2AtanArgument = q11EdgeS003G008082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G008082E2AtanArgument q11EdgeS003G008082E2AtanMagnitude q11EdgeS003G008082E2AtanPositive q11EdgeS003G008082E2AtanValue
    q11EdgeS003G008082E2AtanMagnitude_exact q11EdgeS003G008082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082E2AtanArgument = N3.frac (7697611597062689) (4581854900000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4581854900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4581854899999999 rfl
  have hInt7 : (0 : Int) * 4581854900000000 ≤ (7697611597062689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7697611597062689 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G008082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G008082E2AtanPositive.lo = N3.frac (372185322548925316115482625772547165847609847673602898186305862028393264916234942420831254255005260702562978226987256435247879897478616250439470531580604343022819078718353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f939596fc736b263
  have hBridge10 : q11EdgeS003G008082E2AtanPositive.hi = N3.frac (1860926612746264099177728254990508394696386010221555606195659597393837396940877521512517277596144694944941290456477376267641211202448242528374368656362399371393369089289771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_82549d451b3c3be8
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1136775208436 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (372185322548925316115482625772547165847609847673602898186305862028393264916234942420831254255005260702562978226987256435247879897478616250439470531580604343022819078718353 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 179117372032110223757060477952044926727196516027118917185044774996766702321611288981731990288660887113479042957809424164854340502518443992035866590047673553964986875772928 rfl
  have hInt13 : (372185322548925316115482625772547165847609847673602898186305862028393264916234942420831254255005260702562978226987256435247879897478616250439470531580604343022819078718353 : Int) * 1099511627776 < ((1136775208436 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 180867686397288483603154682921000004453464228513920764070509081633824964814737747455565132047326302239210631569841804835658821902533820485716046313427526446035013124227071 rfl
  have hBridge14 : (rdn q11EdgeS003G008082E2AtanPositive.lo) = N3.frac (1136775208436) 1099511627776 := root129_rdn_cert (1136775208436 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1136775208438 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1860926612746264099177728254990508394696386010221555606195659597393837396940877521512517277596144694944941290456477376267641211202448242528374368656362399371393369089289771 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 896132309759519057286187793606375508016811171236728500894679063734392536113608827100482268111397627813377227463972700317472550886923248355884003500410416577758799956279295 rfl
  have hInt17 : (1860926612746264099177728254990508394696386010221555606195659597393837396940877521512517277596144694944941290456477376267641211202448242528374368656362399371393369089289771 : Int) * 1099511627776 ≤ (1136775208438 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 903792982387474479514888010758849147886492551468469905383090219418565799568136355086003343568538318950071145174283444685093261138338074032875561016965583422241200043720704 rfl
  have hBridge18 : (rup q11EdgeS003G008082E2AtanPositive.hi) = N3.frac (1136775208438) 1099511627776 := root129_rup_cert (1136775208438 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G008082E2AtanValue.lo = N3.frac (284193802109) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G008082E2AtanValue.hi = N3.frac (568387604219) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1136775208436 : Int) * 274877906944 = (284193802109 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G008082E2AtanPositive.lo) = q11EdgeS003G008082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1136775208438 : Int) * 549755813888 = (568387604219 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G008082E2AtanPositive.hi) = q11EdgeS003G008082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G008082E2 : EV := ⟨⟨((-501835715479 : Rat) / 1099511627776), ((-501835715477 : Rat) / 1099511627776)⟩, ⟨((-1788110060279 : Rat) / 2199023255552), ((-1788110060273 : Rat) / 2199023255552)⟩, ⟨((284193802109 : Rat) / 274877906944), ((568387604219 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G008082E2AtU_exact : edge q11EdgeS003G008082E2U q11EdgeS003G008082Y = q11EdgeS003G008082E2 := by
  refine q11Edge082_exact q11EdgeS003G008082E2U q11EdgeS003G008082Y q11EdgeS003G008082E2LogArgument q11EdgeS003G008082E2AtanArgument q11EdgeS003G008082E2LogValue q11EdgeS003G008082E2AtanValue q11EdgeS003G008082E2
    q11EdgeS003G008082E2LogArgument_exact q11EdgeS003G008082E2AtanArgument_exact q11EdgeS003G008082E2LogValue_exact q11EdgeS003G008082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082E2U = N3.frac (7697611597062689) (20200162032805000) := rfl
  have hBridge5 : q11EdgeS003G008082Y = N3.frac (916370980000) (4040032406561) := rfl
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
  have hInt17 : 0 < (20200162032805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20200162032804999 rfl
  have hInt18 : (0 : Int) * 20200162032805000 ≤ (7697611597062689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7697611597062689 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G008082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (4040032406561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4040032406560 rfl
  have hInt22 : (0 : Int) * 4040032406561 ≤ (916370980000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 916370980000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G008082E2LogValue.lo = N3.frac (-1788110060279) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G008082E2LogValue.hi = N3.frac (-1788110060273) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1788110060279 : Int) * (2199023255552 : Int) = (-1788110060279 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082E2LogValue.lo) = N3.frac (-1788110060279) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1788110060273 : Int) * (2199023255552 : Int) = (-1788110060273 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082E2LogValue.hi) = N3.frac (-1788110060273) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G008082E2AtanValue.lo = N3.frac (284193802109) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G008082E2AtanValue.hi = N3.frac (568387604219) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1788110060279 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3987133315831 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082E2LogValue.lo) - (1 : Rat)) = N3.frac (-3987133315831) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (44420626076056757322383360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7697611597062689 : Int) * (-3987133315831 : Int) * (44420626076056757322383360000 : Int) = (-30691403650975718692543129559 : Int) * 20200162032805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082E2LogValue.lo) - (1 : Rat))) = N3.frac (-30691403650975718692543129559) (44420626076056757322383360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (34703614121919341658112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (916370980000 : Int) * (284193802109 : Int) * (34703614121919341658112 : Int) = (8138342279642199900625 : Int) * 4040032406561 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G008082Y * q11EdgeS003G008082E2AtanValue.lo) = N3.frac (8138342279642199900625) (34703614121919341658112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (44420626076056757322383360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (34703614121919341658112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (44420626076056757322383360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-30691403650975718692543129559 : Int) * 34703614121919341658112 + (8138342279642199900625 : Int) * 44420626076056757322383360000) * (44420626076056757322383360000 : Int) = (-20274325533033702819743129559 : Int) * 44420626076056757322383360000 * 34703614121919341658112 := rfl
  have hBridge57 : ((q11EdgeS003G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082E2AtanValue.lo)) = N3.frac (-20274325533033702819743129559) (44420626076056757322383360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1788110060273 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3987133315825 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082E2LogValue.hi) - (1 : Rat)) = N3.frac (-3987133315825) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1776825043042270292895334400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7697611597062689 : Int) * (-3987133315825 : Int) * (1776825043042270292895334400 : Int) = (-1227656146037181320918430137 : Int) * 20200162032805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082E2LogValue.hi) - (1 : Rat))) = N3.frac (-1227656146037181320918430137) (1776825043042270292895334400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (69407228243838683316224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (916370980000 : Int) * (568387604219 : Int) * (69407228243838683316224 : Int) = (16276684559313036394375 : Int) * 4040032406561 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G008082Y * q11EdgeS003G008082E2AtanValue.hi) = N3.frac (16276684559313036394375) (69407228243838683316224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1776825043042270292895334400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (69407228243838683316224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1776825043042270292895334400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1227656146037181320918430137 : Int) * 69407228243838683316224 + (16276684559313036394375 : Int) * 1776825043042270292895334400) * (1776825043042270292895334400 : Int) = (-810973021318767589222430137 : Int) * 1776825043042270292895334400 * 69407228243838683316224 := rfl
  have hBridge77 : ((q11EdgeS003G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082E2AtanValue.hi)) = N3.frac (-810973021318767589222430137) (1776825043042270292895334400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (44420626076056757322383360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-501835715479 : Int) * 44420626076056757322383360000 ≤ (-20274325533033702819743129559 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16661635086516235515478409216 rfl
  have hInt80 : (-20274325533033702819743129559 : Int) * 1099511627776 < ((-501835715479 : Int)+1) * 44420626076056757322383360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27758990989540521806904950783 rfl
  have hBridge81 : (rdn ((q11EdgeS003G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082E2AtanValue.lo))) = N3.frac (-501835715479) 1099511627776 := root129_rdn_cert (-501835715479 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1776825043042270292895334400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-501835715477 : Int)-1) * 1776825043042270292895334400 < (-810973021318767589222430137 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1726956028409284728757157887 rfl
  have hInt84 : (-810973021318767589222430137 : Int) * 1099511627776 ≤ (-501835715477 : Int) * 1776825043042270292895334400 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49869014632985564138176512 rfl
  have hBridge85 : (rup ((q11EdgeS003G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082E2AtanValue.hi))) = N3.frac (-501835715477) 1099511627776 := root129_rup_cert (-501835715477 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G008082E2.g.lo = N3.frac (-501835715479) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-501835715479 : Int) * 1099511627776 = (-501835715479 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082E2AtanValue.lo))) = q11EdgeS003G008082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G008082E2.g.hi = N3.frac (-501835715477) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-501835715477 : Int) * 1099511627776 = (-501835715477 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082E2AtanValue.hi))) = q11EdgeS003G008082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G008082E2.l.lo = N3.frac (-1788110060279) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1788110060279 : Int) * 2199023255552 = (-1788110060279 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082E2LogValue.lo) = q11EdgeS003G008082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G008082E2.l.hi = N3.frac (-1788110060273) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1788110060273 : Int) * 2199023255552 = (-1788110060273 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082E2LogValue.hi) = q11EdgeS003G008082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G008082E2.a.lo = N3.frac (284193802109) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (284193802109 : Int) * 274877906944 = (284193802109 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G008082E2AtanValue.lo = q11EdgeS003G008082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G008082E2.a.hi = N3.frac (568387604219) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (568387604219 : Int) * 549755813888 = (568387604219 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G008082E2AtanValue.hi = q11EdgeS003G008082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G008082E2_exact : edge (q11EdgeS003G008082X - 2) q11EdgeS003G008082Y = q11EdgeS003G008082E2 := by
  rw [q11EdgeS003G008082E2U_exact]
  exact q11EdgeS003G008082E2AtU_exact

end Li2Lean.P0.Q11Data
end
