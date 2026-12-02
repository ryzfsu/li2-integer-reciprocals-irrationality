/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G022.Coordinates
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
def q11EdgeS003G022082E2U : Rat := ((1810193008817477255729 : Rat) / 5103156446461967605000)
def q11EdgeS003G022082E2LogArgument : Rat := ((5981612333627692876610096549298216863321441 : Rat) / 26042205717066336838811277728069436025000000)
def q11EdgeS003G022082E2AtanArgument : Rat := ((1810193008817477255729 : Rat) / 1644631753450000000000)
theorem q11EdgeS003G022082E2U_exact : q11EdgeS003G022082X - 2 = q11EdgeS003G022082E2U := by
  have hBridge1 : q11EdgeS003G022082X = N3.frac (12016505901741412465729) (5103156446461967605000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12016505901741412465729 : Int) * 1 - (2 : Int) * 5103156446461967605000) * (5103156446461967605000 : Int) = (1810193008817477255729 : Int) * 5103156446461967605000 * 1 := rfl
  have hBridge7 : (q11EdgeS003G022082X - (2 : Rat)) = N3.frac (1810193008817477255729) (5103156446461967605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G022082E2U = N3.frac (1810193008817477255729) (5103156446461967605000) := rfl
  have hInt9 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1810193008817477255729 : Int) * 5103156446461967605000 = (1810193008817477255729 : Int) * 5103156446461967605000 := rfl
  have hBridge12 : (q11EdgeS003G022082X - (2 : Rat)) = q11EdgeS003G022082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G022082E2LogArgument_exact : q11EdgeS003G022082E2U ^ 2 + q11EdgeS003G022082Y ^ 2 = q11EdgeS003G022082E2LogArgument := by
  have hBridge1 : q11EdgeS003G022082E2U = N3.frac (1810193008817477255729) (5103156446461967605000) := rfl
  have hInt2 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1810193008817477255729 : Int) * (1810193008817477255729 : Int) * (26042205717066336838811277728069436025000000 : Int) = (3276798729171671289707596549298216863321441 : Int) * 5103156446461967605000 * 5103156446461967605000 := rfl
  have hBridge6 : (q11EdgeS003G022082E2U * q11EdgeS003G022082E2U) = N3.frac (3276798729171671289707596549298216863321441) (26042205717066336838811277728069436025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082E2U ^ 2) = (q11EdgeS003G022082E2U * q11EdgeS003G022082E2U) := pow_two q11EdgeS003G022082E2U
  have hBridge8 : (q11EdgeS003G022082E2U ^ 2) = N3.frac (3276798729171671289707596549298216863321441) (26042205717066336838811277728069436025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082Y = N3.frac (328926350690000000) (1020631289292393521) := rfl
  have hInt10 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1041688228682653473552451109122777441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (328926350690000000 : Int) * (328926350690000000 : Int) * (1041688228682653473552451109122777441 : Int) = (108192544178240863476100000000000000 : Int) * 1020631289292393521 * 1020631289292393521 := rfl
  have hBridge14 : (q11EdgeS003G022082Y * q11EdgeS003G022082Y) = N3.frac (108192544178240863476100000000000000) (1041688228682653473552451109122777441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G022082Y ^ 2) = (q11EdgeS003G022082Y * q11EdgeS003G022082Y) := pow_two q11EdgeS003G022082Y
  have hBridge16 : (q11EdgeS003G022082Y ^ 2) = N3.frac (108192544178240863476100000000000000) (1041688228682653473552451109122777441) := hBridge15.trans hBridge14
  have hInt17 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1041688228682653473552451109122777441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3276798729171671289707596549298216863321441 : Int) * 1041688228682653473552451109122777441 + (108192544178240863476100000000000000 : Int) * 26042205717066336838811277728069436025000000) * (26042205717066336838811277728069436025000000 : Int) = (5981612333627692876610096549298216863321441 : Int) * 26042205717066336838811277728069436025000000 * 1041688228682653473552451109122777441 := rfl
  have hBridge21 : ((q11EdgeS003G022082E2U ^ 2) + (q11EdgeS003G022082Y ^ 2)) = N3.frac (5981612333627692876610096549298216863321441) (26042205717066336838811277728069436025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G022082E2LogArgument = N3.frac (5981612333627692876610096549298216863321441) (26042205717066336838811277728069436025000000) := rfl
  have hInt23 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5981612333627692876610096549298216863321441 : Int) * 26042205717066336838811277728069436025000000 = (5981612333627692876610096549298216863321441 : Int) * 26042205717066336838811277728069436025000000 := rfl
  have hBridge26 : ((q11EdgeS003G022082E2U ^ 2) + (q11EdgeS003G022082Y ^ 2)) = q11EdgeS003G022082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G022082E2AtanArgument_exact : q11EdgeS003G022082E2U / q11EdgeS003G022082Y = q11EdgeS003G022082E2AtanArgument := by
  have hBridge1 : q11EdgeS003G022082E2U = N3.frac (1810193008817477255729) (5103156446461967605000) := rfl
  have hBridge2 : q11EdgeS003G022082Y = N3.frac (328926350690000000) (1020631289292393521) := rfl
  have hInt3 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (328926350690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1810193008817477255729 : Int) * 1020631289292393521 * (1644631753450000000000 : Int) = (1810193008817477255729 : Int) * 5103156446461967605000 * (328926350690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G022082E2U / q11EdgeS003G022082Y) = N3.frac (1810193008817477255729) (1644631753450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G022082E2AtanArgument = N3.frac (1810193008817477255729) (1644631753450000000000) := rfl
  have hInt10 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1810193008817477255729 : Int) * 1644631753450000000000 = (1810193008817477255729 : Int) * 1644631753450000000000 := rfl
  have hBridge13 : (q11EdgeS003G022082E2U / q11EdgeS003G022082Y) = q11EdgeS003G022082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G022082E2LogK : Int := -2
def q11EdgeS003G022082E2LogDown : Rat := ((126272950631 : Rat) / 137438953472)
def q11EdgeS003G022082E2LogUp : Rat := ((1010183605049 : Rat) / 1099511627776)
def q11EdgeS003G022082E2LogY : Rat := ((-11166002841 : Rat) / 263711904103)
theorem q11EdgeS003G022082E2LogK_exact : logRed q11EdgeS003G022082E2LogArgument = q11EdgeS003G022082E2LogK := by
  have hBridge1 : q11EdgeS003G022082E2LogArgument = N3.frac (5981612333627692876610096549298216863321441) (26042205717066336838811277728069436025000000) := rfl
  have hInt2 : (26042205717066336838811277728069436025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9473262810980879070729133729283541911071839 : Int) * 5981612333627692876610096549298216863321441 + (2175905769484227400516705568430783142228876 : Int) * 26042205717066336838811277728069436025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G022082E2LogArgument.num = (5981612333627692876610096549298216863321441 : Int) ∧ q11EdgeS003G022082E2LogArgument.den = (26042205717066336838811277728069436025000000 : Nat) := N3.canonical hInt2 (-9473262810980879070729133729283541911071839) (2175905769484227400516705568430783142228876) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5981612333627692876610096549298216863321441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5981612333627692876610096549298216863321441 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5981612333627692876610096549298216863321441 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26042205717066336838811277728069436025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26042205717066336838811277728069436025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26042205717066336838811277728069436025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6510551429266584209702819432017359006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5981612333627692876610096549298216863321441 : Int) * 4 * (6510551429266584209702819432017359006250000 : Int) = (5981612333627692876610096549298216863321441 : Int) * 26042205717066336838811277728069436025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G022082E2LogArgument / pow2z (-2 : Int)) = N3.frac (5981612333627692876610096549298216863321441) (6510551429266584209702819432017359006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (6510551429266584209702819432017359006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6510551429266584209702819432017359006249999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (5981612333627692876610096549298216863321441 : Int) * 3 ≤ (4 : Int) * 6510551429266584209702819432017359006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8097368716183258208980988080174785435035677 rfl
  have hBridge43 : (q11EdgeS003G022082E2LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (6510551429266584209702819432017359006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6510551429266584209702819432017359006249999 rfl
  have hInt46 : (2 : Int) * 6510551429266584209702819432017359006250000 ≤ (5981612333627692876610096549298216863321441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4923734142349910210424650783859932577464323 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G022082E2LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (142 : Int) - 144 = -2 := rfl
  have he : (Nat.log2 q11EdgeS003G022082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G022082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5981612333627692876610096549298216863321441 : Int) - (Nat.log2 26042205717066336838811277728069436025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS003G022082E2LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS003G022082E2LogDown_exact : rdn (q11EdgeS003G022082E2LogArgument / pow2z q11EdgeS003G022082E2LogK) = q11EdgeS003G022082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS003G022082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G022082E2LogK]
  have hBridge9 : pow2z q11EdgeS003G022082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G022082E2LogArgument = N3.frac (5981612333627692876610096549298216863321441) (26042205717066336838811277728069436025000000) := rfl
  have hInt11 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6510551429266584209702819432017359006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5981612333627692876610096549298216863321441 : Int) * 4 * (6510551429266584209702819432017359006250000 : Int) = (5981612333627692876610096549298216863321441 : Int) * 26042205717066336838811277728069436025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS003G022082E2LogArgument / pow2z q11EdgeS003G022082E2LogK) = N3.frac (5981612333627692876610096549298216863321441) (6510551429266584209702819432017359006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6510551429266584209702819432017359006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1010183605048 : Int) * 6510551429266584209702819432017359006250000 ≤ (5981612333627692876610096549298216863321441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5055566314501019230319577595134740281945216 rfl
  have hInt19 : (5981612333627692876610096549298216863321441 : Int) * 1099511627776 < ((1010183605048 : Int)+1) * 6510551429266584209702819432017359006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1454985114765564979383241836882618724304783 rfl
  have hBridge20 : (rdn (q11EdgeS003G022082E2LogArgument / pow2z q11EdgeS003G022082E2LogK)) = N3.frac (1010183605048) 1099511627776 := root129_rdn_cert (1010183605048 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS003G022082E2LogDown = N3.frac (126272950631) (137438953472) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1010183605048 : Int) * 137438953472 = (126272950631 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS003G022082E2LogArgument / pow2z q11EdgeS003G022082E2LogK)) = q11EdgeS003G022082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS003G022082E2LogUp_exact : rup (q11EdgeS003G022082E2LogArgument / pow2z q11EdgeS003G022082E2LogK) = q11EdgeS003G022082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS003G022082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G022082E2LogK]
  have hBridge16 : pow2z q11EdgeS003G022082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS003G022082E2LogArgument = N3.frac (5981612333627692876610096549298216863321441) (26042205717066336838811277728069436025000000) := rfl
  have hInt18 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6510551429266584209702819432017359006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5981612333627692876610096549298216863321441 : Int) * 4 * (6510551429266584209702819432017359006250000 : Int) = (5981612333627692876610096549298216863321441 : Int) * 26042205717066336838811277728069436025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G022082E2LogArgument / pow2z q11EdgeS003G022082E2LogK) = N3.frac (5981612333627692876610096549298216863321441) (6510551429266584209702819432017359006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6510551429266584209702819432017359006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1010183605049 : Int)-1) * 6510551429266584209702819432017359006250000 < (5981612333627692876610096549298216863321441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5055566314501019230319577595134740281945215 rfl
  have hInt26 : (5981612333627692876610096549298216863321441 : Int) * 1099511627776 ≤ (1010183605049 : Int) * 6510551429266584209702819432017359006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1454985114765564979383241836882618724304784 rfl
  have hBridge27 : (rup (q11EdgeS003G022082E2LogArgument / pow2z q11EdgeS003G022082E2LogK)) = N3.frac (1010183605049) 1099511627776 := root129_rup_cert (1010183605049 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS003G022082E2LogUp = N3.frac (1010183605049) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1010183605049 : Int) * 1099511627776 = (1010183605049 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS003G022082E2LogArgument / pow2z q11EdgeS003G022082E2LogK)) = q11EdgeS003G022082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS003G022082E2LogY_exact : logCoordinate q11EdgeS003G022082E2LogDown = q11EdgeS003G022082E2LogY := by
  have hBridge1 : q11EdgeS003G022082E2LogDown = N3.frac (126272950631) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((126272950631 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-11166002841 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS003G022082E2LogDown - (1 : Rat)) = N3.frac (-11166002841) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((126272950631 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (263711904103 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS003G022082E2LogDown + (1 : Rat)) = N3.frac (263711904103) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (263711904103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (263711904103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-11166002841 : Int) * 137438953472 * (263711904103 : Int) = (-11166002841 : Int) * 137438953472 * (263711904103 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G022082E2LogDown - (1 : Rat)) / (q11EdgeS003G022082E2LogDown + (1 : Rat))) = N3.frac (-11166002841) (263711904103) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G022082E2LogDown = ((q11EdgeS003G022082E2LogDown - (1 : Rat)) / (q11EdgeS003G022082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G022082E2LogDown = N3.frac (-11166002841) (263711904103) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G022082E2LogY = N3.frac (-11166002841) (263711904103) := rfl
  have hInt23 : (263711904103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (263711904103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-11166002841 : Int) * 263711904103 = (-11166002841 : Int) * 263711904103 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G022082E2LogDown = q11EdgeS003G022082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G022082E2LogH0 : Rat := ((89519938164336999031874410985138305733848403339474710951749129469321259319004108983743521861523368570867732370318164 : Rat) / 89466414936977277817212878034800809079810565752158886508241848655807021035939656462850341306495560234716277088162695)
def q11EdgeS003G022082E2LogH1 : Rat := ((1287858294672710559298288786367116275081192483603993118628243486137175277665393332757652060247 : Rat) / 3859418021701225485361206622553457226072834731448971849398941924416193958449762736472096926565)
def q11EdgeS003G022082E2LogH2 : Rat := ((3704483481923732266785494387354004677533222950147633115913573891306144 : Rat) / 18498695201526795337216971101982022606345581833259872278252010618069095)
def q11EdgeS003G022082E2LogH3 : Rat := ((53274290499746359228114569171716976002972704855 : Rat) / 372399992275059044171947619415678538286434481837)
def q11EdgeS003G022082E2LogH4 : Rat := ((766105768596935531222228 : Rat) / 6884852868197356955226291)
def q11EdgeS003G022082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G022082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G022082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G022082E2LogP1 : Rat := ((124679619445220071281 : Rat) / 69543968365629868234609)
def q11EdgeS003G022082E2LogP2 : Rat := ((15545007505004898915156755749458720980961 : Rat) / 4836363536039727846388930122281539458265382881)
def q11EdgeS003G022082E2LogP3 : Rat := ((1938145619997100739317218691378863154196242066169546663881041 : Rat) / 336339912755032642494854020036036774660828760604724950513672920328529)
def q11EdgeS003G022082E2LogP4 : Rat := ((241647258330658632370756276752945147764688705729787254417745537527951822124483521 : Rat) / 23390412252734699911280040136687619551956574129993768784236011663128448233028865069527860161)
def q11EdgeS003G022082E2LogP5 : Rat := ((30128488208647303881881016699201841707024491398470775211652094994769185402350746746254885074929860401 : Rat) / 1626662089763223233040234146087287437814737559130161572877124521014673109744357390233642569209010186085750492512049)
def q11EdgeS003G022082E2LogP6 : Rat := ((3756408444313946021212866800268657487309518511838036214863357478626702624249572855665452879362220199374602692808599243681 : Rat) / 113124536912062969637767614336295731785514013886199184956677350341163249563809540456682301296474354397217385775987235275939301577291303841)
theorem q11EdgeS003G022082E2LogH6_exact : hsum (q11EdgeS003G022082E2LogY ^ 2) 6 0 = q11EdgeS003G022082E2LogH6 := by
  have hBridge1 : q11EdgeS003G022082E2LogY = N3.frac (-11166002841) (263711904103) := rfl
  have hInt2 : (263711904103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (263711904103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (69543968365629868234609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11166002841 : Int) * (-11166002841 : Int) * (69543968365629868234609 : Int) = (124679619445220071281 : Int) * 263711904103 * 263711904103 := rfl
  have hBridge6 : (q11EdgeS003G022082E2LogY * q11EdgeS003G022082E2LogY) = N3.frac (124679619445220071281) (69543968365629868234609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082E2LogY ^ 2) = (q11EdgeS003G022082E2LogY * q11EdgeS003G022082E2LogY) := pow_two q11EdgeS003G022082E2LogY
  have hBridge8 : (q11EdgeS003G022082E2LogY ^ 2) = N3.frac (124679619445220071281) (69543968365629868234609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G022082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G022082E2LogH5_exact : hsum (q11EdgeS003G022082E2LogY ^ 2) 5 1 = q11EdgeS003G022082E2LogH5 := by
  have hBridge1 : q11EdgeS003G022082E2LogY = N3.frac (-11166002841) (263711904103) := rfl
  have hInt2 : (263711904103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (263711904103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (69543968365629868234609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11166002841 : Int) * (-11166002841 : Int) * (69543968365629868234609 : Int) = (124679619445220071281 : Int) * 263711904103 * 263711904103 := rfl
  have hBridge6 : (q11EdgeS003G022082E2LogY * q11EdgeS003G022082E2LogY) = N3.frac (124679619445220071281) (69543968365629868234609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082E2LogY ^ 2) = (q11EdgeS003G022082E2LogY * q11EdgeS003G022082E2LogY) := pow_two q11EdgeS003G022082E2LogY
  have hBridge8 : (q11EdgeS003G022082E2LogY ^ 2) = N3.frac (124679619445220071281) (69543968365629868234609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (69543968365629868234609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124679619445220071281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 69543968365629868234609 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G022082E2LogY ^ 2) * q11EdgeS003G022082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G022082E2LogY ^ 2) * q11EdgeS003G022082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G022082E2LogY ^ 2) * q11EdgeS003G022082E2LogH6)) = q11EdgeS003G022082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082E2LogY ^ 2) 5 0 q11EdgeS003G022082E2LogH6 q11EdgeS003G022082E2LogH5 q11EdgeS003G022082E2LogH6_exact hBridge32
theorem q11EdgeS003G022082E2LogH4_exact : hsum (q11EdgeS003G022082E2LogY ^ 2) 4 2 = q11EdgeS003G022082E2LogH4 := by
  have hBridge1 : q11EdgeS003G022082E2LogY = N3.frac (-11166002841) (263711904103) := rfl
  have hInt2 : (263711904103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (263711904103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (69543968365629868234609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11166002841 : Int) * (-11166002841 : Int) * (69543968365629868234609 : Int) = (124679619445220071281 : Int) * 263711904103 * 263711904103 := rfl
  have hBridge6 : (q11EdgeS003G022082E2LogY * q11EdgeS003G022082E2LogY) = N3.frac (124679619445220071281) (69543968365629868234609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082E2LogY ^ 2) = (q11EdgeS003G022082E2LogY * q11EdgeS003G022082E2LogY) := pow_two q11EdgeS003G022082E2LogY
  have hBridge8 : (q11EdgeS003G022082E2LogY ^ 2) = N3.frac (124679619445220071281) (69543968365629868234609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082E2LogH4 = N3.frac (766105768596935531222228) (6884852868197356955226291) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (69543968365629868234609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (764983652021928550580699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124679619445220071281 : Int) * (1 : Int) * (764983652021928550580699 : Int) = (124679619445220071281 : Int) * 69543968365629868234609 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G022082E2LogY ^ 2) * q11EdgeS003G022082E2LogH5) = N3.frac (124679619445220071281) (764983652021928550580699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (764983652021928550580699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6884852868197356955226291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 764983652021928550580699 + (124679619445220071281 : Int) * 9) * (6884852868197356955226291 : Int) = (766105768596935531222228 : Int) * 9 * 764983652021928550580699 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G022082E2LogY ^ 2) * q11EdgeS003G022082E2LogH5)) = N3.frac (766105768596935531222228) (6884852868197356955226291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6884852868197356955226291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6884852868197356955226291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (766105768596935531222228 : Int) * 6884852868197356955226291 = (766105768596935531222228 : Int) * 6884852868197356955226291 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G022082E2LogY ^ 2) * q11EdgeS003G022082E2LogH5)) = q11EdgeS003G022082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082E2LogY ^ 2) 4 1 q11EdgeS003G022082E2LogH5 q11EdgeS003G022082E2LogH4 q11EdgeS003G022082E2LogH5_exact hBridge32
theorem q11EdgeS003G022082E2LogH3_exact : hsum (q11EdgeS003G022082E2LogY ^ 2) 3 3 = q11EdgeS003G022082E2LogH3 := by
  have hBridge1 : q11EdgeS003G022082E2LogY = N3.frac (-11166002841) (263711904103) := rfl
  have hInt2 : (263711904103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (263711904103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (69543968365629868234609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11166002841 : Int) * (-11166002841 : Int) * (69543968365629868234609 : Int) = (124679619445220071281 : Int) * 263711904103 * 263711904103 := rfl
  have hBridge6 : (q11EdgeS003G022082E2LogY * q11EdgeS003G022082E2LogY) = N3.frac (124679619445220071281) (69543968365629868234609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082E2LogY ^ 2) = (q11EdgeS003G022082E2LogY * q11EdgeS003G022082E2LogY) := pow_two q11EdgeS003G022082E2LogY
  have hBridge8 : (q11EdgeS003G022082E2LogY ^ 2) = N3.frac (124679619445220071281) (69543968365629868234609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082E2LogH3 = N3.frac (53274290499746359228114569171716976002972704855) (372399992275059044171947619415678538286434481837) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082E2LogH4 = N3.frac (766105768596935531222228) (6884852868197356955226291) := rfl
  have hInt19 : (69543968365629868234609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6884852868197356955226291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53199998896437006310278231345096934040919211691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124679619445220071281 : Int) * (766105768596935531222228 : Int) * (53199998896437006310278231345096934040919211691 : Int) = (10613086187050416833762546660005994579070452 : Int) * 69543968365629868234609 * 6884852868197356955226291 := rfl
  have hBridge23 : ((q11EdgeS003G022082E2LogY ^ 2) * q11EdgeS003G022082E2LogH4) = N3.frac (10613086187050416833762546660005994579070452) (53199998896437006310278231345096934040919211691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53199998896437006310278231345096934040919211691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (372399992275059044171947619415678538286434481837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53199998896437006310278231345096934040919211691 + (10613086187050416833762546660005994579070452 : Int) * 7) * (372399992275059044171947619415678538286434481837 : Int) = (53274290499746359228114569171716976002972704855 : Int) * 7 * 53199998896437006310278231345096934040919211691 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G022082E2LogY ^ 2) * q11EdgeS003G022082E2LogH4)) = N3.frac (53274290499746359228114569171716976002972704855) (372399992275059044171947619415678538286434481837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (372399992275059044171947619415678538286434481837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (372399992275059044171947619415678538286434481837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53274290499746359228114569171716976002972704855 : Int) * 372399992275059044171947619415678538286434481837 = (53274290499746359228114569171716976002972704855 : Int) * 372399992275059044171947619415678538286434481837 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G022082E2LogY ^ 2) * q11EdgeS003G022082E2LogH4)) = q11EdgeS003G022082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082E2LogY ^ 2) 3 2 q11EdgeS003G022082E2LogH4 q11EdgeS003G022082E2LogH3 q11EdgeS003G022082E2LogH4_exact hBridge32
theorem q11EdgeS003G022082E2LogH2_exact : hsum (q11EdgeS003G022082E2LogY ^ 2) 2 4 = q11EdgeS003G022082E2LogH2 := by
  have hBridge1 : q11EdgeS003G022082E2LogY = N3.frac (-11166002841) (263711904103) := rfl
  have hInt2 : (263711904103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (263711904103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (69543968365629868234609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11166002841 : Int) * (-11166002841 : Int) * (69543968365629868234609 : Int) = (124679619445220071281 : Int) * 263711904103 * 263711904103 := rfl
  have hBridge6 : (q11EdgeS003G022082E2LogY * q11EdgeS003G022082E2LogY) = N3.frac (124679619445220071281) (69543968365629868234609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082E2LogY ^ 2) = (q11EdgeS003G022082E2LogY * q11EdgeS003G022082E2LogY) := pow_two q11EdgeS003G022082E2LogY
  have hBridge8 : (q11EdgeS003G022082E2LogY ^ 2) = N3.frac (124679619445220071281) (69543968365629868234609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082E2LogH2 = N3.frac (3704483481923732266785494387354004677533222950147633115913573891306144) (18498695201526795337216971101982022606345581833259872278252010618069095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082E2LogH3 = N3.frac (53274290499746359228114569171716976002972704855) (372399992275059044171947619415678538286434481837) := rfl
  have hInt19 : (69543968365629868234609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (372399992275059044171947619415678538286434481837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3699739040305359067443394220396404521269116366651974455650402123613819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124679619445220071281 : Int) * (53274290499746359228114569171716976002972704855 : Int) * (3699739040305359067443394220396404521269116366651974455650402123613819 : Int) = (948888323674639868420033391520031252821316699131732052634353538465 : Int) * 69543968365629868234609 * 372399992275059044171947619415678538286434481837 := rfl
  have hBridge23 : ((q11EdgeS003G022082E2LogY ^ 2) * q11EdgeS003G022082E2LogH3) = N3.frac (948888323674639868420033391520031252821316699131732052634353538465) (3699739040305359067443394220396404521269116366651974455650402123613819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3699739040305359067443394220396404521269116366651974455650402123613819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18498695201526795337216971101982022606345581833259872278252010618069095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3699739040305359067443394220396404521269116366651974455650402123613819 + (948888323674639868420033391520031252821316699131732052634353538465 : Int) * 5) * (18498695201526795337216971101982022606345581833259872278252010618069095 : Int) = (3704483481923732266785494387354004677533222950147633115913573891306144 : Int) * 5 * 3699739040305359067443394220396404521269116366651974455650402123613819 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G022082E2LogY ^ 2) * q11EdgeS003G022082E2LogH3)) = N3.frac (3704483481923732266785494387354004677533222950147633115913573891306144) (18498695201526795337216971101982022606345581833259872278252010618069095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18498695201526795337216971101982022606345581833259872278252010618069095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18498695201526795337216971101982022606345581833259872278252010618069095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3704483481923732266785494387354004677533222950147633115913573891306144 : Int) * 18498695201526795337216971101982022606345581833259872278252010618069095 = (3704483481923732266785494387354004677533222950147633115913573891306144 : Int) * 18498695201526795337216971101982022606345581833259872278252010618069095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G022082E2LogY ^ 2) * q11EdgeS003G022082E2LogH3)) = q11EdgeS003G022082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082E2LogY ^ 2) 2 3 q11EdgeS003G022082E2LogH3 q11EdgeS003G022082E2LogH2 q11EdgeS003G022082E2LogH3_exact hBridge32
theorem q11EdgeS003G022082E2LogH1_exact : hsum (q11EdgeS003G022082E2LogY ^ 2) 1 5 = q11EdgeS003G022082E2LogH1 := by
  have hBridge1 : q11EdgeS003G022082E2LogY = N3.frac (-11166002841) (263711904103) := rfl
  have hInt2 : (263711904103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (263711904103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (69543968365629868234609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11166002841 : Int) * (-11166002841 : Int) * (69543968365629868234609 : Int) = (124679619445220071281 : Int) * 263711904103 * 263711904103 := rfl
  have hBridge6 : (q11EdgeS003G022082E2LogY * q11EdgeS003G022082E2LogY) = N3.frac (124679619445220071281) (69543968365629868234609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082E2LogY ^ 2) = (q11EdgeS003G022082E2LogY * q11EdgeS003G022082E2LogY) := pow_two q11EdgeS003G022082E2LogY
  have hBridge8 : (q11EdgeS003G022082E2LogY ^ 2) = N3.frac (124679619445220071281) (69543968365629868234609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082E2LogH1 = N3.frac (1287858294672710559298288786367116275081192483603993118628243486137175277665393332757652060247) (3859418021701225485361206622553457226072834731448971849398941924416193958449762736472096926565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082E2LogH2 = N3.frac (3704483481923732266785494387354004677533222950147633115913573891306144) (18498695201526795337216971101982022606345581833259872278252010618069095) := rfl
  have hInt19 : (69543968365629868234609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18498695201526795337216971101982022606345581833259872278252010618069095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1286472673900408495120402207517819075357611577149657283132980641472064652816587578824032308855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124679619445220071281 : Int) * (3704483481923732266785494387354004677533222950147633115913573891306144 : Int) * (1286472673900408495120402207517819075357611577149657283132980641472064652816587578824032308855 : Int) = (461873590767354725962192949765733241193635484778611831754281555036874949601917977873250464 : Int) * 69543968365629868234609 * 18498695201526795337216971101982022606345581833259872278252010618069095 := rfl
  have hBridge23 : ((q11EdgeS003G022082E2LogY ^ 2) * q11EdgeS003G022082E2LogH2) = N3.frac (461873590767354725962192949765733241193635484778611831754281555036874949601917977873250464) (1286472673900408495120402207517819075357611577149657283132980641472064652816587578824032308855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1286472673900408495120402207517819075357611577149657283132980641472064652816587578824032308855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3859418021701225485361206622553457226072834731448971849398941924416193958449762736472096926565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1286472673900408495120402207517819075357611577149657283132980641472064652816587578824032308855 + (461873590767354725962192949765733241193635484778611831754281555036874949601917977873250464 : Int) * 3) * (3859418021701225485361206622553457226072834731448971849398941924416193958449762736472096926565 : Int) = (1287858294672710559298288786367116275081192483603993118628243486137175277665393332757652060247 : Int) * 3 * 1286472673900408495120402207517819075357611577149657283132980641472064652816587578824032308855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G022082E2LogY ^ 2) * q11EdgeS003G022082E2LogH2)) = N3.frac (1287858294672710559298288786367116275081192483603993118628243486137175277665393332757652060247) (3859418021701225485361206622553457226072834731448971849398941924416193958449762736472096926565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3859418021701225485361206622553457226072834731448971849398941924416193958449762736472096926565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3859418021701225485361206622553457226072834731448971849398941924416193958449762736472096926565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1287858294672710559298288786367116275081192483603993118628243486137175277665393332757652060247 : Int) * 3859418021701225485361206622553457226072834731448971849398941924416193958449762736472096926565 = (1287858294672710559298288786367116275081192483603993118628243486137175277665393332757652060247 : Int) * 3859418021701225485361206622553457226072834731448971849398941924416193958449762736472096926565 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G022082E2LogY ^ 2) * q11EdgeS003G022082E2LogH2)) = q11EdgeS003G022082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082E2LogY ^ 2) 1 4 q11EdgeS003G022082E2LogH2 q11EdgeS003G022082E2LogH1 q11EdgeS003G022082E2LogH2_exact hBridge32
theorem q11EdgeS003G022082E2LogH0_exact : hsum (q11EdgeS003G022082E2LogY ^ 2) 0 6 = q11EdgeS003G022082E2LogH0 := by
  have hBridge1 : q11EdgeS003G022082E2LogY = N3.frac (-11166002841) (263711904103) := rfl
  have hInt2 : (263711904103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (263711904103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (69543968365629868234609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11166002841 : Int) * (-11166002841 : Int) * (69543968365629868234609 : Int) = (124679619445220071281 : Int) * 263711904103 * 263711904103 := rfl
  have hBridge6 : (q11EdgeS003G022082E2LogY * q11EdgeS003G022082E2LogY) = N3.frac (124679619445220071281) (69543968365629868234609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082E2LogY ^ 2) = (q11EdgeS003G022082E2LogY * q11EdgeS003G022082E2LogY) := pow_two q11EdgeS003G022082E2LogY
  have hBridge8 : (q11EdgeS003G022082E2LogY ^ 2) = N3.frac (124679619445220071281) (69543968365629868234609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082E2LogH0 = N3.frac (89519938164336999031874410985138305733848403339474710951749129469321259319004108983743521861523368570867732370318164) (89466414936977277817212878034800809079810565752158886508241848655807021035939656462850341306495560234716277088162695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082E2LogH1 = N3.frac (1287858294672710559298288786367116275081192483603993118628243486137175277665393332757652060247) (3859418021701225485361206622553457226072834731448971849398941924416193958449762736472096926565) := rfl
  have hInt19 : (69543968365629868234609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3859418021701225485361206622553457226072834731448971849398941924416193958449762736472096926565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (89466414936977277817212878034800809079810565752158886508241848655807021035939656462850341306495560234716277088162695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124679619445220071281 : Int) * (1287858294672710559298288786367116275081192483603993118628243486137175277665393332757652060247 : Int) * (89466414936977277817212878034800809079810565752158886508241848655807021035939656462850341306495560234716277088162695 : Int) = (53523227359721214661532950337496654037837587315824443507280813514238283064452520893180555027808336151455282155469 : Int) * 69543968365629868234609 * 3859418021701225485361206622553457226072834731448971849398941924416193958449762736472096926565 := rfl
  have hBridge23 : ((q11EdgeS003G022082E2LogY ^ 2) * q11EdgeS003G022082E2LogH1) = N3.frac (53523227359721214661532950337496654037837587315824443507280813514238283064452520893180555027808336151455282155469) (89466414936977277817212878034800809079810565752158886508241848655807021035939656462850341306495560234716277088162695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (89466414936977277817212878034800809079810565752158886508241848655807021035939656462850341306495560234716277088162695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (89466414936977277817212878034800809079810565752158886508241848655807021035939656462850341306495560234716277088162695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 89466414936977277817212878034800809079810565752158886508241848655807021035939656462850341306495560234716277088162695 + (53523227359721214661532950337496654037837587315824443507280813514238283064452520893180555027808336151455282155469 : Int) * 1) * (89466414936977277817212878034800809079810565752158886508241848655807021035939656462850341306495560234716277088162695 : Int) = (89519938164336999031874410985138305733848403339474710951749129469321259319004108983743521861523368570867732370318164 : Int) * 1 * 89466414936977277817212878034800809079810565752158886508241848655807021035939656462850341306495560234716277088162695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G022082E2LogY ^ 2) * q11EdgeS003G022082E2LogH1)) = N3.frac (89519938164336999031874410985138305733848403339474710951749129469321259319004108983743521861523368570867732370318164) (89466414936977277817212878034800809079810565752158886508241848655807021035939656462850341306495560234716277088162695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (89466414936977277817212878034800809079810565752158886508241848655807021035939656462850341306495560234716277088162695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89466414936977277817212878034800809079810565752158886508241848655807021035939656462850341306495560234716277088162695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (89519938164336999031874410985138305733848403339474710951749129469321259319004108983743521861523368570867732370318164 : Int) * 89466414936977277817212878034800809079810565752158886508241848655807021035939656462850341306495560234716277088162695 = (89519938164336999031874410985138305733848403339474710951749129469321259319004108983743521861523368570867732370318164 : Int) * 89466414936977277817212878034800809079810565752158886508241848655807021035939656462850341306495560234716277088162695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G022082E2LogY ^ 2) * q11EdgeS003G022082E2LogH1)) = q11EdgeS003G022082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082E2LogY ^ 2) 0 5 q11EdgeS003G022082E2LogH1 q11EdgeS003G022082E2LogH0 q11EdgeS003G022082E2LogH1_exact hBridge32
theorem q11EdgeS003G022082E2LogP0_exact : (q11EdgeS003G022082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G022082E2LogP0 := by
  have hBridge1 : q11EdgeS003G022082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G022082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G022082E2LogP1_exact : (q11EdgeS003G022082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G022082E2LogP1 := by
  have hBridge1 : q11EdgeS003G022082E2LogP1 = N3.frac (124679619445220071281) (69543968365629868234609) := rfl
  have hBridge2 : q11EdgeS003G022082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G022082E2LogY = N3.frac (-11166002841) (263711904103) := rfl
  have hInt4 : (263711904103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263711904103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (69543968365629868234609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11166002841 : Int) * (-11166002841 : Int) * (69543968365629868234609 : Int) = (124679619445220071281 : Int) * 263711904103 * 263711904103 := rfl
  have hBridge8 : (q11EdgeS003G022082E2LogY * q11EdgeS003G022082E2LogY) = N3.frac (124679619445220071281) (69543968365629868234609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082E2LogY ^ 2) = (q11EdgeS003G022082E2LogY * q11EdgeS003G022082E2LogY) := pow_two q11EdgeS003G022082E2LogY
  have hBridge10 : (q11EdgeS003G022082E2LogY ^ 2) = N3.frac (124679619445220071281) (69543968365629868234609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (69543968365629868234609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (69543968365629868234609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (124679619445220071281 : Int) * (69543968365629868234609 : Int) = (124679619445220071281 : Int) * 1 * 69543968365629868234609 := rfl
  have hBridge15 : (q11EdgeS003G022082E2LogP0 * (q11EdgeS003G022082E2LogY ^ 2)) = N3.frac (124679619445220071281) (69543968365629868234609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (69543968365629868234609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (69543968365629868234609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (124679619445220071281 : Int) * 69543968365629868234609 = (124679619445220071281 : Int) * 69543968365629868234609 := rfl
  have hBridge19 : (q11EdgeS003G022082E2LogP0 * (q11EdgeS003G022082E2LogY ^ 2)) = q11EdgeS003G022082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082E2LogY ^ 2) 0 q11EdgeS003G022082E2LogP0 q11EdgeS003G022082E2LogP1 q11EdgeS003G022082E2LogP0_exact hBridge19
theorem q11EdgeS003G022082E2LogP2_exact : (q11EdgeS003G022082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G022082E2LogP2 := by
  have hBridge1 : q11EdgeS003G022082E2LogP2 = N3.frac (15545007505004898915156755749458720980961) (4836363536039727846388930122281539458265382881) := rfl
  have hBridge2 : q11EdgeS003G022082E2LogP1 = N3.frac (124679619445220071281) (69543968365629868234609) := rfl
  have hBridge3 : q11EdgeS003G022082E2LogY = N3.frac (-11166002841) (263711904103) := rfl
  have hInt4 : (263711904103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263711904103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (69543968365629868234609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11166002841 : Int) * (-11166002841 : Int) * (69543968365629868234609 : Int) = (124679619445220071281 : Int) * 263711904103 * 263711904103 := rfl
  have hBridge8 : (q11EdgeS003G022082E2LogY * q11EdgeS003G022082E2LogY) = N3.frac (124679619445220071281) (69543968365629868234609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082E2LogY ^ 2) = (q11EdgeS003G022082E2LogY * q11EdgeS003G022082E2LogY) := pow_two q11EdgeS003G022082E2LogY
  have hBridge10 : (q11EdgeS003G022082E2LogY ^ 2) = N3.frac (124679619445220071281) (69543968365629868234609) := hBridge9.trans hBridge8
  have hInt11 : (69543968365629868234609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (69543968365629868234609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4836363536039727846388930122281539458265382881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (124679619445220071281 : Int) * (124679619445220071281 : Int) * (4836363536039727846388930122281539458265382881 : Int) = (15545007505004898915156755749458720980961 : Int) * 69543968365629868234609 * 69543968365629868234609 := rfl
  have hBridge15 : (q11EdgeS003G022082E2LogP1 * (q11EdgeS003G022082E2LogY ^ 2)) = N3.frac (15545007505004898915156755749458720980961) (4836363536039727846388930122281539458265382881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4836363536039727846388930122281539458265382881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4836363536039727846388930122281539458265382881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15545007505004898915156755749458720980961 : Int) * 4836363536039727846388930122281539458265382881 = (15545007505004898915156755749458720980961 : Int) * 4836363536039727846388930122281539458265382881 := rfl
  have hBridge19 : (q11EdgeS003G022082E2LogP1 * (q11EdgeS003G022082E2LogY ^ 2)) = q11EdgeS003G022082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082E2LogY ^ 2) 1 q11EdgeS003G022082E2LogP1 q11EdgeS003G022082E2LogP2 q11EdgeS003G022082E2LogP1_exact hBridge19
theorem q11EdgeS003G022082E2LogP3_exact : (q11EdgeS003G022082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G022082E2LogP3 := by
  have hBridge1 : q11EdgeS003G022082E2LogP3 = N3.frac (1938145619997100739317218691378863154196242066169546663881041) (336339912755032642494854020036036774660828760604724950513672920328529) := rfl
  have hBridge2 : q11EdgeS003G022082E2LogP2 = N3.frac (15545007505004898915156755749458720980961) (4836363536039727846388930122281539458265382881) := rfl
  have hBridge3 : q11EdgeS003G022082E2LogY = N3.frac (-11166002841) (263711904103) := rfl
  have hInt4 : (263711904103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263711904103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (69543968365629868234609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11166002841 : Int) * (-11166002841 : Int) * (69543968365629868234609 : Int) = (124679619445220071281 : Int) * 263711904103 * 263711904103 := rfl
  have hBridge8 : (q11EdgeS003G022082E2LogY * q11EdgeS003G022082E2LogY) = N3.frac (124679619445220071281) (69543968365629868234609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082E2LogY ^ 2) = (q11EdgeS003G022082E2LogY * q11EdgeS003G022082E2LogY) := pow_two q11EdgeS003G022082E2LogY
  have hBridge10 : (q11EdgeS003G022082E2LogY ^ 2) = N3.frac (124679619445220071281) (69543968365629868234609) := hBridge9.trans hBridge8
  have hInt11 : (4836363536039727846388930122281539458265382881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (69543968365629868234609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (336339912755032642494854020036036774660828760604724950513672920328529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15545007505004898915156755749458720980961 : Int) * (124679619445220071281 : Int) * (336339912755032642494854020036036774660828760604724950513672920328529 : Int) = (1938145619997100739317218691378863154196242066169546663881041 : Int) * 4836363536039727846388930122281539458265382881 * 69543968365629868234609 := rfl
  have hBridge15 : (q11EdgeS003G022082E2LogP2 * (q11EdgeS003G022082E2LogY ^ 2)) = N3.frac (1938145619997100739317218691378863154196242066169546663881041) (336339912755032642494854020036036774660828760604724950513672920328529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (336339912755032642494854020036036774660828760604724950513672920328529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (336339912755032642494854020036036774660828760604724950513672920328529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1938145619997100739317218691378863154196242066169546663881041 : Int) * 336339912755032642494854020036036774660828760604724950513672920328529 = (1938145619997100739317218691378863154196242066169546663881041 : Int) * 336339912755032642494854020036036774660828760604724950513672920328529 := rfl
  have hBridge19 : (q11EdgeS003G022082E2LogP2 * (q11EdgeS003G022082E2LogY ^ 2)) = q11EdgeS003G022082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082E2LogY ^ 2) 2 q11EdgeS003G022082E2LogP2 q11EdgeS003G022082E2LogP3 q11EdgeS003G022082E2LogP2_exact hBridge19
theorem q11EdgeS003G022082E2LogP4_exact : (q11EdgeS003G022082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G022082E2LogP4 := by
  have hBridge1 : q11EdgeS003G022082E2LogP4 = N3.frac (241647258330658632370756276752945147764688705729787254417745537527951822124483521) (23390412252734699911280040136687619551956574129993768784236011663128448233028865069527860161) := rfl
  have hBridge2 : q11EdgeS003G022082E2LogP3 = N3.frac (1938145619997100739317218691378863154196242066169546663881041) (336339912755032642494854020036036774660828760604724950513672920328529) := rfl
  have hBridge3 : q11EdgeS003G022082E2LogY = N3.frac (-11166002841) (263711904103) := rfl
  have hInt4 : (263711904103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263711904103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (69543968365629868234609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11166002841 : Int) * (-11166002841 : Int) * (69543968365629868234609 : Int) = (124679619445220071281 : Int) * 263711904103 * 263711904103 := rfl
  have hBridge8 : (q11EdgeS003G022082E2LogY * q11EdgeS003G022082E2LogY) = N3.frac (124679619445220071281) (69543968365629868234609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082E2LogY ^ 2) = (q11EdgeS003G022082E2LogY * q11EdgeS003G022082E2LogY) := pow_two q11EdgeS003G022082E2LogY
  have hBridge10 : (q11EdgeS003G022082E2LogY ^ 2) = N3.frac (124679619445220071281) (69543968365629868234609) := hBridge9.trans hBridge8
  have hInt11 : (336339912755032642494854020036036774660828760604724950513672920328529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (69543968365629868234609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23390412252734699911280040136687619551956574129993768784236011663128448233028865069527860161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1938145619997100739317218691378863154196242066169546663881041 : Int) * (124679619445220071281 : Int) * (23390412252734699911280040136687619551956574129993768784236011663128448233028865069527860161 : Int) = (241647258330658632370756276752945147764688705729787254417745537527951822124483521 : Int) * 336339912755032642494854020036036774660828760604724950513672920328529 * 69543968365629868234609 := rfl
  have hBridge15 : (q11EdgeS003G022082E2LogP3 * (q11EdgeS003G022082E2LogY ^ 2)) = N3.frac (241647258330658632370756276752945147764688705729787254417745537527951822124483521) (23390412252734699911280040136687619551956574129993768784236011663128448233028865069527860161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23390412252734699911280040136687619551956574129993768784236011663128448233028865069527860161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23390412252734699911280040136687619551956574129993768784236011663128448233028865069527860161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (241647258330658632370756276752945147764688705729787254417745537527951822124483521 : Int) * 23390412252734699911280040136687619551956574129993768784236011663128448233028865069527860161 = (241647258330658632370756276752945147764688705729787254417745537527951822124483521 : Int) * 23390412252734699911280040136687619551956574129993768784236011663128448233028865069527860161 := rfl
  have hBridge19 : (q11EdgeS003G022082E2LogP3 * (q11EdgeS003G022082E2LogY ^ 2)) = q11EdgeS003G022082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082E2LogY ^ 2) 3 q11EdgeS003G022082E2LogP3 q11EdgeS003G022082E2LogP4 q11EdgeS003G022082E2LogP3_exact hBridge19
theorem q11EdgeS003G022082E2LogP5_exact : (q11EdgeS003G022082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G022082E2LogP5 := by
  have hBridge1 : q11EdgeS003G022082E2LogP5 = N3.frac (30128488208647303881881016699201841707024491398470775211652094994769185402350746746254885074929860401) (1626662089763223233040234146087287437814737559130161572877124521014673109744357390233642569209010186085750492512049) := rfl
  have hBridge2 : q11EdgeS003G022082E2LogP4 = N3.frac (241647258330658632370756276752945147764688705729787254417745537527951822124483521) (23390412252734699911280040136687619551956574129993768784236011663128448233028865069527860161) := rfl
  have hBridge3 : q11EdgeS003G022082E2LogY = N3.frac (-11166002841) (263711904103) := rfl
  have hInt4 : (263711904103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263711904103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (69543968365629868234609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11166002841 : Int) * (-11166002841 : Int) * (69543968365629868234609 : Int) = (124679619445220071281 : Int) * 263711904103 * 263711904103 := rfl
  have hBridge8 : (q11EdgeS003G022082E2LogY * q11EdgeS003G022082E2LogY) = N3.frac (124679619445220071281) (69543968365629868234609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082E2LogY ^ 2) = (q11EdgeS003G022082E2LogY * q11EdgeS003G022082E2LogY) := pow_two q11EdgeS003G022082E2LogY
  have hBridge10 : (q11EdgeS003G022082E2LogY ^ 2) = N3.frac (124679619445220071281) (69543968365629868234609) := hBridge9.trans hBridge8
  have hInt11 : (23390412252734699911280040136687619551956574129993768784236011663128448233028865069527860161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (69543968365629868234609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1626662089763223233040234146087287437814737559130161572877124521014673109744357390233642569209010186085750492512049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (241647258330658632370756276752945147764688705729787254417745537527951822124483521 : Int) * (124679619445220071281 : Int) * (1626662089763223233040234146087287437814737559130161572877124521014673109744357390233642569209010186085750492512049 : Int) = (30128488208647303881881016699201841707024491398470775211652094994769185402350746746254885074929860401 : Int) * 23390412252734699911280040136687619551956574129993768784236011663128448233028865069527860161 * 69543968365629868234609 := rfl
  have hBridge15 : (q11EdgeS003G022082E2LogP4 * (q11EdgeS003G022082E2LogY ^ 2)) = N3.frac (30128488208647303881881016699201841707024491398470775211652094994769185402350746746254885074929860401) (1626662089763223233040234146087287437814737559130161572877124521014673109744357390233642569209010186085750492512049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1626662089763223233040234146087287437814737559130161572877124521014673109744357390233642569209010186085750492512049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1626662089763223233040234146087287437814737559130161572877124521014673109744357390233642569209010186085750492512049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30128488208647303881881016699201841707024491398470775211652094994769185402350746746254885074929860401 : Int) * 1626662089763223233040234146087287437814737559130161572877124521014673109744357390233642569209010186085750492512049 = (30128488208647303881881016699201841707024491398470775211652094994769185402350746746254885074929860401 : Int) * 1626662089763223233040234146087287437814737559130161572877124521014673109744357390233642569209010186085750492512049 := rfl
  have hBridge19 : (q11EdgeS003G022082E2LogP4 * (q11EdgeS003G022082E2LogY ^ 2)) = q11EdgeS003G022082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082E2LogY ^ 2) 4 q11EdgeS003G022082E2LogP4 q11EdgeS003G022082E2LogP5 q11EdgeS003G022082E2LogP4_exact hBridge19
theorem q11EdgeS003G022082E2LogP6_exact : (q11EdgeS003G022082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G022082E2LogP6 := by
  have hBridge1 : q11EdgeS003G022082E2LogP6 = N3.frac (3756408444313946021212866800268657487309518511838036214863357478626702624249572855665452879362220199374602692808599243681) (113124536912062969637767614336295731785514013886199184956677350341163249563809540456682301296474354397217385775987235275939301577291303841) := rfl
  have hBridge2 : q11EdgeS003G022082E2LogP5 = N3.frac (30128488208647303881881016699201841707024491398470775211652094994769185402350746746254885074929860401) (1626662089763223233040234146087287437814737559130161572877124521014673109744357390233642569209010186085750492512049) := rfl
  have hBridge3 : q11EdgeS003G022082E2LogY = N3.frac (-11166002841) (263711904103) := rfl
  have hInt4 : (263711904103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (263711904103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (69543968365629868234609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11166002841 : Int) * (-11166002841 : Int) * (69543968365629868234609 : Int) = (124679619445220071281 : Int) * 263711904103 * 263711904103 := rfl
  have hBridge8 : (q11EdgeS003G022082E2LogY * q11EdgeS003G022082E2LogY) = N3.frac (124679619445220071281) (69543968365629868234609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082E2LogY ^ 2) = (q11EdgeS003G022082E2LogY * q11EdgeS003G022082E2LogY) := pow_two q11EdgeS003G022082E2LogY
  have hBridge10 : (q11EdgeS003G022082E2LogY ^ 2) = N3.frac (124679619445220071281) (69543968365629868234609) := hBridge9.trans hBridge8
  have hInt11 : (1626662089763223233040234146087287437814737559130161572877124521014673109744357390233642569209010186085750492512049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (69543968365629868234609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (113124536912062969637767614336295731785514013886199184956677350341163249563809540456682301296474354397217385775987235275939301577291303841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30128488208647303881881016699201841707024491398470775211652094994769185402350746746254885074929860401 : Int) * (124679619445220071281 : Int) * (113124536912062969637767614336295731785514013886199184956677350341163249563809540456682301296474354397217385775987235275939301577291303841 : Int) = (3756408444313946021212866800268657487309518511838036214863357478626702624249572855665452879362220199374602692808599243681 : Int) * 1626662089763223233040234146087287437814737559130161572877124521014673109744357390233642569209010186085750492512049 * 69543968365629868234609 := rfl
  have hBridge15 : (q11EdgeS003G022082E2LogP5 * (q11EdgeS003G022082E2LogY ^ 2)) = N3.frac (3756408444313946021212866800268657487309518511838036214863357478626702624249572855665452879362220199374602692808599243681) (113124536912062969637767614336295731785514013886199184956677350341163249563809540456682301296474354397217385775987235275939301577291303841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (113124536912062969637767614336295731785514013886199184956677350341163249563809540456682301296474354397217385775987235275939301577291303841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (113124536912062969637767614336295731785514013886199184956677350341163249563809540456682301296474354397217385775987235275939301577291303841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3756408444313946021212866800268657487309518511838036214863357478626702624249572855665452879362220199374602692808599243681 : Int) * 113124536912062969637767614336295731785514013886199184956677350341163249563809540456682301296474354397217385775987235275939301577291303841 = (3756408444313946021212866800268657487309518511838036214863357478626702624249572855665452879362220199374602692808599243681 : Int) * 113124536912062969637767614336295731785514013886199184956677350341163249563809540456682301296474354397217385775987235275939301577291303841 := rfl
  have hBridge19 : (q11EdgeS003G022082E2LogP5 * (q11EdgeS003G022082E2LogY ^ 2)) = q11EdgeS003G022082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082E2LogY ^ 2) 5 q11EdgeS003G022082E2LogP5 q11EdgeS003G022082E2LogP6 q11EdgeS003G022082E2LogP5_exact hBridge19
def q11EdgeS003G022082E2LogPositive : QI := ⟨((-1617412793295 : Rat) / 1099511627776), ((-1617412793293 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G022082E2LogPositive_exact : logPos q11EdgeS003G022082E2LogArgument q11EdgeS003G022082E2LogK = q11EdgeS003G022082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G022082E2LogArgument q11EdgeS003G022082E2LogK q11EdgeS003G022082E2LogDown q11EdgeS003G022082E2LogUp q11EdgeS003G022082E2LogY q11EdgeS003G022082E2LogH0 q11EdgeS003G022082E2LogP6 q11EdgeS003G022082E2LogPositive
    q11EdgeS003G022082E2LogDown_exact q11EdgeS003G022082E2LogUp_exact q11EdgeS003G022082E2LogY_exact q11EdgeS003G022082E2LogH0_exact q11EdgeS003G022082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082E2LogDown = N3.frac (126272950631) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G022082E2LogUp = N3.frac (1010183605049) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G022082E2LogY = N3.frac (-11166002841) (263711904103) := rfl
  have hBridge7 : q11EdgeS003G022082E2LogH0 = N3.frac (89519938164336999031874410985138305733848403339474710951749129469321259319004108983743521861523368570867732370318164) (89466414936977277817212878034800809079810565752158886508241848655807021035939656462850341306495560234716277088162695) := rfl
  have hBridge8 : q11EdgeS003G022082E2LogP6 = N3.frac (3756408444313946021212866800268657487309518511838036214863357478626702624249572855665452879362220199374602692808599243681) (113124536912062969637767614336295731785514013886199184956677350341163249563809540456682301296474354397217385775987235275939301577291303841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (126272950631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126272950630 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G022082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (263711904103 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263711904102 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-11166002841 : Int) * 1 < (0 : Int) * 263711904103 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11166002840 rfl
  have hBridge16 : q11EdgeS003G022082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G022082E2LogY) = N3.frac (11166002841) (263711904103) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-11166002841) (263711904103))
  have hInt18 : (263711904103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (89466414936977277817212878034800809079810565752158886508241848655807021035939656462850341306495560234716277088162695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23593358636299358676422831655050026060761815589039500344080734911851620585503822401625953388659376911612759034886736700302037585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-11166002841 : Int) * (89519938164336999031874410985138305733848403339474710951749129469321259319004108983743521861523368570867732370318164 : Int) * (23593358636299358676422831655050026060761815589039500344080734911851620585503822401625953388659376911612759034886736700302037585 : Int) = (-999579883869131256071323922615255930602077861551888509934884593573718003897697606203153787921115542050199209482200283297903924 : Int) * 263711904103 * 89466414936977277817212878034800809079810565752158886508241848655807021035939656462850341306495560234716277088162695 := rfl
  have hBridge22 : (q11EdgeS003G022082E2LogY * q11EdgeS003G022082E2LogH0) = N3.frac (-999579883869131256071323922615255930602077861551888509934884593573718003897697606203153787921115542050199209482200283297903924) (23593358636299358676422831655050026060761815589039500344080734911851620585503822401625953388659376911612759034886736700302037585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (23593358636299358676422831655050026060761815589039500344080734911851620585503822401625953388659376911612759034886736700302037585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23593358636299358676422831655050026060761815589039500344080734911851620585503822401625953388659376911612759034886736700302037585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-999579883869131256071323922615255930602077861551888509934884593573718003897697606203153787921115542050199209482200283297903924 : Int) * (23593358636299358676422831655050026060761815589039500344080734911851620585503822401625953388659376911612759034886736700302037585 : Int) = (-1999159767738262512142647845230511861204155723103777019869769187147436007795395212406307575842231084100398418964400566595807848 : Int) * 1 * 23593358636299358676422831655050026060761815589039500344080734911851620585503822401625953388659376911612759034886736700302037585 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G022082E2LogY * q11EdgeS003G022082E2LogH0)) = N3.frac (-1999159767738262512142647845230511861204155723103777019869769187147436007795395212406307575842231084100398418964400566595807848) (23593358636299358676422831655050026060761815589039500344080734911851620585503822401625953388659376911612759034886736700302037585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (263711904103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (113124536912062969637767614336295731785514013886199184956677350341163249563809540456682301296474354397217385775987235275939301577291303841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29832287029850233593012373758852308012869680594519969818452057622680977202439198112269101865033197518797827607801502029240603840799440961013627559623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11166002841 : Int) * (3756408444313946021212866800268657487309518511838036214863357478626702624249572855665452879362220199374602692808599243681 : Int) * (29832287029850233593012373758852308012869680594519969818452057622680977202439198112269101865033197518797827607801502029240603840799440961013627559623 : Int) = (41944067361165911568783516957554409066554005149525604507025136033144358280832885999396929796510181014284400091147069424172497297721 : Int) * 263711904103 * 113124536912062969637767614336295731785514013886199184956677350341163249563809540456682301296474354397217385775987235275939301577291303841 := rfl
  have hBridge32 : ((-q11EdgeS003G022082E2LogY) * q11EdgeS003G022082E2LogP6) = N3.frac (41944067361165911568783516957554409066554005149525604507025136033144358280832885999396929796510181014284400091147069424172497297721) (29832287029850233593012373758852308012869680594519969818452057622680977202439198112269101865033197518797827607801502029240603840799440961013627559623) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (263711904103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (263711904103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (69543968365629868234609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-11166002841 : Int) * (-11166002841 : Int) * (69543968365629868234609 : Int) = (124679619445220071281 : Int) * 263711904103 * 263711904103 := rfl
  have hBridge37 : (q11EdgeS003G022082E2LogY * q11EdgeS003G022082E2LogY) = N3.frac (124679619445220071281) (69543968365629868234609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G022082E2LogY ^ 2) = (q11EdgeS003G022082E2LogY * q11EdgeS003G022082E2LogY) := pow_two q11EdgeS003G022082E2LogY
  have hBridge39 : (q11EdgeS003G022082E2LogY ^ 2) = N3.frac (124679619445220071281) (69543968365629868234609) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (69543968365629868234609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (69543968365629868234609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 69543968365629868234609 - (124679619445220071281 : Int) * 1) * (69543968365629868234609 : Int) = (69419288746184648163328 : Int) * 1 * 69543968365629868234609 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G022082E2LogY ^ 2)) = N3.frac (69419288746184648163328) (69543968365629868234609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (29832287029850233593012373758852308012869680594519969818452057622680977202439198112269101865033197518797827607801502029240603840799440961013627559623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (69543968365629868234609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (29778803193919171767129971206895501911074169870451188206587230381234324339475441434653615181143021489486631484935579042801907024245051287871386812416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (69419288746184648163328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (41944067361165911568783516957554409066554005149525604507025136033144358280832885999396929796510181014284400091147069424172497297721 : Int) * 69543968365629868234609 * (29778803193919171767129971206895501911074169870451188206587230381234324339475441434653615181143021489486631484935579042801907024245051287871386812416 : Int) = (41944067361165911568783516957554409066554005149525604507025136033144358280832885999396929796510181014284400091147069424172497297721 : Int) * 29832287029850233593012373758852308012869680594519969818452057622680977202439198112269101865033197518797827607801502029240603840799440961013627559623 * (69419288746184648163328 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G022082E2LogY) * q11EdgeS003G022082E2LogP6) / ((1 : Rat) - (q11EdgeS003G022082E2LogY ^ 2))) = N3.frac (41944067361165911568783516957554409066554005149525604507025136033144358280832885999396929796510181014284400091147069424172497297721) (29778803193919171767129971206895501911074169870451188206587230381234324339475441434653615181143021489486631484935579042801907024245051287871386812416) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (29778803193919171767129971206895501911074169870451188206587230381234324339475441434653615181143021489486631484935579042801907024245051287871386812416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (14889401596959585883564985603447750955537084935225594103293615190617162169737720717326807590571510744743315742467789521400953512122525643935693406208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (41944067361165911568783516957554409066554005149525604507025136033144358280832885999396929796510181014284400091147069424172497297721 : Int) * (14889401596959585883564985603447750955537084935225594103293615190617162169737720717326807590571510744743315742467789521400953512122525643935693406208 : Int) = (41944067361165911568783516957554409066554005149525604507025136033144358280832885999396929796510181014284400091147069424172497297721 : Int) * 1 * 29778803193919171767129971206895501911074169870451188206587230381234324339475441434653615181143021489486631484935579042801907024245051287871386812416 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G022082E2LogY) * q11EdgeS003G022082E2LogP6) / ((1 : Rat) - (q11EdgeS003G022082E2LogY ^ 2)))) = N3.frac (41944067361165911568783516957554409066554005149525604507025136033144358280832885999396929796510181014284400091147069424172497297721) (14889401596959585883564985603447750955537084935225594103293615190617162169737720717326807590571510744743315742467789521400953512122525643935693406208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS003G022082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS003G022082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS003G022082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS003G022082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1010183605049 : Int) * 137438953472 - (126272950631 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS003G022082E2LogUp - q11EdgeS003G022082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1010183605048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (126272950631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (1010183605048 : Int) = (1 : Int) * 1099511627776 * (126272950631 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G022082E2LogUp - q11EdgeS003G022082E2LogDown) / q11EdgeS003G022082E2LogDown) = N3.frac (1) (1010183605048) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (23593358636299358676422831655050026060761815589039500344080734911851620585503822401625953388659376911612759034886736700302037585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (14889401596959585883564985603447750955537084935225594103293615190617162169737720717326807590571510744743315742467789521400953512122525643935693406208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (818917087832777223596074208189626302554539671437407675681148835483943919335574639452974417481433090960882365835728423677052443166738910416463137341440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1999159767738262512142647845230511861204155723103777019869769187147436007795395212406307575842231084100398418964400566595807848 : Int) * 14889401596959585883564985603447750955537084935225594103293615190617162169737720717326807590571510744743315742467789521400953512122525643935693406208 - (41944067361165911568783516957554409066554005149525604507025136033144358280832885999396929796510181014284400091147069424172497297721 : Int) * 23593358636299358676422831655050026060761815589039500344080734911851620585503822401625953388659376911612759034886736700302037585) * (818917087832777223596074208189626302554539671437407675681148835483943919335574639452974417481433090960882365835728423677052443166738910416463137341440 : Int) = (-69390124583188943237968656439399474805528268774115591899595732564518337156814536173741355193541651417422982574114202834909604454030456867726155473727 : Int) * 23593358636299358676422831655050026060761815589039500344080734911851620585503822401625953388659376911612759034886736700302037585 * 14889401596959585883564985603447750955537084935225594103293615190617162169737720717326807590571510744743315742467789521400953512122525643935693406208 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G022082E2LogY * q11EdgeS003G022082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G022082E2LogY) * q11EdgeS003G022082E2LogP6) / ((1 : Rat) - (q11EdgeS003G022082E2LogY ^ 2))))) = N3.frac (-69390124583188943237968656439399474805528268774115591899595732564518337156814536173741355193541651417422982574114202834909604454030456867726155473727) (818917087832777223596074208189626302554539671437407675681148835483943919335574639452974417481433090960882365835728423677052443166738910416463137341440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G022082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (818917087832777223596074208189626302554539671437407675681148835483943919335574639452974417481433090960882365835728423677052443166738910416463137341440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (78098019393232080802543087786638860946134535926571624343981631801981346067006553597733918903487500282371746619770853393273586575197115937849344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-69390124583188943237968656439399474805528268774115591899595732564518337156814536173741355193541651417422982574114202834909604454030456867726155473727 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 818917087832777223596074208189626302554539671437407675681148835483943919335574639452974417481433090960882365835728423677052443166738910416463137341440) * (78098019393232080802543087786638860946134535926571624343981631801981346067006553597733918903487500282371746619770853393273586575197115937849344000000000000000000000 : Int) = (-114884401862191218921097669640701076016826582611792845344947063167062360790019160992915079526805577378084173939891055451819564490397472683051987823143380702790002959 : Int) * 818917087832777223596074208189626302554539671437407675681148835483943919335574639452974417481433090960882365835728423677052443166738910416463137341440 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G022082E2LogY * q11EdgeS003G022082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G022082E2LogY) * q11EdgeS003G022082E2LogP6) / ((1 : Rat) - (q11EdgeS003G022082E2LogY ^ 2))))) + ((q11EdgeS003G022082E2LogK : Rat) * L2.hi)) = N3.frac (-114884401862191218921097669640701076016826582611792845344947063167062360790019160992915079526805577378084173939891055451819564490397472683051987823143380702790002959) (78098019393232080802543087786638860946134535926571624343981631801981346067006553597733918903487500282371746619770853393273586575197115937849344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (23593358636299358676422831655050026060761815589039500344080734911851620585503822401625953388659376911612759034886736700302037585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (14889401596959585883564985603447750955537084935225594103293615190617162169737720717326807590571510744743315742467789521400953512122525643935693406208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (818917087832777223596074208189626302554539671437407675681148835483943919335574639452974417481433090960882365835728423677052443166738910416463137341440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1999159767738262512142647845230511861204155723103777019869769187147436007795395212406307575842231084100398418964400566595807848 : Int) * 14889401596959585883564985603447750955537084935225594103293615190617162169737720717326807590571510744743315742467789521400953512122525643935693406208 + (41944067361165911568783516957554409066554005149525604507025136033144358280832885999396929796510181014284400091147069424172497297721 : Int) * 23593358636299358676422831655050026060761815589039500344080734911851620585503822401625953388659376911612759034886736700302037585) * (818917087832777223596074208189626302554539671437407675681148835483943919335574639452974417481433090960882365835728423677052443166738910416463137341440 : Int) = (-69390124583188938624121246711149202239341403443130594578655166116701841384049572527861944301924191483760704957994291263625594427852820208751452724417 : Int) * 23593358636299358676422831655050026060761815589039500344080734911851620585503822401625953388659376911612759034886736700302037585 * 14889401596959585883564985603447750955537084935225594103293615190617162169737720717326807590571510744743315742467789521400953512122525643935693406208 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G022082E2LogY * q11EdgeS003G022082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082E2LogY) * q11EdgeS003G022082E2LogP6) / ((1 : Rat) - (q11EdgeS003G022082E2LogY ^ 2))))) = N3.frac (-69390124583188938624121246711149202239341403443130594578655166116701841384049572527861944301924191483760704957994291263625594427852820208751452724417) (818917087832777223596074208189626302554539671437407675681148835483943919335574639452974417481433090960882365835728423677052443166738910416463137341440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (818917087832777223596074208189626302554539671437407675681148835483943919335574639452974417481433090960882365835728423677052443166738910416463137341440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1010183605048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (818917087832777223596074208189626302554539671437407675681148835483943919335574639452974417481433090960882365835728423677052443166738910416463137341440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-69390124583188938624121246711149202239341403443130594578655166116701841384049572527861944301924191483760704957994291263625594427852820208751452724417 : Int) * 1010183605048 + (1 : Int) * 818917087832777223596074208189626302554539671437407675681148835483943919335574639452974417481433090960882365835728423677052443166738910416463137341440) * (818917087832777223596074208189626302554539671437407675681148835483943919335574639452974417481433090960882365835728423677052443166738910416463137341440 : Int) = (-69390124582378276994155607479301122973532176121731236924251105076461781355009187302107229990740386307527805749041377002256257970317138570753550163137 : Int) * 818917087832777223596074208189626302554539671437407675681148835483943919335574639452974417481433090960882365835728423677052443166738910416463137341440 * 1010183605048 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G022082E2LogY * q11EdgeS003G022082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082E2LogY) * q11EdgeS003G022082E2LogP6) / ((1 : Rat) - (q11EdgeS003G022082E2LogY ^ 2))))) + ((q11EdgeS003G022082E2LogUp - q11EdgeS003G022082E2LogDown) / q11EdgeS003G022082E2LogDown)) = N3.frac (-69390124582378276994155607479301122973532176121731236924251105076461781355009187302107229990740386307527805749041377002256257970317138570753550163137) (818917087832777223596074208189626302554539671437407675681148835483943919335574639452974417481433090960882365835728423677052443166738910416463137341440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G022082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (818917087832777223596074208189626302554539671437407675681148835483943919335574639452974417481433090960882365835728423677052443166738910416463137341440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (78098019393232080802543087786638860946134535926571624343981631801981346067006553597733918903487500282371746619770853393273586575197115937849344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-69390124582378276994155607479301122973532176121731236924251105076461781355009187302107229990740386307527805749041377002256257970317138570753550163137 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 818917087832777223596074208189626302554539671437407675681148835483943919335574639452974417481433090960882365835728423677052443166738910416463137341440) * (78098019393232080802543087786638860946134535926571624343981631801981346067006553597733918903487500282371746619770853393273586575197115937849344000000000000000000000 : Int) = (-114884401862113907763351270415870076043606878835551198809030381225941128647268645384833069921257442155763509947959551010121956380409758378669023670146985799527585521 : Int) * 818917087832777223596074208189626302554539671437407675681148835483943919335574639452974417481433090960882365835728423677052443166738910416463137341440 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G022082E2LogY * q11EdgeS003G022082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082E2LogY) * q11EdgeS003G022082E2LogP6) / ((1 : Rat) - (q11EdgeS003G022082E2LogY ^ 2))))) + ((q11EdgeS003G022082E2LogUp - q11EdgeS003G022082E2LogDown) / q11EdgeS003G022082E2LogDown)) + ((q11EdgeS003G022082E2LogK : Rat) * L2.lo)) = N3.frac (-114884401862113907763351270415870076043606878835551198809030381225941128647268645384833069921257442155763509947959551010121956380409758378669023670146985799527585521) (78098019393232080802543087786638860946134535926571624343981631801981346067006553597733918903487500282371746619770853393273586575197115937849344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (78098019393232080802543087786638860946134535926571624343981631801981346067006553597733918903487500282371746619770853393273586575197115937849344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1617412793295 : Int) * 78098019393232080802543087786638860946134535926571624343981631801981346067006553597733918903487500282371746619770853393273586575197115937849344000000000000000000000 ≤ (-114884401862191218921097669640701076016826582611792845344947063167062360790019160992915079526805577378084173939891055451819564490397472683051987823143380702790002959 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44588082936691701254421909188836072465053064151383375647423117385767056032086062002229140375135670877616699707752332852246743285885834866439158435696981850053410816 rfl
  have hInt115 : (-114884401862191218921097669640701076016826582611792845344947063167062360790019160992915079526805577378084173939891055451819564490397472683051987823143380702790002959 : Int) * 1099511627776 < ((-1617412793295 : Int)+1) * 78098019393232080802543087786638860946134535926571624343981631801981346067006553597733918903487500282371746619770853393273586575197115937849344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33509936456540379548121178597802788481081471775188248696558514416214290034920491595504778528351829404755046912018520541026843289311281071410185564303018149946589183 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G022082E2LogY * q11EdgeS003G022082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G022082E2LogY) * q11EdgeS003G022082E2LogP6) / ((1 : Rat) - (q11EdgeS003G022082E2LogY ^ 2))))) + ((q11EdgeS003G022082E2LogK : Rat) * L2.hi))) = N3.frac (-1617412793295) 1099511627776 := root129_rdn_cert (-1617412793295 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (78098019393232080802543087786638860946134535926571624343981631801981346067006553597733918903487500282371746619770853393273586575197115937849344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1617412793293 : Int)-1) * 78098019393232080802543087786638860946134535926571624343981631801981346067006553597733918903487500282371746619770853393273586575197115937849344000000000000000000000 < (-114884401862113907763351270415870076043606878835551198809030381225941128647268645384833069921257442155763509947959551010121956380409758378669023670146985799527585521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51494580442450143948556200462806118210905386452994360698510829414177524070624351101993060486801084605003532075492661237303754884441166073513082381467631990240968703 rfl
  have hInt119 : (-114884401862113907763351270415870076043606878835551198809030381225941128647268645384833069921257442155763509947959551010121956380409758378669023670146985799527585521 : Int) * 1099511627776 ≤ (-1617412793293 : Int) * 78098019393232080802543087786638860946134535926571624343981631801981346067006553597733918903487500282371746619770853393273586575197115937849344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26603438950781936853986887323832742735229149473577263645470802387803821996382202495740858416686415677368214544278192155969831690755949864336261618532368009759031296 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G022082E2LogY * q11EdgeS003G022082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082E2LogY) * q11EdgeS003G022082E2LogP6) / ((1 : Rat) - (q11EdgeS003G022082E2LogY ^ 2))))) + ((q11EdgeS003G022082E2LogUp - q11EdgeS003G022082E2LogDown) / q11EdgeS003G022082E2LogDown)) + ((q11EdgeS003G022082E2LogK : Rat) * L2.lo))) = N3.frac (-1617412793293) 1099511627776 := root129_rup_cert (-1617412793293 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G022082E2LogPositive.lo = N3.frac (-1617412793295) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G022082E2LogPositive.hi = N3.frac (-1617412793293) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1617412793295 : Int) * 1099511627776 = (-1617412793295 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G022082E2LogY * q11EdgeS003G022082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G022082E2LogY) * q11EdgeS003G022082E2LogP6) / ((1 : Rat) - (q11EdgeS003G022082E2LogY ^ 2))))) + ((q11EdgeS003G022082E2LogK : Rat) * L2.hi))) = q11EdgeS003G022082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1617412793293 : Int) * 1099511627776 = (-1617412793293 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G022082E2LogY * q11EdgeS003G022082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082E2LogY) * q11EdgeS003G022082E2LogP6) / ((1 : Rat) - (q11EdgeS003G022082E2LogY ^ 2))))) + ((q11EdgeS003G022082E2LogUp - q11EdgeS003G022082E2LogDown) / q11EdgeS003G022082E2LogDown)) + ((q11EdgeS003G022082E2LogK : Rat) * L2.lo))) = q11EdgeS003G022082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G022082E2LogValue : QI := ⟨((-1617412793295 : Rat) / 1099511627776), ((-1617412793293 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G022082E2LogValue_exact : logI q11EdgeS003G022082E2LogArgument = q11EdgeS003G022082E2LogValue := by
  refine q11LogI082_exact q11EdgeS003G022082E2LogArgument q11EdgeS003G022082E2LogK q11EdgeS003G022082E2LogPositive q11EdgeS003G022082E2LogValue q11EdgeS003G022082E2LogK_exact q11EdgeS003G022082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082E2LogArgument = N3.frac (5981612333627692876610096549298216863321441) (26042205717066336838811277728069436025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26042205717066336838811277728069436025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26042205717066336838811277728069436024999999 rfl
  have hInt7 : (0 : Int) * 26042205717066336838811277728069436025000000 < (5981612333627692876610096549298216863321441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5981612333627692876610096549298216863321440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G022082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G022082E2LogPositive.lo = N3.frac (-1617412793295) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G022082E2LogPositive.hi = N3.frac (-1617412793293) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G022082E2LogValue.lo = N3.frac (-1617412793295) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G022082E2LogValue.hi = N3.frac (-1617412793293) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1617412793295 : Int) * 1099511627776 = (-1617412793295 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G022082E2LogPositive.lo = q11EdgeS003G022082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1617412793293 : Int) * 1099511627776 = (-1617412793293 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G022082E2LogPositive.hi = q11EdgeS003G022082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G022082E2AtanMagnitude : Rat := ((1810193008817477255729 : Rat) / 1644631753450000000000)
def q11EdgeS003G022082E2AtanReduced : Rat := ((1644631753450000000000 : Rat) / 1810193008817477255729)
def q11EdgeS003G022082E2AtanRatio : Rat := ((1147947987347568232813 : Rat) / 12174667295619909022916)
def q11EdgeS003G022082E2AtanDown : Rat := ((103672825673 : Rat) / 1099511627776)
def q11EdgeS003G022082E2AtanUp : Rat := ((51836412837 : Rat) / 549755813888)
def q11EdgeS003G022082E2AtanIndex : Nat := 3
theorem q11EdgeS003G022082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G022082E2AtanArgument = q11EdgeS003G022082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS003G022082E2AtanArgument = N3.frac (1810193008817477255729) (1644631753450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1644631753450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1644631753449999999999 rfl
  have hInt5 : (0 : Int) * 1644631753450000000000 ≤ (1810193008817477255729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1810193008817477255729 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G022082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G022082E2AtanMagnitude = N3.frac (1810193008817477255729) (1644631753450000000000) := rfl
  have hInt8 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1810193008817477255729 : Int) * 1644631753450000000000 = (1810193008817477255729 : Int) * 1644631753450000000000 := rfl
  have hBridge11 : q11EdgeS003G022082E2AtanArgument = q11EdgeS003G022082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G022082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS003G022082E2AtanMagnitude = q11EdgeS003G022082E2AtanReduced := by
  have hBridge1 : q11EdgeS003G022082E2AtanMagnitude = N3.frac (1810193008817477255729) (1644631753450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1644631753450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1644631753449999999999 rfl
  have hInt5 : (1 : Int) * 1644631753450000000000 < (1810193008817477255729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165561255367477255728 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G022082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1810193008817477255729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1810193008817477255729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1644631753450000000000 * (1810193008817477255729 : Int) = (1644631753450000000000 : Int) * 1 * (1810193008817477255729 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G022082E2AtanMagnitude) = N3.frac (1644631753450000000000) (1810193008817477255729) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G022082E2AtanReduced = N3.frac (1644631753450000000000) (1810193008817477255729) := rfl
  have hInt14 : (1810193008817477255729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1810193008817477255729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1644631753450000000000 : Int) * 1810193008817477255729 = (1644631753450000000000 : Int) * 1810193008817477255729 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G022082E2AtanMagnitude) = q11EdgeS003G022082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G022082E2AtanIndex_exact : atIdx q11EdgeS003G022082E2AtanReduced = q11EdgeS003G022082E2AtanIndex := by
  have hBridge1 : q11EdgeS003G022082E2AtanReduced = N3.frac (1644631753450000000000) (1810193008817477255729) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1810193008817477255729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1810193008817477255728 rfl
  have hInt12 : (1 : Int) * 1810193008817477255729 ≤ (1644631753450000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11346861018782522744271 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G022082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1810193008817477255729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1810193008817477255728 rfl
  have hInt24 : (3 : Int) * 1810193008817477255729 ≤ (1644631753450000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7726475001147568232813 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G022082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (1810193008817477255729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1810193008817477255728 rfl
  have hInt36 : (5 : Int) * 1810193008817477255729 ≤ (1644631753450000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4106088983512613721355 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS003G022082E2AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS003G022082E2AtanIndex]
theorem q11EdgeS003G022082E2AtanRatio_exact : (q11EdgeS003G022082E2AtanReduced - (q11EdgeS003G022082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS003G022082E2AtanReduced * ((q11EdgeS003G022082E2AtanIndex : Rat) / 4)) = q11EdgeS003G022082E2AtanRatio := by
  have hBridge1 : q11EdgeS003G022082E2AtanReduced = N3.frac (1644631753450000000000) (1810193008817477255729) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS003G022082E2AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS003G022082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G022082E2AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G022082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1810193008817477255729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7240772035269909022916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1644631753450000000000 : Int) * 4 - (3 : Int) * 1810193008817477255729) * (7240772035269909022916 : Int) = (1147947987347568232813 : Int) * 1810193008817477255729 * 4 := rfl
  have hBridge16 : (q11EdgeS003G022082E2AtanReduced - ((q11EdgeS003G022082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (1147947987347568232813) (7240772035269909022916) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1810193008817477255729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1810193008817477255729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1644631753450000000000 : Int) * (3 : Int) * (1810193008817477255729 : Int) = (1233473815087500000000 : Int) * 1810193008817477255729 * 4 := rfl
  have hBridge22 : (q11EdgeS003G022082E2AtanReduced * ((q11EdgeS003G022082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (1233473815087500000000) (1810193008817477255729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1810193008817477255729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1810193008817477255729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1810193008817477255729 + (1233473815087500000000 : Int) * 1) * (1810193008817477255729 : Int) = (3043666823904977255729 : Int) * 1 * 1810193008817477255729 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G022082E2AtanReduced * ((q11EdgeS003G022082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3043666823904977255729) (1810193008817477255729) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7240772035269909022916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1810193008817477255729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12174667295619909022916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3043666823904977255729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1147947987347568232813 : Int) * 1810193008817477255729 * (12174667295619909022916 : Int) = (1147947987347568232813 : Int) * 7240772035269909022916 * (3043666823904977255729 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G022082E2AtanReduced - ((q11EdgeS003G022082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G022082E2AtanReduced * ((q11EdgeS003G022082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1147947987347568232813) (12174667295619909022916) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G022082E2AtanRatio = N3.frac (1147947987347568232813) (12174667295619909022916) := rfl
  have hInt35 : (12174667295619909022916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12174667295619909022916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1147947987347568232813 : Int) * 12174667295619909022916 = (1147947987347568232813 : Int) * 12174667295619909022916 := rfl
  have hBridge38 : ((q11EdgeS003G022082E2AtanReduced - ((q11EdgeS003G022082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G022082E2AtanReduced * ((q11EdgeS003G022082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G022082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G022082E2AtanDown_exact : rdn q11EdgeS003G022082E2AtanRatio = q11EdgeS003G022082E2AtanDown := by
  have hBridge1 : q11EdgeS003G022082E2AtanRatio = N3.frac (1147947987347568232813) (12174667295619909022916) := rfl
  have hInt2 : 0 < (12174667295619909022916 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (103672825673 : Int) * 12174667295619909022916 ≤ (1147947987347568232813 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5130615734559135291420 rfl
  have hInt4 : (1147947987347568232813 : Int) * 1099511627776 < ((103672825673 : Int)+1) * 12174667295619909022916 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7044051561060773731495 rfl
  have hBridge5 : (rdn q11EdgeS003G022082E2AtanRatio) = N3.frac (103672825673) 1099511627776 := root129_rdn_cert (103672825673 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G022082E2AtanDown = N3.frac (103672825673) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (103672825673 : Int) * 1099511627776 = (103672825673 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G022082E2AtanRatio) = q11EdgeS003G022082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G022082E2AtanUp_exact : rup q11EdgeS003G022082E2AtanRatio = q11EdgeS003G022082E2AtanUp := by
  have hBridge1 : q11EdgeS003G022082E2AtanRatio = N3.frac (1147947987347568232813) (12174667295619909022916) := rfl
  have hInt2 : 0 < (12174667295619909022916 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((103672825674 : Int)-1) * 12174667295619909022916 < (1147947987347568232813 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5130615734559135291419 rfl
  have hInt4 : (1147947987347568232813 : Int) * 1099511627776 ≤ (103672825674 : Int) * 12174667295619909022916 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7044051561060773731496 rfl
  have hBridge5 : (rup q11EdgeS003G022082E2AtanRatio) = N3.frac (103672825674) 1099511627776 := root129_rup_cert (103672825674 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G022082E2AtanUp = N3.frac (51836412837) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (103672825674 : Int) * 549755813888 = (51836412837 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G022082E2AtanRatio) = q11EdgeS003G022082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G022082E2AtanH0 : Rat := ((8921120231848088243358322392544149764350954827805856961507222700044585574815833339598958687127165411873898311529239626277653 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G022082E2AtanH1 : Rat := ((2453987838311757490466561981182838037236645611361959447208940758205965926647204164216478486803876603 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G022082E2AtanH2 : Rat := ((1216702783981721002797447000694959343617279215190139837767449441891604071413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G022082E2AtanH3 : Rat := ((143695432626488428632152954764579690469746000042399 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G022082E2AtanH4 : Rat := ((13201451522713702690641575 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G022082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G022082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G022082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G022082E2AtanP1 : Rat := ((10748054783024247902929 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G022082E2AtanP2 : Rat := ((115520681618890412667108104279610454206779041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G022082E2AtanP3 : Rat := ((1241622614612136417293741816279570701017695146411742680879919711089 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G022082E2AtanP4 : Rat := ((13345027881693045254376051905262591626700236468310685762018170078617807106146799796879681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G022082E2AtanP5 : Rat := ((143433090753422882124792067818516375423392299906476889572934335939366446679393037142196777848262958421980485649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G022082E2AtanP6 : Rat := ((1541626717116277833504412032917514672157987828955242723417358024134782699265713634021926306028473617548178748819479855002949229565921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G022082E2AtanH6_exact : hsum (-q11EdgeS003G022082E2AtanDown ^ 2) 6 0 = q11EdgeS003G022082E2AtanH6 := by
  have hBridge1 : q11EdgeS003G022082E2AtanDown = N3.frac (103672825673) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103672825673 : Int) * (103672825673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10748054783024247902929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G022082E2AtanDown * q11EdgeS003G022082E2AtanDown) = N3.frac (10748054783024247902929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082E2AtanDown ^ 2) = (q11EdgeS003G022082E2AtanDown * q11EdgeS003G022082E2AtanDown) := pow_two q11EdgeS003G022082E2AtanDown
  have hBridge8 : (q11EdgeS003G022082E2AtanDown ^ 2) = N3.frac (10748054783024247902929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082E2AtanDown ^ 2)) = N3.frac (-10748054783024247902929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10748054783024247902929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G022082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G022082E2AtanH5_exact : hsum (-q11EdgeS003G022082E2AtanDown ^ 2) 5 1 = q11EdgeS003G022082E2AtanH5 := by
  have hBridge1 : q11EdgeS003G022082E2AtanDown = N3.frac (103672825673) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103672825673 : Int) * (103672825673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10748054783024247902929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G022082E2AtanDown * q11EdgeS003G022082E2AtanDown) = N3.frac (10748054783024247902929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082E2AtanDown ^ 2) = (q11EdgeS003G022082E2AtanDown * q11EdgeS003G022082E2AtanDown) := pow_two q11EdgeS003G022082E2AtanDown
  have hBridge8 : (q11EdgeS003G022082E2AtanDown ^ 2) = N3.frac (10748054783024247902929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082E2AtanDown ^ 2)) = N3.frac (-10748054783024247902929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10748054783024247902929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10748054783024247902929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G022082E2AtanDown ^ 2)) * q11EdgeS003G022082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G022082E2AtanDown ^ 2)) * q11EdgeS003G022082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G022082E2AtanDown ^ 2)) * q11EdgeS003G022082E2AtanH6)) = q11EdgeS003G022082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082E2AtanDown ^ 2) 5 0 q11EdgeS003G022082E2AtanH6 q11EdgeS003G022082E2AtanH5 q11EdgeS003G022082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e261cb8501f426e8 : q11EdgeS003G022082E2AtanH4 = N3.frac (13201451522713702690641575) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G022082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082E2AtanH4_exact : hsum (-q11EdgeS003G022082E2AtanDown ^ 2) 4 2 = q11EdgeS003G022082E2AtanH4 := by
  have hBridge1 : q11EdgeS003G022082E2AtanDown = N3.frac (103672825673) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103672825673 : Int) * (103672825673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10748054783024247902929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G022082E2AtanDown * q11EdgeS003G022082E2AtanDown) = N3.frac (10748054783024247902929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082E2AtanDown ^ 2) = (q11EdgeS003G022082E2AtanDown * q11EdgeS003G022082E2AtanDown) := pow_two q11EdgeS003G022082E2AtanDown
  have hBridge8 : (q11EdgeS003G022082E2AtanDown ^ 2) = N3.frac (10748054783024247902929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082E2AtanDown ^ 2)) = N3.frac (-10748054783024247902929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10748054783024247902929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082E2AtanH4 = N3.frac (13201451522713702690641575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e261cb8501f426e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10748054783024247902929 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10748054783024247902929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G022082E2AtanDown ^ 2)) * q11EdgeS003G022082E2AtanH5) = N3.frac (-10748054783024247902929) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10748054783024247902929 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13201451522713702690641575 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G022082E2AtanDown ^ 2)) * q11EdgeS003G022082E2AtanH5)) = N3.frac (13201451522713702690641575) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13201451522713702690641575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13201451522713702690641575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G022082E2AtanDown ^ 2)) * q11EdgeS003G022082E2AtanH5)) = q11EdgeS003G022082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082E2AtanDown ^ 2) 4 1 q11EdgeS003G022082E2AtanH5 q11EdgeS003G022082E2AtanH4 q11EdgeS003G022082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ab5270f09e2eb9a2 : q11EdgeS003G022082E2AtanH3 = N3.frac (143695432626488428632152954764579690469746000042399) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G022082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082E2AtanH3_exact : hsum (-q11EdgeS003G022082E2AtanDown ^ 2) 3 3 = q11EdgeS003G022082E2AtanH3 := by
  have hBridge1 : q11EdgeS003G022082E2AtanDown = N3.frac (103672825673) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103672825673 : Int) * (103672825673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10748054783024247902929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G022082E2AtanDown * q11EdgeS003G022082E2AtanDown) = N3.frac (10748054783024247902929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082E2AtanDown ^ 2) = (q11EdgeS003G022082E2AtanDown * q11EdgeS003G022082E2AtanDown) := pow_two q11EdgeS003G022082E2AtanDown
  have hBridge8 : (q11EdgeS003G022082E2AtanDown ^ 2) = N3.frac (10748054783024247902929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082E2AtanDown ^ 2)) = N3.frac (-10748054783024247902929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10748054783024247902929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082E2AtanH3 = N3.frac (143695432626488428632152954764579690469746000042399) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ab5270f09e2eb9a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082E2AtanH4 = N3.frac (13201451522713702690641575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e261cb8501f426e8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10748054783024247902929 : Int) * (13201451522713702690641575 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-141889924181565752858834810618904068027331673175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082E2AtanDown ^ 2)) * q11EdgeS003G022082E2AtanH4) = N3.frac (-141889924181565752858834810618904068027331673175) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-141889924181565752858834810618904068027331673175 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143695432626488428632152954764579690469746000042399 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G022082E2AtanDown ^ 2)) * q11EdgeS003G022082E2AtanH4)) = N3.frac (143695432626488428632152954764579690469746000042399) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143695432626488428632152954764579690469746000042399 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143695432626488428632152954764579690469746000042399 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G022082E2AtanDown ^ 2)) * q11EdgeS003G022082E2AtanH4)) = q11EdgeS003G022082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082E2AtanDown ^ 2) 3 2 q11EdgeS003G022082E2AtanH4 q11EdgeS003G022082E2AtanH3 q11EdgeS003G022082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_082fcf5ca008290a : q11EdgeS003G022082E2AtanH2 = N3.frac (1216702783981721002797447000694959343617279215190139837767449441891604071413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G022082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082E2AtanH2_exact : hsum (-q11EdgeS003G022082E2AtanDown ^ 2) 2 4 = q11EdgeS003G022082E2AtanH2 := by
  have hBridge1 : q11EdgeS003G022082E2AtanDown = N3.frac (103672825673) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103672825673 : Int) * (103672825673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10748054783024247902929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G022082E2AtanDown * q11EdgeS003G022082E2AtanDown) = N3.frac (10748054783024247902929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082E2AtanDown ^ 2) = (q11EdgeS003G022082E2AtanDown * q11EdgeS003G022082E2AtanDown) := pow_two q11EdgeS003G022082E2AtanDown
  have hBridge8 : (q11EdgeS003G022082E2AtanDown ^ 2) = N3.frac (10748054783024247902929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082E2AtanDown ^ 2)) = N3.frac (-10748054783024247902929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10748054783024247902929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082E2AtanH2 = N3.frac (1216702783981721002797447000694959343617279215190139837767449441891604071413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_082fcf5ca008290a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082E2AtanH3 = N3.frac (143695432626488428632152954764579690469746000042399) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ab5270f09e2eb9a2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10748054783024247902929 : Int) * (143695432626488428632152954764579690469746000042399 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1544446381939867520755633463976637570233425068932820042164731120836286671 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082E2AtanDown ^ 2)) * q11EdgeS003G022082E2AtanH3) = N3.frac (-1544446381939867520755633463976637570233425068932820042164731120836286671) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1544446381939867520755633463976637570233425068932820042164731120836286671 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1216702783981721002797447000694959343617279215190139837767449441891604071413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G022082E2AtanDown ^ 2)) * q11EdgeS003G022082E2AtanH3)) = N3.frac (1216702783981721002797447000694959343617279215190139837767449441891604071413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1216702783981721002797447000694959343617279215190139837767449441891604071413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1216702783981721002797447000694959343617279215190139837767449441891604071413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G022082E2AtanDown ^ 2)) * q11EdgeS003G022082E2AtanH3)) = q11EdgeS003G022082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082E2AtanDown ^ 2) 2 3 q11EdgeS003G022082E2AtanH3 q11EdgeS003G022082E2AtanH2 q11EdgeS003G022082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_22cbf6e2bcf463fa : q11EdgeS003G022082E2AtanH1 = N3.frac (2453987838311757490466561981182838037236645611361959447208940758205965926647204164216478486803876603) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G022082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082E2AtanH1_exact : hsum (-q11EdgeS003G022082E2AtanDown ^ 2) 1 5 = q11EdgeS003G022082E2AtanH1 := by
  have hBridge1 : q11EdgeS003G022082E2AtanDown = N3.frac (103672825673) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103672825673 : Int) * (103672825673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10748054783024247902929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G022082E2AtanDown * q11EdgeS003G022082E2AtanDown) = N3.frac (10748054783024247902929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082E2AtanDown ^ 2) = (q11EdgeS003G022082E2AtanDown * q11EdgeS003G022082E2AtanDown) := pow_two q11EdgeS003G022082E2AtanDown
  have hBridge8 : (q11EdgeS003G022082E2AtanDown ^ 2) = N3.frac (10748054783024247902929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082E2AtanDown ^ 2)) = N3.frac (-10748054783024247902929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10748054783024247902929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082E2AtanH1 = N3.frac (2453987838311757490466561981182838037236645611361959447208940758205965926647204164216478486803876603) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_22cbf6e2bcf463fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082E2AtanH2 = N3.frac (1216702783981721002797447000694959343617279215190139837767449441891604071413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_082fcf5ca008290a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10748054783024247902929 : Int) * (1216702783981721002797447000694959343617279215190139837767449441891604071413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-13077188176893654699688089442994655129478111959974502079892298828697856629435671060042723607868677 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082E2AtanDown ^ 2)) * q11EdgeS003G022082E2AtanH2) = N3.frac (-13077188176893654699688089442994655129478111959974502079892298828697856629435671060042723607868677) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-13077188176893654699688089442994655129478111959974502079892298828697856629435671060042723607868677 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2453987838311757490466561981182838037236645611361959447208940758205965926647204164216478486803876603 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G022082E2AtanDown ^ 2)) * q11EdgeS003G022082E2AtanH2)) = N3.frac (2453987838311757490466561981182838037236645611361959447208940758205965926647204164216478486803876603) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2453987838311757490466561981182838037236645611361959447208940758205965926647204164216478486803876603 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2453987838311757490466561981182838037236645611361959447208940758205965926647204164216478486803876603 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G022082E2AtanDown ^ 2)) * q11EdgeS003G022082E2AtanH2)) = q11EdgeS003G022082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082E2AtanDown ^ 2) 1 4 q11EdgeS003G022082E2AtanH2 q11EdgeS003G022082E2AtanH1 q11EdgeS003G022082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_60c2dac3868f8ed3 : q11EdgeS003G022082E2AtanH0 = N3.frac (8921120231848088243358322392544149764350954827805856961507222700044585574815833339598958687127165411873898311529239626277653) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G022082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082E2AtanH0_exact : hsum (-q11EdgeS003G022082E2AtanDown ^ 2) 0 6 = q11EdgeS003G022082E2AtanH0 := by
  have hBridge1 : q11EdgeS003G022082E2AtanDown = N3.frac (103672825673) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103672825673 : Int) * (103672825673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10748054783024247902929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G022082E2AtanDown * q11EdgeS003G022082E2AtanDown) = N3.frac (10748054783024247902929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082E2AtanDown ^ 2) = (q11EdgeS003G022082E2AtanDown * q11EdgeS003G022082E2AtanDown) := pow_two q11EdgeS003G022082E2AtanDown
  have hBridge8 : (q11EdgeS003G022082E2AtanDown ^ 2) = N3.frac (10748054783024247902929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082E2AtanDown ^ 2)) = N3.frac (-10748054783024247902929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10748054783024247902929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082E2AtanH0 = N3.frac (8921120231848088243358322392544149764350954827805856961507222700044585574815833339598958687127165411873898311529239626277653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_60c2dac3868f8ed3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082E2AtanH1 = N3.frac (2453987838311757490466561981182838037236645611361959447208940758205965926647204164216478486803876603) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_22cbf6e2bcf463fa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10748054783024247902929 : Int) * (2453987838311757490466561981182838037236645611361959447208940758205965926647204164216478486803876603 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-26375595723050019799437538446286380201475744347402510451011970368758435472521399792762461988512174051506179356330438270187 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082E2AtanDown ^ 2)) * q11EdgeS003G022082E2AtanH1) = N3.frac (-26375595723050019799437538446286380201475744347402510451011970368758435472521399792762461988512174051506179356330438270187) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-26375595723050019799437538446286380201475744347402510451011970368758435472521399792762461988512174051506179356330438270187 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8921120231848088243358322392544149764350954827805856961507222700044585574815833339598958687127165411873898311529239626277653 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G022082E2AtanDown ^ 2)) * q11EdgeS003G022082E2AtanH1)) = N3.frac (8921120231848088243358322392544149764350954827805856961507222700044585574815833339598958687127165411873898311529239626277653) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8921120231848088243358322392544149764350954827805856961507222700044585574815833339598958687127165411873898311529239626277653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8921120231848088243358322392544149764350954827805856961507222700044585574815833339598958687127165411873898311529239626277653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G022082E2AtanDown ^ 2)) * q11EdgeS003G022082E2AtanH1)) = q11EdgeS003G022082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082E2AtanDown ^ 2) 0 5 q11EdgeS003G022082E2AtanH1 q11EdgeS003G022082E2AtanH0 q11EdgeS003G022082E2AtanH1_exact hBridge33
theorem q11EdgeS003G022082E2AtanP0_exact : (q11EdgeS003G022082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G022082E2AtanP0 := by
  have hBridge1 : q11EdgeS003G022082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G022082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_41056fa63c786ff9 : q11EdgeS003G022082E2AtanP1 = N3.frac (10748054783024247902929) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G022082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082E2AtanP1_exact : (q11EdgeS003G022082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G022082E2AtanP1 := by
  have hBridge1 : q11EdgeS003G022082E2AtanP1 = N3.frac (10748054783024247902929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_41056fa63c786ff9
  have hBridge2 : q11EdgeS003G022082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G022082E2AtanDown = N3.frac (103672825673) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103672825673 : Int) * (103672825673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10748054783024247902929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G022082E2AtanDown * q11EdgeS003G022082E2AtanDown) = N3.frac (10748054783024247902929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082E2AtanDown ^ 2) = (q11EdgeS003G022082E2AtanDown * q11EdgeS003G022082E2AtanDown) := pow_two q11EdgeS003G022082E2AtanDown
  have hBridge10 : (q11EdgeS003G022082E2AtanDown ^ 2) = N3.frac (10748054783024247902929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10748054783024247902929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10748054783024247902929 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082E2AtanP0 * (q11EdgeS003G022082E2AtanDown ^ 2)) = N3.frac (10748054783024247902929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10748054783024247902929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10748054783024247902929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082E2AtanP0 * (q11EdgeS003G022082E2AtanDown ^ 2)) = q11EdgeS003G022082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082E2AtanDown ^ 2) 0 q11EdgeS003G022082E2AtanP0 q11EdgeS003G022082E2AtanP1 q11EdgeS003G022082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0264bcdeeabe1dfa : q11EdgeS003G022082E2AtanP2 = N3.frac (115520681618890412667108104279610454206779041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G022082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082E2AtanP2_exact : (q11EdgeS003G022082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G022082E2AtanP2 := by
  have hBridge1 : q11EdgeS003G022082E2AtanP2 = N3.frac (115520681618890412667108104279610454206779041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0264bcdeeabe1dfa
  have hBridge2 : q11EdgeS003G022082E2AtanP1 = N3.frac (10748054783024247902929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_41056fa63c786ff9
  have hBridge3 : q11EdgeS003G022082E2AtanDown = N3.frac (103672825673) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103672825673 : Int) * (103672825673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10748054783024247902929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G022082E2AtanDown * q11EdgeS003G022082E2AtanDown) = N3.frac (10748054783024247902929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082E2AtanDown ^ 2) = (q11EdgeS003G022082E2AtanDown * q11EdgeS003G022082E2AtanDown) := pow_two q11EdgeS003G022082E2AtanDown
  have hBridge10 : (q11EdgeS003G022082E2AtanDown ^ 2) = N3.frac (10748054783024247902929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10748054783024247902929 : Int) * (10748054783024247902929 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (115520681618890412667108104279610454206779041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082E2AtanP1 * (q11EdgeS003G022082E2AtanDown ^ 2)) = N3.frac (115520681618890412667108104279610454206779041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (115520681618890412667108104279610454206779041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (115520681618890412667108104279610454206779041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082E2AtanP1 * (q11EdgeS003G022082E2AtanDown ^ 2)) = q11EdgeS003G022082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082E2AtanDown ^ 2) 1 q11EdgeS003G022082E2AtanP1 q11EdgeS003G022082E2AtanP2 q11EdgeS003G022082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ef5c69aa71c7fce5 : q11EdgeS003G022082E2AtanP3 = N3.frac (1241622614612136417293741816279570701017695146411742680879919711089) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G022082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082E2AtanP3_exact : (q11EdgeS003G022082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G022082E2AtanP3 := by
  have hBridge1 : q11EdgeS003G022082E2AtanP3 = N3.frac (1241622614612136417293741816279570701017695146411742680879919711089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ef5c69aa71c7fce5
  have hBridge2 : q11EdgeS003G022082E2AtanP2 = N3.frac (115520681618890412667108104279610454206779041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0264bcdeeabe1dfa
  have hBridge3 : q11EdgeS003G022082E2AtanDown = N3.frac (103672825673) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103672825673 : Int) * (103672825673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10748054783024247902929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G022082E2AtanDown * q11EdgeS003G022082E2AtanDown) = N3.frac (10748054783024247902929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082E2AtanDown ^ 2) = (q11EdgeS003G022082E2AtanDown * q11EdgeS003G022082E2AtanDown) := pow_two q11EdgeS003G022082E2AtanDown
  have hBridge10 : (q11EdgeS003G022082E2AtanDown ^ 2) = N3.frac (10748054783024247902929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (115520681618890412667108104279610454206779041 : Int) * (10748054783024247902929 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1241622614612136417293741816279570701017695146411742680879919711089 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082E2AtanP2 * (q11EdgeS003G022082E2AtanDown ^ 2)) = N3.frac (1241622614612136417293741816279570701017695146411742680879919711089) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1241622614612136417293741816279570701017695146411742680879919711089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1241622614612136417293741816279570701017695146411742680879919711089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082E2AtanP2 * (q11EdgeS003G022082E2AtanDown ^ 2)) = q11EdgeS003G022082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082E2AtanDown ^ 2) 2 q11EdgeS003G022082E2AtanP2 q11EdgeS003G022082E2AtanP3 q11EdgeS003G022082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_003ef4c75d4a8d11 : q11EdgeS003G022082E2AtanP4 = N3.frac (13345027881693045254376051905262591626700236468310685762018170078617807106146799796879681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G022082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082E2AtanP4_exact : (q11EdgeS003G022082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G022082E2AtanP4 := by
  have hBridge1 : q11EdgeS003G022082E2AtanP4 = N3.frac (13345027881693045254376051905262591626700236468310685762018170078617807106146799796879681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_003ef4c75d4a8d11
  have hBridge2 : q11EdgeS003G022082E2AtanP3 = N3.frac (1241622614612136417293741816279570701017695146411742680879919711089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ef5c69aa71c7fce5
  have hBridge3 : q11EdgeS003G022082E2AtanDown = N3.frac (103672825673) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103672825673 : Int) * (103672825673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10748054783024247902929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G022082E2AtanDown * q11EdgeS003G022082E2AtanDown) = N3.frac (10748054783024247902929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082E2AtanDown ^ 2) = (q11EdgeS003G022082E2AtanDown * q11EdgeS003G022082E2AtanDown) := pow_two q11EdgeS003G022082E2AtanDown
  have hBridge10 : (q11EdgeS003G022082E2AtanDown ^ 2) = N3.frac (10748054783024247902929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1241622614612136417293741816279570701017695146411742680879919711089 : Int) * (10748054783024247902929 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (13345027881693045254376051905262591626700236468310685762018170078617807106146799796879681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082E2AtanP3 * (q11EdgeS003G022082E2AtanDown ^ 2)) = N3.frac (13345027881693045254376051905262591626700236468310685762018170078617807106146799796879681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13345027881693045254376051905262591626700236468310685762018170078617807106146799796879681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (13345027881693045254376051905262591626700236468310685762018170078617807106146799796879681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082E2AtanP3 * (q11EdgeS003G022082E2AtanDown ^ 2)) = q11EdgeS003G022082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082E2AtanDown ^ 2) 3 q11EdgeS003G022082E2AtanP3 q11EdgeS003G022082E2AtanP4 q11EdgeS003G022082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_72c2e69c3c326dd9 : q11EdgeS003G022082E2AtanP5 = N3.frac (143433090753422882124792067818516375423392299906476889572934335939366446679393037142196777848262958421980485649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G022082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082E2AtanP5_exact : (q11EdgeS003G022082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G022082E2AtanP5 := by
  have hBridge1 : q11EdgeS003G022082E2AtanP5 = N3.frac (143433090753422882124792067818516375423392299906476889572934335939366446679393037142196777848262958421980485649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_72c2e69c3c326dd9
  have hBridge2 : q11EdgeS003G022082E2AtanP4 = N3.frac (13345027881693045254376051905262591626700236468310685762018170078617807106146799796879681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_003ef4c75d4a8d11
  have hBridge3 : q11EdgeS003G022082E2AtanDown = N3.frac (103672825673) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103672825673 : Int) * (103672825673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10748054783024247902929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G022082E2AtanDown * q11EdgeS003G022082E2AtanDown) = N3.frac (10748054783024247902929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082E2AtanDown ^ 2) = (q11EdgeS003G022082E2AtanDown * q11EdgeS003G022082E2AtanDown) := pow_two q11EdgeS003G022082E2AtanDown
  have hBridge10 : (q11EdgeS003G022082E2AtanDown ^ 2) = N3.frac (10748054783024247902929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13345027881693045254376051905262591626700236468310685762018170078617807106146799796879681 : Int) * (10748054783024247902929 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (143433090753422882124792067818516375423392299906476889572934335939366446679393037142196777848262958421980485649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082E2AtanP4 * (q11EdgeS003G022082E2AtanDown ^ 2)) = N3.frac (143433090753422882124792067818516375423392299906476889572934335939366446679393037142196777848262958421980485649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (143433090753422882124792067818516375423392299906476889572934335939366446679393037142196777848262958421980485649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (143433090753422882124792067818516375423392299906476889572934335939366446679393037142196777848262958421980485649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082E2AtanP4 * (q11EdgeS003G022082E2AtanDown ^ 2)) = q11EdgeS003G022082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082E2AtanDown ^ 2) 4 q11EdgeS003G022082E2AtanP4 q11EdgeS003G022082E2AtanP5 q11EdgeS003G022082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8629fe65c24f4ab9 : q11EdgeS003G022082E2AtanP6 = N3.frac (1541626717116277833504412032917514672157987828955242723417358024134782699265713634021926306028473617548178748819479855002949229565921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G022082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082E2AtanP6_exact : (q11EdgeS003G022082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G022082E2AtanP6 := by
  have hBridge1 : q11EdgeS003G022082E2AtanP6 = N3.frac (1541626717116277833504412032917514672157987828955242723417358024134782699265713634021926306028473617548178748819479855002949229565921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8629fe65c24f4ab9
  have hBridge2 : q11EdgeS003G022082E2AtanP5 = N3.frac (143433090753422882124792067818516375423392299906476889572934335939366446679393037142196777848262958421980485649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_72c2e69c3c326dd9
  have hBridge3 : q11EdgeS003G022082E2AtanDown = N3.frac (103672825673) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103672825673 : Int) * (103672825673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10748054783024247902929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G022082E2AtanDown * q11EdgeS003G022082E2AtanDown) = N3.frac (10748054783024247902929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082E2AtanDown ^ 2) = (q11EdgeS003G022082E2AtanDown * q11EdgeS003G022082E2AtanDown) := pow_two q11EdgeS003G022082E2AtanDown
  have hBridge10 : (q11EdgeS003G022082E2AtanDown ^ 2) = N3.frac (10748054783024247902929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (143433090753422882124792067818516375423392299906476889572934335939366446679393037142196777848262958421980485649 : Int) * (10748054783024247902929 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1541626717116277833504412032917514672157987828955242723417358024134782699265713634021926306028473617548178748819479855002949229565921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082E2AtanP5 * (q11EdgeS003G022082E2AtanDown ^ 2)) = N3.frac (1541626717116277833504412032917514672157987828955242723417358024134782699265713634021926306028473617548178748819479855002949229565921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1541626717116277833504412032917514672157987828955242723417358024134782699265713634021926306028473617548178748819479855002949229565921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1541626717116277833504412032917514672157987828955242723417358024134782699265713634021926306028473617548178748819479855002949229565921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082E2AtanP5 * (q11EdgeS003G022082E2AtanDown ^ 2)) = q11EdgeS003G022082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082E2AtanDown ^ 2) 5 q11EdgeS003G022082E2AtanP5 q11EdgeS003G022082E2AtanP6 q11EdgeS003G022082E2AtanP5_exact hBridge19
def q11EdgeS003G022082E2AtanSeries : QI := ⟨((14535411579274829014222720512361056016252896549778996176693422846521546482575857447790615605995303254765481314505845975230333803940881129725313148272529383763727 : Rat) / (45045 * 2 ^ 520)), ((14535411579416555763521126678062367575068569321802273509924783199072646056949062704426068353606395691978323191911421998765795251232817578371363854764243425284337 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G022082E2AtanShifted : QI := ⟨((10874620992966574701710526240733505020877877561880596119881503335265777190466345691191879678473986816292809562809427083798781264821925403970790280948062312398798247350488763359 : Rat) / (4295825958251953125 * 2 ^ 520)), ((10874620992980090817800634975913559038528610807040755041310881006421571064296787362553322162753539862104154875587172677227387069595756874104685371667899277924509182805065888801 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G022082E2AtanPositive : QI := ⟨((12286751985480406112172333651951839418400822006891171516576901320251046089887914290055283784946347489382521950410680417182842145863975221302418400310715666218975736927080123359 : Rat) / (4295825958251953125 * 2 ^ 520)), ((12286751985493922228336167327098234291318927316998130039912078311888844890439493391254671442655424817856225713842836186990878795981069663135618586691107335509730264144288969761 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G022082E2AtanValue : QI := ⟨((229051164399 : Rat) / 274877906944), ((458102328799 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_c5dc362ddbda103f : q11EdgeS003G022082E2AtanSeries.lo = N3.frac (14535411579274829014222720512361056016252896549778996176693422846521546482575857447790615605995303254765481314505845975230333803940881129725313148272529383763727) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G022082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_293694ffa4335139 : q11EdgeS003G022082E2AtanSeries.hi = N3.frac (14535411579416555763521126678062367575068569321802273509924783199072646056949062704426068353606395691978323191911421998765795251232817578371363854764243425284337) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G022082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082E2AtanSeries_exact : atser q11EdgeS003G022082E2AtanRatio = q11EdgeS003G022082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G022082E2AtanRatio q11EdgeS003G022082E2AtanDown q11EdgeS003G022082E2AtanUp q11EdgeS003G022082E2AtanH0 q11EdgeS003G022082E2AtanP6 q11EdgeS003G022082E2AtanSeries
    q11EdgeS003G022082E2AtanDown_exact q11EdgeS003G022082E2AtanUp_exact q11EdgeS003G022082E2AtanH0_exact q11EdgeS003G022082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082E2AtanDown = N3.frac (103672825673) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G022082E2AtanUp = N3.frac (51836412837) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G022082E2AtanH0 = N3.frac (8921120231848088243358322392544149764350954827805856961507222700044585574815833339598958687127165411873898311529239626277653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_60c2dac3868f8ed3
  have hBridge7 : q11EdgeS003G022082E2AtanP6 = N3.frac (1541626717116277833504412032917514672157987828955242723417358024134782699265713634021926306028473617548178748819479855002949229565921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8629fe65c24f4ab9
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (103672825673 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103672825673 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G022082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (103672825673 : Int) * (8921120231848088243358322392544149764350954827805856961507222700044585574815833339598958687127165411873898311529239626277653 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (924877742604260195072008157475961913475560569854214341858711770312110689625412388896464251702863568927837903910099905817326789364585469 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G022082E2AtanDown * q11EdgeS003G022082E2AtanH0) = N3.frac (924877742604260195072008157475961913475560569854214341858711770312110689625412388896464251702863568927837903910099905817326789364585469) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (103672825673 : Int) * (1541626717116277833504412032917514672157987828955242723417358024134782699265713634021926306028473617548178748819479855002949229565921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (159824797896435157103537027365021036195054818905732620584249513258353053436710714685894487784542794326352009105005189554256072377657385294689833 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G022082E2AtanDown * q11EdgeS003G022082E2AtanP6) = N3.frac (159824797896435157103537027365021036195054818905732620584249513258353053436710714685894487784542794326352009105005189554256072377657385294689833) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (159824797896435157103537027365021036195054818905732620584249513258353053436710714685894487784542794326352009105005189554256072377657385294689833 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (159824797896435157103537027365021036195054818905732620584249513258353053436710714685894487784542794326352009105005189554256072377657385294689833 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G022082E2AtanDown * q11EdgeS003G022082E2AtanP6) / (13 : Rat)) = N3.frac (159824797896435157103537027365021036195054818905732620584249513258353053436710714685894487784542794326352009105005189554256072377657385294689833) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((924877742604260195072008157475961913475560569854214341858711770312110689625412388896464251702863568927837903910099905817326789364585469 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (159824797896435157103537027365021036195054818905732620584249513258353053436710714685894487784542794326352009105005189554256072377657385294689833 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14535411579274829014222720512361056016252896549778996176693422846521546482575857447790615605995303254765481314505845975230333803940881129725313148272529383763727 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G022082E2AtanDown * q11EdgeS003G022082E2AtanH0) - ((q11EdgeS003G022082E2AtanDown * q11EdgeS003G022082E2AtanP6) / (13 : Rat))) = N3.frac (14535411579274829014222720512361056016252896549778996176693422846521546482575857447790615605995303254765481314505845975230333803940881129725313148272529383763727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((924877742604260195072008157475961913475560569854214341858711770312110689625412388896464251702863568927837903910099905817326789364585469 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (159824797896435157103537027365021036195054818905732620584249513258353053436710714685894487784542794326352009105005189554256072377657385294689833 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14535411579275936600072142807999783527852536145559827906588439573582195331702737834450932011248076503565828196070527594653431489904492124306890313952621584306417 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G022082E2AtanDown * q11EdgeS003G022082E2AtanH0) + ((q11EdgeS003G022082E2AtanDown * q11EdgeS003G022082E2AtanP6) / (13 : Rat))) = N3.frac (14535411579275936600072142807999783527852536145559827906588439573582195331702737834450932011248076503565828196070527594653431489904492124306890313952621584306417) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((51836412837 : Int) * 1099511627776 - (103672825673 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G022082E2AtanUp - q11EdgeS003G022082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((14535411579275936600072142807999783527852536145559827906588439573582195331702737834450932011248076503565828196070527594653431489904492124306890313952621584306417 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14535411579416555763521126678062367575068569321802273509924783199072646056949062704426068353606395691978323191911421998765795251232817578371363854764243425284337 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G022082E2AtanDown * q11EdgeS003G022082E2AtanH0) + ((q11EdgeS003G022082E2AtanDown * q11EdgeS003G022082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G022082E2AtanUp - q11EdgeS003G022082E2AtanDown)) = N3.frac (14535411579416555763521126678062367575068569321802273509924783199072646056949062704426068353606395691978323191911421998765795251232817578371363854764243425284337) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G022082E2AtanSeries.lo = N3.frac (14535411579274829014222720512361056016252896549778996176693422846521546482575857447790615605995303254765481314505845975230333803940881129725313148272529383763727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c5dc362ddbda103f
  have hBridge52 : q11EdgeS003G022082E2AtanSeries.hi = N3.frac (14535411579416555763521126678062367575068569321802273509924783199072646056949062704426068353606395691978323191911421998765795251232817578371363854764243425284337) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_293694ffa4335139
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (14535411579274829014222720512361056016252896549778996176693422846521546482575857447790615605995303254765481314505845975230333803940881129725313148272529383763727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14535411579274829014222720512361056016252896549778996176693422846521546482575857447790615605995303254765481314505845975230333803940881129725313148272529383763727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G022082E2AtanDown * q11EdgeS003G022082E2AtanH0) - ((q11EdgeS003G022082E2AtanDown * q11EdgeS003G022082E2AtanP6) / (13 : Rat))) = q11EdgeS003G022082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (14535411579416555763521126678062367575068569321802273509924783199072646056949062704426068353606395691978323191911421998765795251232817578371363854764243425284337 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14535411579416555763521126678062367575068569321802273509924783199072646056949062704426068353606395691978323191911421998765795251232817578371363854764243425284337 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G022082E2AtanDown * q11EdgeS003G022082E2AtanH0) + ((q11EdgeS003G022082E2AtanDown * q11EdgeS003G022082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G022082E2AtanUp - q11EdgeS003G022082E2AtanDown)) = q11EdgeS003G022082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5b851996bbafa863 : q11EdgeS003G022082E2AtanShifted.lo = N3.frac (10874620992966574701710526240733505020877877561880596119881503335265777190466345691191879678473986816292809562809427083798781264821925403970790280948062312398798247350488763359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G022082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0d2bb5b1b8655b64 : q11EdgeS003G022082E2AtanShifted.hi = N3.frac (10874620992980090817800634975913559038528610807040755041310881006421571064296787362553322162753539862104154875587172677227387069595756874104685371667899277924509182805065888801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G022082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082E2AtanShifted_exact : atanS q11EdgeS003G022082E2AtanReduced = q11EdgeS003G022082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G022082E2AtanReduced q11EdgeS003G022082E2AtanRatio q11EdgeS003G022082E2AtanIndex q11EdgeS003G022082E2AtanSeries q11EdgeS003G022082E2AtanShifted
    q11EdgeS003G022082E2AtanIndex_exact q11EdgeS003G022082E2AtanRatio_exact q11EdgeS003G022082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G022082E2AtanSeries.lo = N3.frac (14535411579274829014222720512361056016252896549778996176693422846521546482575857447790615605995303254765481314505845975230333803940881129725313148272529383763727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c5dc362ddbda103f
  have hBridge9 : q11EdgeS003G022082E2AtanSeries.hi = N3.frac (14535411579416555763521126678062367575068569321802273509924783199072646056949062704426068353606395691978323191911421998765795251232817578371363854764243425284337) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_293694ffa4335139
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (14535411579274829014222720512361056016252896549778996176693422846521546482575857447790615605995303254765481314505845975230333803940881129725313148272529383763727 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10874620992966574701710526240733505020877877561880596119881503335265777190466345691191879678473986816292809562809427083798781264821925403970790280948062312398798247350488763359 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS003G022082E2AtanSeries.lo) = N3.frac (10874620992966574701710526240733505020877877561880596119881503335265777190466345691191879678473986816292809562809427083798781264821925403970790280948062312398798247350488763359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (14535411579416555763521126678062367575068569321802273509924783199072646056949062704426068353606395691978323191911421998765795251232817578371363854764243425284337 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10874620992980090817800634975913559038528610807040755041310881006421571064296787362553322162753539862104154875587172677227387069595756874104685371667899277924509182805065888801 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS003G022082E2AtanSeries.hi) = N3.frac (10874620992980090817800634975913559038528610807040755041310881006421571064296787362553322162753539862104154875587172677227387069595756874104685371667899277924509182805065888801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G022082E2AtanShifted.lo = N3.frac (10874620992966574701710526240733505020877877561880596119881503335265777190466345691191879678473986816292809562809427083798781264821925403970790280948062312398798247350488763359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b851996bbafa863
  have hBridge21 : q11EdgeS003G022082E2AtanShifted.hi = N3.frac (10874620992980090817800634975913559038528610807040755041310881006421571064296787362553322162753539862104154875587172677227387069595756874104685371667899277924509182805065888801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d2bb5b1b8655b64
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (10874620992966574701710526240733505020877877561880596119881503335265777190466345691191879678473986816292809562809427083798781264821925403970790280948062312398798247350488763359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10874620992966574701710526240733505020877877561880596119881503335265777190466345691191879678473986816292809562809427083798781264821925403970790280948062312398798247350488763359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS003G022082E2AtanSeries.lo) = q11EdgeS003G022082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (10874620992980090817800634975913559038528610807040755041310881006421571064296787362553322162753539862104154875587172677227387069595756874104685371667899277924509182805065888801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10874620992980090817800634975913559038528610807040755041310881006421571064296787362553322162753539862104154875587172677227387069595756874104685371667899277924509182805065888801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS003G022082E2AtanSeries.hi) = q11EdgeS003G022082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G022082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_dc15d6455493623c : q11EdgeS003G022082E2AtanPositive.lo = N3.frac (12286751985480406112172333651951839418400822006891171516576901320251046089887914290055283784946347489382521950410680417182842145863975221302418400310715666218975736927080123359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G022082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2e77315e67685480 : q11EdgeS003G022082E2AtanPositive.hi = N3.frac (12286751985493922228336167327098234291318927316998130039912078311888844890439493391254671442655424817856225713842836186990878795981069663135618586691107335509730264144288969761) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G022082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082E2AtanPositive_exact : atanP q11EdgeS003G022082E2AtanMagnitude = q11EdgeS003G022082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G022082E2AtanMagnitude q11EdgeS003G022082E2AtanReduced q11EdgeS003G022082E2AtanShifted q11EdgeS003G022082E2AtanPositive
    q11EdgeS003G022082E2AtanReduced_exact q11EdgeS003G022082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082E2AtanMagnitude = N3.frac (1810193008817477255729) (1644631753450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1644631753450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1644631753449999999999 rfl
  have hInt7 : (1 : Int) * 1644631753450000000000 < (1810193008817477255729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165561255367477255728 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G022082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G022082E2AtanShifted.lo = N3.frac (10874620992966574701710526240733505020877877561880596119881503335265777190466345691191879678473986816292809562809427083798781264821925403970790280948062312398798247350488763359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b851996bbafa863
  have hBridge24 : q11EdgeS003G022082E2AtanShifted.hi = N3.frac (10874620992980090817800634975913559038528610807040755041310881006421571064296787362553322162753539862104154875587172677227387069595756874104685371667899277924509182805065888801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d2bb5b1b8655b64
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (10874620992980090817800634975913559038528610807040755041310881006421571064296787362553322162753539862104154875587172677227387069595756874104685371667899277924509182805065888801 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (12286751985480406112172333651951839418400822006891171516576901320251046089887914290055283784946347489382521950410680417182842145863975221302418400310715666218975736927080123359 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G022082E2AtanShifted.hi) = N3.frac (12286751985480406112172333651951839418400822006891171516576901320251046089887914290055283784946347489382521950410680417182842145863975221302418400310715666218975736927080123359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (10874620992966574701710526240733505020877877561880596119881503335265777190466345691191879678473986816292809562809427083798781264821925403970790280948062312398798247350488763359 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (12286751985493922228336167327098234291318927316998130039912078311888844890439493391254671442655424817856225713842836186990878795981069663135618586691107335509730264144288969761 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G022082E2AtanShifted.lo) = N3.frac (12286751985493922228336167327098234291318927316998130039912078311888844890439493391254671442655424817856225713842836186990878795981069663135618586691107335509730264144288969761) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G022082E2AtanPositive.lo = N3.frac (12286751985480406112172333651951839418400822006891171516576901320251046089887914290055283784946347489382521950410680417182842145863975221302418400310715666218975736927080123359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc15d6455493623c
  have hBridge46 : q11EdgeS003G022082E2AtanPositive.hi = N3.frac (12286751985493922228336167327098234291318927316998130039912078311888844890439493391254671442655424817856225713842836186990878795981069663135618586691107335509730264144288969761) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e77315e67685480
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (12286751985480406112172333651951839418400822006891171516576901320251046089887914290055283784946347489382521950410680417182842145863975221302418400310715666218975736927080123359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (12286751985480406112172333651951839418400822006891171516576901320251046089887914290055283784946347489382521950410680417182842145863975221302418400310715666218975736927080123359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G022082E2AtanShifted.hi) = q11EdgeS003G022082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (12286751985493922228336167327098234291318927316998130039912078311888844890439493391254671442655424817856225713842836186990878795981069663135618586691107335509730264144288969761 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (12286751985493922228336167327098234291318927316998130039912078311888844890439493391254671442655424817856225713842836186990878795981069663135618586691107335509730264144288969761 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G022082E2AtanShifted.lo) = q11EdgeS003G022082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G022082E2AtanValue_exact : atanI q11EdgeS003G022082E2AtanArgument = q11EdgeS003G022082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G022082E2AtanArgument q11EdgeS003G022082E2AtanMagnitude q11EdgeS003G022082E2AtanPositive q11EdgeS003G022082E2AtanValue
    q11EdgeS003G022082E2AtanMagnitude_exact q11EdgeS003G022082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082E2AtanArgument = N3.frac (1810193008817477255729) (1644631753450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1644631753450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1644631753449999999999 rfl
  have hInt7 : (0 : Int) * 1644631753450000000000 ≤ (1810193008817477255729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1810193008817477255729 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G022082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G022082E2AtanPositive.lo = N3.frac (12286751985480406112172333651951839418400822006891171516576901320251046089887914290055283784946347489382521950410680417182842145863975221302418400310715666218975736927080123359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc15d6455493623c
  have hBridge10 : q11EdgeS003G022082E2AtanPositive.hi = N3.frac (12286751985493922228336167327098234291318927316998130039912078311888844890439493391254671442655424817856225713842836186990878795981069663135618586691107335509730264144288969761) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e77315e67685480
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (916204657596 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (12286751985480406112172333651951839418400822006891171516576901320251046089887914290055283784946347489382521950410680417182842145863975221302418400310715666218975736927080123359 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6165428694459062026548954456853837832396370250117362044544881215834167681527771487789297465826659803081162962980839853646660156556681111848564338927025336143018649228970819584 rfl
  have hInt13 : (12286751985480406112172333651951839418400822006891171516576901320251046089887914290055283784946347489382521950410680417182842145863975221302418400310715666218975736927080123359 : Int) * 1099511627776 < ((916204657596 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8579559298809109026925458532506082548763493846283623299682604751754867004377085044682392665055375472805006105671754486214358975554259641160154013599318855856981350771029180415 rfl
  have hBridge14 : (rdn q11EdgeS003G022082E2AtanPositive.lo) = N3.frac (916204657596) 1099511627776 := root129_rdn_cert (916204657596 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((916204657598 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (12286751985493922228336167327098234291318927316998130039912078311888844890439493391254671442655424817856225713842836186990878795981069663135618586691107335509730264144288969761 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6281567585697159833811563287740546108727736810494111217056294652292237202584672417469135816124083070101808896752977730698331767989826765210875816708062791977612876039151681535 rfl
  have hInt17 : (12286751985493922228336167327098234291318927316998130039912078311888844890439493391254671442655424817856225713842836186990878795981069663135618586691107335509730264144288969761 : Int) * 1099511627776 ≤ (916204657598 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8463420407571011219662849701619374272432127285906874127171191315296797483320184115002554314757952205784360171899616609162687364121113987797842535818281400022387123960848318464 rfl
  have hBridge18 : (rup q11EdgeS003G022082E2AtanPositive.hi) = N3.frac (916204657598) 1099511627776 := root129_rup_cert (916204657598 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G022082E2AtanValue.lo = N3.frac (229051164399) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G022082E2AtanValue.hi = N3.frac (458102328799) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (916204657596 : Int) * 274877906944 = (229051164399 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G022082E2AtanPositive.lo) = q11EdgeS003G022082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (916204657598 : Int) * 549755813888 = (458102328799 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G022082E2AtanPositive.hi) = q11EdgeS003G022082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G022082E2 : EV := ⟨⟨((-381611591767 : Rat) / 1099511627776), ((-381611591765 : Rat) / 1099511627776)⟩, ⟨((-1617412793295 : Rat) / 2199023255552), ((-1617412793293 : Rat) / 2199023255552)⟩, ⟨((229051164399 : Rat) / 274877906944), ((458102328799 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G022082E2AtU_exact : edge q11EdgeS003G022082E2U q11EdgeS003G022082Y = q11EdgeS003G022082E2 := by
  refine q11Edge082_exact q11EdgeS003G022082E2U q11EdgeS003G022082Y q11EdgeS003G022082E2LogArgument q11EdgeS003G022082E2AtanArgument q11EdgeS003G022082E2LogValue q11EdgeS003G022082E2AtanValue q11EdgeS003G022082E2
    q11EdgeS003G022082E2LogArgument_exact q11EdgeS003G022082E2AtanArgument_exact q11EdgeS003G022082E2LogValue_exact q11EdgeS003G022082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082E2U = N3.frac (1810193008817477255729) (5103156446461967605000) := rfl
  have hBridge5 : q11EdgeS003G022082Y = N3.frac (328926350690000000) (1020631289292393521) := rfl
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
  have hInt17 : 0 < (5103156446461967605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5103156446461967604999 rfl
  have hInt18 : (0 : Int) * 5103156446461967605000 ≤ (1810193008817477255729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1810193008817477255729 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G022082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1020631289292393521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1020631289292393520 rfl
  have hInt22 : (0 : Int) * 1020631289292393521 ≤ (328926350690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 328926350690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G022082E2LogValue.lo = N3.frac (-1617412793295) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G022082E2LogValue.hi = N3.frac (-1617412793293) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1617412793295 : Int) * (2199023255552 : Int) = (-1617412793295 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082E2LogValue.lo) = N3.frac (-1617412793295) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1617412793293 : Int) * (2199023255552 : Int) = (-1617412793293 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082E2LogValue.hi) = N3.frac (-1617412793293) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G022082E2AtanValue.lo = N3.frac (229051164399) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G022082E2AtanValue.hi = N3.frac (458102328799) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1617412793295 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3816436048847 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082E2LogValue.lo) - (1 : Rat)) = N3.frac (-3816436048847) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11221959702489971594898660392960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1810193008817477255729 : Int) * (-3816436048847 : Int) * (11221959702489971594898660392960000 : Int) = (-6908485854221835529652673354594463 : Int) * 5103156446461967605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082E2LogValue.lo) - (1 : Rat))) = N3.frac (-6908485854221835529652673354594463) (11221959702489971594898660392960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2191789004392572577128644608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (328926350690000000 : Int) * (229051164399 : Int) * (2191789004392572577128644608 : Int) = (588601278336393102228984375 : Int) * 1020631289292393521 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G022082Y * q11EdgeS003G022082E2AtanValue.lo) = N3.frac (588601278336393102228984375) (2191789004392572577128644608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11221959702489971594898660392960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2191789004392572577128644608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11221959702489971594898660392960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-6908485854221835529652673354594463 : Int) * 2191789004392572577128644608 + (588601278336393102228984375 : Int) * 11221959702489971594898660392960000) * (11221959702489971594898660392960000 : Int) = (-3894847309139502846240273354594463 : Int) * 11221959702489971594898660392960000 * 2191789004392572577128644608 := rfl
  have hBridge57 : ((q11EdgeS003G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082E2AtanValue.lo)) = N3.frac (-3894847309139502846240273354594463) (11221959702489971594898660392960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1617412793293 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3816436048845 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082E2LogValue.hi) - (1 : Rat)) = N3.frac (-3816436048845) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2244391940497994318979732078592000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1810193008817477255729 : Int) * (-3816436048845 : Int) * (2244391940497994318979732078592000 : Int) = (-1381697170843643028727007680016601 : Int) * 5103156446461967605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082E2LogValue.hi) - (1 : Rat))) = N3.frac (-1381697170843643028727007680016601) (2244391940497994318979732078592000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4383578008785145154257289216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (328926350690000000 : Int) * (458102328799 : Int) * (4383578008785145154257289216 : Int) = (1177202556675355941572734375 : Int) * 1020631289292393521 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G022082Y * q11EdgeS003G022082E2AtanValue.hi) = N3.frac (1177202556675355941572734375) (4383578008785145154257289216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2244391940497994318979732078592000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4383578008785145154257289216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2244391940497994318979732078592000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1381697170843643028727007680016601 : Int) * 4383578008785145154257289216 + (1177202556675355941572734375 : Int) * 2244391940497994318979732078592000) * (2244391940497994318979732078592000 : Int) = (-778969461825860786641767680016601 : Int) * 2244391940497994318979732078592000 * 4383578008785145154257289216 := rfl
  have hBridge77 : ((q11EdgeS003G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082E2AtanValue.hi)) = N3.frac (-778969461825860786641767680016601) (2244391940497994318979732078592000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11221959702489971594898660392960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-381611591767 : Int) * 11221959702489971594898660392960000 ≤ (-3894847309139502846240273354594463 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1379557350865491896065259273715712 rfl
  have hInt80 : (-3894847309139502846240273354594463 : Int) * 1099511627776 < ((-381611591767 : Int)+1) * 11221959702489971594898660392960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9842402351624479698833401119244287 rfl
  have hBridge81 : (rdn ((q11EdgeS003G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082E2AtanValue.lo))) = N3.frac (-381611591767) 1099511627776 := root129_rdn_cert (-381611591767 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2244391940497994318979732078592000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-381611591765 : Int)-1) * 2244391940497994318979732078592000 < (-778969461825860786641767680016601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274284223422885158624859860762623 rfl
  have hInt84 : (-778969461825860786641767680016601 : Int) * 1099511627776 ≤ (-381611591765 : Int) * 2244391940497994318979732078592000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1970107717075109160354872217829376 rfl
  have hBridge85 : (rup ((q11EdgeS003G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082E2AtanValue.hi))) = N3.frac (-381611591765) 1099511627776 := root129_rup_cert (-381611591765 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G022082E2.g.lo = N3.frac (-381611591767) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-381611591767 : Int) * 1099511627776 = (-381611591767 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082E2AtanValue.lo))) = q11EdgeS003G022082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G022082E2.g.hi = N3.frac (-381611591765) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-381611591765 : Int) * 1099511627776 = (-381611591765 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G022082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082E2AtanValue.hi))) = q11EdgeS003G022082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G022082E2.l.lo = N3.frac (-1617412793295) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1617412793295 : Int) * 2199023255552 = (-1617412793295 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082E2LogValue.lo) = q11EdgeS003G022082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G022082E2.l.hi = N3.frac (-1617412793293) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1617412793293 : Int) * 2199023255552 = (-1617412793293 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082E2LogValue.hi) = q11EdgeS003G022082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G022082E2.a.lo = N3.frac (229051164399) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (229051164399 : Int) * 274877906944 = (229051164399 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G022082E2AtanValue.lo = q11EdgeS003G022082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G022082E2.a.hi = N3.frac (458102328799) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (458102328799 : Int) * 549755813888 = (458102328799 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G022082E2AtanValue.hi = q11EdgeS003G022082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G022082E2_exact : edge (q11EdgeS003G022082X - 2) q11EdgeS003G022082Y = q11EdgeS003G022082E2 := by
  rw [q11EdgeS003G022082E2U_exact]
  exact q11EdgeS003G022082E2AtU_exact

end Li2Lean.P0.Q11Data
end
