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
def q11EdgeS003G022082P08U : Rat := ((5637560343663952959479 : Rat) / 5103156446461967605000)
def q11EdgeS003G022082P08LogArgument : Rat := ((34486900232908448984295926214994922615951441 : Rat) / 26042205717066336838811277728069436025000000)
def q11EdgeS003G022082P08AtanArgument : Rat := ((805365763380564708497 : Rat) / 234947393350000000000)
theorem q11EdgeS003G022082P08U_exact : q11EdgeS003G022082X - pinnedEdge 8 = q11EdgeS003G022082P08U := by
  have hBridge1 : q11EdgeS003G022082X = N3.frac (12016505901741412465729) (5103156446461967605000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12016505901741412465729 : Int) * 32 - (40 : Int) * 5103156446461967605000) * (5103156446461967605000 : Int) = (5637560343663952959479 : Int) * 5103156446461967605000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G022082X - pinnedEdge 8) = N3.frac (5637560343663952959479) (5103156446461967605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G022082P08U = N3.frac (5637560343663952959479) (5103156446461967605000) := rfl
  have hInt9 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5637560343663952959479 : Int) * 5103156446461967605000 = (5637560343663952959479 : Int) * 5103156446461967605000 := rfl
  have hBridge12 : (q11EdgeS003G022082X - pinnedEdge 8) = q11EdgeS003G022082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G022082P08LogArgument_exact : q11EdgeS003G022082P08U ^ 2 + q11EdgeS003G022082Y ^ 2 = q11EdgeS003G022082P08LogArgument := by
  have hBridge1 : q11EdgeS003G022082P08U = N3.frac (5637560343663952959479) (5103156446461967605000) := rfl
  have hInt2 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5637560343663952959479 : Int) * (5637560343663952959479 : Int) * (26042205717066336838811277728069436025000000 : Int) = (31782086628452427397393426214994922615951441 : Int) * 5103156446461967605000 * 5103156446461967605000 := rfl
  have hBridge6 : (q11EdgeS003G022082P08U * q11EdgeS003G022082P08U) = N3.frac (31782086628452427397393426214994922615951441) (26042205717066336838811277728069436025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P08U ^ 2) = (q11EdgeS003G022082P08U * q11EdgeS003G022082P08U) := pow_two q11EdgeS003G022082P08U
  have hBridge8 : (q11EdgeS003G022082P08U ^ 2) = N3.frac (31782086628452427397393426214994922615951441) (26042205717066336838811277728069436025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((31782086628452427397393426214994922615951441 : Int) * 1041688228682653473552451109122777441 + (108192544178240863476100000000000000 : Int) * 26042205717066336838811277728069436025000000) * (26042205717066336838811277728069436025000000 : Int) = (34486900232908448984295926214994922615951441 : Int) * 26042205717066336838811277728069436025000000 * 1041688228682653473552451109122777441 := rfl
  have hBridge21 : ((q11EdgeS003G022082P08U ^ 2) + (q11EdgeS003G022082Y ^ 2)) = N3.frac (34486900232908448984295926214994922615951441) (26042205717066336838811277728069436025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G022082P08LogArgument = N3.frac (34486900232908448984295926214994922615951441) (26042205717066336838811277728069436025000000) := rfl
  have hInt23 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34486900232908448984295926214994922615951441 : Int) * 26042205717066336838811277728069436025000000 = (34486900232908448984295926214994922615951441 : Int) * 26042205717066336838811277728069436025000000 := rfl
  have hBridge26 : ((q11EdgeS003G022082P08U ^ 2) + (q11EdgeS003G022082Y ^ 2)) = q11EdgeS003G022082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G022082P08AtanArgument_exact : q11EdgeS003G022082P08U / q11EdgeS003G022082Y = q11EdgeS003G022082P08AtanArgument := by
  have hBridge1 : q11EdgeS003G022082P08U = N3.frac (5637560343663952959479) (5103156446461967605000) := rfl
  have hBridge2 : q11EdgeS003G022082Y = N3.frac (328926350690000000) (1020631289292393521) := rfl
  have hInt3 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (234947393350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (328926350690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5637560343663952959479 : Int) * 1020631289292393521 * (234947393350000000000 : Int) = (805365763380564708497 : Int) * 5103156446461967605000 * (328926350690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G022082P08U / q11EdgeS003G022082Y) = N3.frac (805365763380564708497) (234947393350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G022082P08AtanArgument = N3.frac (805365763380564708497) (234947393350000000000) := rfl
  have hInt10 : (234947393350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (234947393350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (805365763380564708497 : Int) * 234947393350000000000 = (805365763380564708497 : Int) * 234947393350000000000 := rfl
  have hBridge13 : (q11EdgeS003G022082P08U / q11EdgeS003G022082Y) = q11EdgeS003G022082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G022082P08LogK : Int := 0
def q11EdgeS003G022082P08LogDown : Rat := ((364012444107 : Rat) / 274877906944)
def q11EdgeS003G022082P08LogUp : Rat := ((1456049776429 : Rat) / 1099511627776)
def q11EdgeS003G022082P08LogY : Rat := ((89134537163 : Rat) / 638890351051)
theorem q11EdgeS003G022082P08LogK_exact : logRed q11EdgeS003G022082P08LogArgument = q11EdgeS003G022082P08LogK := by
  have hBridge1 : q11EdgeS003G022082P08LogArgument = N3.frac (34486900232908448984295926214994922615951441) (26042205717066336838811277728069436025000000) := rfl
  have hInt2 : (26042205717066336838811277728069436025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11463817182860761150454584816132485611698161 : Int) * 34486900232908448984295926214994922615951441 + (-15181184104330051493400526478755020995256269 : Int) * 26042205717066336838811277728069436025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G022082P08LogArgument.num = (34486900232908448984295926214994922615951441 : Int) ∧ q11EdgeS003G022082P08LogArgument.den = (26042205717066336838811277728069436025000000 : Nat) := N3.canonical hInt2 (11463817182860761150454584816132485611698161) (-15181184104330051493400526478755020995256269) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 34486900232908448984295926214994922615951441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (34486900232908448984295926214994922615951441 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 34486900232908448984295926214994922615951441 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26042205717066336838811277728069436025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26042205717066336838811277728069436025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26042205717066336838811277728069436025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34486900232908448984295926214994922615951441 : Int) * 1 * (26042205717066336838811277728069436025000000 : Int) = (34486900232908448984295926214994922615951441 : Int) * 26042205717066336838811277728069436025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G022082P08LogArgument / pow2z (0 : Int)) = N3.frac (34486900232908448984295926214994922615951441) (26042205717066336838811277728069436025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (26042205717066336838811277728069436025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26042205717066336838811277728069436024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (34486900232908448984295926214994922615951441 : Int) * 3 ≤ (4 : Int) * 26042205717066336838811277728069436025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 708122169540000402357332267292976252145677 rfl
  have hBridge42 : (q11EdgeS003G022082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (26042205717066336838811277728069436025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26042205717066336838811277728069436024999999 rfl
  have hInt45 : (2 : Int) * 26042205717066336838811277728069436025000000 ≤ (34486900232908448984295926214994922615951441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51376289264592673275265223188845895797854323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G022082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G022082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G022082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 34486900232908448984295926214994922615951441 : Int) - (Nat.log2 26042205717066336838811277728069436025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G022082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS003G022082P08LogDown_exact : rdn (q11EdgeS003G022082P08LogArgument / pow2z q11EdgeS003G022082P08LogK) = q11EdgeS003G022082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G022082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G022082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G022082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P08LogArgument = N3.frac (34486900232908448984295926214994922615951441) (26042205717066336838811277728069436025000000) := rfl
  have hInt10 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34486900232908448984295926214994922615951441 : Int) * 1 * (26042205717066336838811277728069436025000000 : Int) = (34486900232908448984295926214994922615951441 : Int) * 26042205717066336838811277728069436025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P08LogArgument / pow2z q11EdgeS003G022082P08LogK) = N3.frac (34486900232908448984295926214994922615951441) (26042205717066336838811277728069436025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (26042205717066336838811277728069436025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1456049776428 : Int) * 26042205717066336838811277728069436025000000 ≤ (34486900232908448984295926214994922615951441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7259087310566484694139800778625978182825216 rfl
  have hInt18 : (34486900232908448984295926214994922615951441 : Int) * 1099511627776 < ((1456049776428 : Int)+1) * 26042205717066336838811277728069436025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18783118406499852144671476949443457842174783 rfl
  have hBridge19 : (rdn (q11EdgeS003G022082P08LogArgument / pow2z q11EdgeS003G022082P08LogK)) = N3.frac (1456049776428) 1099511627776 := root129_rdn_cert (1456049776428 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G022082P08LogDown = N3.frac (364012444107) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1456049776428 : Int) * 274877906944 = (364012444107 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G022082P08LogArgument / pow2z q11EdgeS003G022082P08LogK)) = q11EdgeS003G022082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G022082P08LogUp_exact : rup (q11EdgeS003G022082P08LogArgument / pow2z q11EdgeS003G022082P08LogK) = q11EdgeS003G022082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G022082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G022082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G022082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P08LogArgument = N3.frac (34486900232908448984295926214994922615951441) (26042205717066336838811277728069436025000000) := rfl
  have hInt10 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34486900232908448984295926214994922615951441 : Int) * 1 * (26042205717066336838811277728069436025000000 : Int) = (34486900232908448984295926214994922615951441 : Int) * 26042205717066336838811277728069436025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P08LogArgument / pow2z q11EdgeS003G022082P08LogK) = N3.frac (34486900232908448984295926214994922615951441) (26042205717066336838811277728069436025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (26042205717066336838811277728069436025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1456049776429 : Int)-1) * 26042205717066336838811277728069436025000000 < (34486900232908448984295926214994922615951441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7259087310566484694139800778625978182825215 rfl
  have hInt18 : (34486900232908448984295926214994922615951441 : Int) * 1099511627776 ≤ (1456049776429 : Int) * 26042205717066336838811277728069436025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18783118406499852144671476949443457842174784 rfl
  have hBridge19 : (rup (q11EdgeS003G022082P08LogArgument / pow2z q11EdgeS003G022082P08LogK)) = N3.frac (1456049776429) 1099511627776 := root129_rup_cert (1456049776429 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G022082P08LogUp = N3.frac (1456049776429) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1456049776429 : Int) * 1099511627776 = (1456049776429 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G022082P08LogArgument / pow2z q11EdgeS003G022082P08LogK)) = q11EdgeS003G022082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G022082P08LogY_exact : logCoordinate q11EdgeS003G022082P08LogDown = q11EdgeS003G022082P08LogY := by
  have hBridge1 : q11EdgeS003G022082P08LogDown = N3.frac (364012444107) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((364012444107 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (89134537163 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G022082P08LogDown - (1 : Rat)) = N3.frac (89134537163) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((364012444107 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (638890351051 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G022082P08LogDown + (1 : Rat)) = N3.frac (638890351051) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (638890351051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (638890351051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89134537163 : Int) * 274877906944 * (638890351051 : Int) = (89134537163 : Int) * 274877906944 * (638890351051 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G022082P08LogDown - (1 : Rat)) / (q11EdgeS003G022082P08LogDown + (1 : Rat))) = N3.frac (89134537163) (638890351051) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G022082P08LogDown = ((q11EdgeS003G022082P08LogDown - (1 : Rat)) / (q11EdgeS003G022082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G022082P08LogDown = N3.frac (89134537163) (638890351051) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G022082P08LogY = N3.frac (89134537163) (638890351051) := rfl
  have hInt23 : (638890351051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (638890351051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (89134537163 : Int) * 638890351051 = (89134537163 : Int) * 638890351051 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G022082P08LogDown = q11EdgeS003G022082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G022082P08LogH0 : Rat := ((5645602469777964462035458444757479654042810250414445734728809080811749600541024357066854516826791183545687059306162957844 : Rat) / 5608781100495576359188465857058656904097170166591798596218965499271558367546329102479472005811787434885424476641533385495)
def q11EdgeS003G022082P08LogH1 : Rat := ((4634553577953708352896922075525570818135578717336831224136214859190570711490982909446072569059621 : Rat) / 13740920670618283485495588459415181378147474681744754268134278704021560324224692674100056598308495)
def q11EdgeS003G022082P08LogH2 : Rat := ((6827806398636348943727609900143972129632807188577316024985213613139736224 : Rat) / 33663802793006457807261827228588419530164364822585497796308197789297431495)
def q11EdgeS003G022082P08LogH3 : Rat := ((16748237917939017408235881781389890038322687979455 : Rat) / 115461860519540644710319660610482130764488035056293)
def q11EdgeS003G022082P08LogH4 : Rat := ((4561494378764130237647732 : Rat) / 40409907185940931663655499)
def q11EdgeS003G022082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G022082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G022082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G022082P08LogP1 : Rat := ((7944965715262228088569 : Rat) / 408180880666070016804601)
def q11EdgeS003G022082P08LogP2 : Rat := ((63122480216692247571450140394104551308467761 : Rat) / 166611631341328491645482915743841458534614769201)
def q11EdgeS003G022082P08LogP3 : Rat := ((501505941183938164994421103271479150842267483173777003871189124009 : Rat) / 68007682410114056176286519653713978848816898631485854133955955129893801)
def q11EdgeS003G022082P08LogP4 : Rat := ((3984447508706704173923350273614752583238684657093700711338501779921777988912981576353121 : Rat) / 27759435698218754516152703958414507834641362993423745996230866068730424897423621563838498178401)
def q11EdgeS003G022082P08LogP5 : Rat := ((31656298850936762706680087982568732667805692986488519039182936745209852451040380886920829111084306449607573849 : Rat) / 11330870910092073452905991630421529099186202356751108275189829291457693671810765863594892941033914009869544397255623001)
def q11EdgeS003G022082P08LogP6 : Rat := ((251508209042787646076514078834357540956158461217610676922776507544614474121940956002150117942349711166517878485929219845568780232081 : Rat) / 4625044866794936800527598212359356002703779107504953442217032686554698354254656128718370717946529313759939933616129622344229339942309538227601)
theorem q11EdgeS003G022082P08LogH6_exact : hsum (q11EdgeS003G022082P08LogY ^ 2) 6 0 = q11EdgeS003G022082P08LogH6 := by
  have hBridge1 : q11EdgeS003G022082P08LogY = N3.frac (89134537163) (638890351051) := rfl
  have hInt2 : (638890351051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (638890351051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (408180880666070016804601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89134537163 : Int) * (89134537163 : Int) * (408180880666070016804601 : Int) = (7944965715262228088569 : Int) * 638890351051 * 638890351051 := rfl
  have hBridge6 : (q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogY) = N3.frac (7944965715262228088569) (408180880666070016804601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P08LogY ^ 2) = (q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogY) := pow_two q11EdgeS003G022082P08LogY
  have hBridge8 : (q11EdgeS003G022082P08LogY ^ 2) = N3.frac (7944965715262228088569) (408180880666070016804601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G022082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G022082P08LogH5_exact : hsum (q11EdgeS003G022082P08LogY ^ 2) 5 1 = q11EdgeS003G022082P08LogH5 := by
  have hBridge1 : q11EdgeS003G022082P08LogY = N3.frac (89134537163) (638890351051) := rfl
  have hInt2 : (638890351051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (638890351051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (408180880666070016804601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89134537163 : Int) * (89134537163 : Int) * (408180880666070016804601 : Int) = (7944965715262228088569 : Int) * 638890351051 * 638890351051 := rfl
  have hBridge6 : (q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogY) = N3.frac (7944965715262228088569) (408180880666070016804601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P08LogY ^ 2) = (q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogY) := pow_two q11EdgeS003G022082P08LogY
  have hBridge8 : (q11EdgeS003G022082P08LogY ^ 2) = N3.frac (7944965715262228088569) (408180880666070016804601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (408180880666070016804601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7944965715262228088569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 408180880666070016804601 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G022082P08LogY ^ 2) * q11EdgeS003G022082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G022082P08LogY ^ 2) * q11EdgeS003G022082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G022082P08LogY ^ 2) * q11EdgeS003G022082P08LogH6)) = q11EdgeS003G022082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P08LogY ^ 2) 5 0 q11EdgeS003G022082P08LogH6 q11EdgeS003G022082P08LogH5 q11EdgeS003G022082P08LogH6_exact hBridge32
theorem q11EdgeS003G022082P08LogH4_exact : hsum (q11EdgeS003G022082P08LogY ^ 2) 4 2 = q11EdgeS003G022082P08LogH4 := by
  have hBridge1 : q11EdgeS003G022082P08LogY = N3.frac (89134537163) (638890351051) := rfl
  have hInt2 : (638890351051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (638890351051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (408180880666070016804601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89134537163 : Int) * (89134537163 : Int) * (408180880666070016804601 : Int) = (7944965715262228088569 : Int) * 638890351051 * 638890351051 := rfl
  have hBridge6 : (q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogY) = N3.frac (7944965715262228088569) (408180880666070016804601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P08LogY ^ 2) = (q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogY) := pow_two q11EdgeS003G022082P08LogY
  have hBridge8 : (q11EdgeS003G022082P08LogY ^ 2) = N3.frac (7944965715262228088569) (408180880666070016804601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P08LogH4 = N3.frac (4561494378764130237647732) (40409907185940931663655499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (408180880666070016804601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4489989687326770184850611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7944965715262228088569 : Int) * (1 : Int) * (4489989687326770184850611 : Int) = (7944965715262228088569 : Int) * 408180880666070016804601 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G022082P08LogY ^ 2) * q11EdgeS003G022082P08LogH5) = N3.frac (7944965715262228088569) (4489989687326770184850611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4489989687326770184850611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40409907185940931663655499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4489989687326770184850611 + (7944965715262228088569 : Int) * 9) * (40409907185940931663655499 : Int) = (4561494378764130237647732 : Int) * 9 * 4489989687326770184850611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G022082P08LogY ^ 2) * q11EdgeS003G022082P08LogH5)) = N3.frac (4561494378764130237647732) (40409907185940931663655499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40409907185940931663655499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40409907185940931663655499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4561494378764130237647732 : Int) * 40409907185940931663655499 = (4561494378764130237647732 : Int) * 40409907185940931663655499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G022082P08LogY ^ 2) * q11EdgeS003G022082P08LogH5)) = q11EdgeS003G022082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P08LogY ^ 2) 4 1 q11EdgeS003G022082P08LogH5 q11EdgeS003G022082P08LogH4 q11EdgeS003G022082P08LogH5_exact hBridge32
theorem q11EdgeS003G022082P08LogH3_exact : hsum (q11EdgeS003G022082P08LogY ^ 2) 3 3 = q11EdgeS003G022082P08LogH3 := by
  have hBridge1 : q11EdgeS003G022082P08LogY = N3.frac (89134537163) (638890351051) := rfl
  have hInt2 : (638890351051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (638890351051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (408180880666070016804601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89134537163 : Int) * (89134537163 : Int) * (408180880666070016804601 : Int) = (7944965715262228088569 : Int) * 638890351051 * 638890351051 := rfl
  have hBridge6 : (q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogY) = N3.frac (7944965715262228088569) (408180880666070016804601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P08LogY ^ 2) = (q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogY) := pow_two q11EdgeS003G022082P08LogY
  have hBridge8 : (q11EdgeS003G022082P08LogY ^ 2) = N3.frac (7944965715262228088569) (408180880666070016804601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P08LogH3 = N3.frac (16748237917939017408235881781389890038322687979455) (115461860519540644710319660610482130764488035056293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P08LogH4 = N3.frac (4561494378764130237647732) (40409907185940931663655499) := rfl
  have hInt19 : (408180880666070016804601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40409907185940931663655499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16494551502791520672902808658640304394926862150899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7944965715262228088569 : Int) * (4561494378764130237647732 : Int) * (16494551502791520672902808658640304394926862150899 : Int) = (36240916449642390761867588964226520485117975508 : Int) * 408180880666070016804601 * 40409907185940931663655499 := rfl
  have hBridge23 : ((q11EdgeS003G022082P08LogY ^ 2) * q11EdgeS003G022082P08LogH4) = N3.frac (36240916449642390761867588964226520485117975508) (16494551502791520672902808658640304394926862150899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16494551502791520672902808658640304394926862150899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (115461860519540644710319660610482130764488035056293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16494551502791520672902808658640304394926862150899 + (36240916449642390761867588964226520485117975508 : Int) * 7) * (115461860519540644710319660610482130764488035056293 : Int) = (16748237917939017408235881781389890038322687979455 : Int) * 7 * 16494551502791520672902808658640304394926862150899 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G022082P08LogY ^ 2) * q11EdgeS003G022082P08LogH4)) = N3.frac (16748237917939017408235881781389890038322687979455) (115461860519540644710319660610482130764488035056293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (115461860519540644710319660610482130764488035056293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (115461860519540644710319660610482130764488035056293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16748237917939017408235881781389890038322687979455 : Int) * 115461860519540644710319660610482130764488035056293 = (16748237917939017408235881781389890038322687979455 : Int) * 115461860519540644710319660610482130764488035056293 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G022082P08LogY ^ 2) * q11EdgeS003G022082P08LogH4)) = q11EdgeS003G022082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P08LogY ^ 2) 3 2 q11EdgeS003G022082P08LogH4 q11EdgeS003G022082P08LogH3 q11EdgeS003G022082P08LogH4_exact hBridge32
theorem q11EdgeS003G022082P08LogH2_exact : hsum (q11EdgeS003G022082P08LogY ^ 2) 2 4 = q11EdgeS003G022082P08LogH2 := by
  have hBridge1 : q11EdgeS003G022082P08LogY = N3.frac (89134537163) (638890351051) := rfl
  have hInt2 : (638890351051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (638890351051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (408180880666070016804601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89134537163 : Int) * (89134537163 : Int) * (408180880666070016804601 : Int) = (7944965715262228088569 : Int) * 638890351051 * 638890351051 := rfl
  have hBridge6 : (q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogY) = N3.frac (7944965715262228088569) (408180880666070016804601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P08LogY ^ 2) = (q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogY) := pow_two q11EdgeS003G022082P08LogY
  have hBridge8 : (q11EdgeS003G022082P08LogY ^ 2) = N3.frac (7944965715262228088569) (408180880666070016804601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P08LogH2 = N3.frac (6827806398636348943727609900143972129632807188577316024985213613139736224) (33663802793006457807261827228588419530164364822585497796308197789297431495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P08LogH3 = N3.frac (16748237917939017408235881781389890038322687979455) (115461860519540644710319660610482130764488035056293) := rfl
  have hInt19 : (408180880666070016804601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (115461860519540644710319660610482130764488035056293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6732760558601291561452365445717683906032872964517099559261639557859486299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7944965715262228088569 : Int) * (16748237917939017408235881781389890038322687979455 : Int) * (6732760558601291561452365445717683906032872964517099559261639557859486299 : Int) = (19009168007011476455048890885257644719986844812043293144714811056049985 : Int) * 408180880666070016804601 * 115461860519540644710319660610482130764488035056293 := rfl
  have hBridge23 : ((q11EdgeS003G022082P08LogY ^ 2) * q11EdgeS003G022082P08LogH3) = N3.frac (19009168007011476455048890885257644719986844812043293144714811056049985) (6732760558601291561452365445717683906032872964517099559261639557859486299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6732760558601291561452365445717683906032872964517099559261639557859486299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33663802793006457807261827228588419530164364822585497796308197789297431495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6732760558601291561452365445717683906032872964517099559261639557859486299 + (19009168007011476455048890885257644719986844812043293144714811056049985 : Int) * 5) * (33663802793006457807261827228588419530164364822585497796308197789297431495 : Int) = (6827806398636348943727609900143972129632807188577316024985213613139736224 : Int) * 5 * 6732760558601291561452365445717683906032872964517099559261639557859486299 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G022082P08LogY ^ 2) * q11EdgeS003G022082P08LogH3)) = N3.frac (6827806398636348943727609900143972129632807188577316024985213613139736224) (33663802793006457807261827228588419530164364822585497796308197789297431495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33663802793006457807261827228588419530164364822585497796308197789297431495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33663802793006457807261827228588419530164364822585497796308197789297431495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6827806398636348943727609900143972129632807188577316024985213613139736224 : Int) * 33663802793006457807261827228588419530164364822585497796308197789297431495 = (6827806398636348943727609900143972129632807188577316024985213613139736224 : Int) * 33663802793006457807261827228588419530164364822585497796308197789297431495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G022082P08LogY ^ 2) * q11EdgeS003G022082P08LogH3)) = q11EdgeS003G022082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P08LogY ^ 2) 2 3 q11EdgeS003G022082P08LogH3 q11EdgeS003G022082P08LogH2 q11EdgeS003G022082P08LogH3_exact hBridge32
theorem q11EdgeS003G022082P08LogH1_exact : hsum (q11EdgeS003G022082P08LogY ^ 2) 1 5 = q11EdgeS003G022082P08LogH1 := by
  have hBridge1 : q11EdgeS003G022082P08LogY = N3.frac (89134537163) (638890351051) := rfl
  have hInt2 : (638890351051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (638890351051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (408180880666070016804601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89134537163 : Int) * (89134537163 : Int) * (408180880666070016804601 : Int) = (7944965715262228088569 : Int) * 638890351051 * 638890351051 := rfl
  have hBridge6 : (q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogY) = N3.frac (7944965715262228088569) (408180880666070016804601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P08LogY ^ 2) = (q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogY) := pow_two q11EdgeS003G022082P08LogY
  have hBridge8 : (q11EdgeS003G022082P08LogY ^ 2) = N3.frac (7944965715262228088569) (408180880666070016804601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P08LogH1 = N3.frac (4634553577953708352896922075525570818135578717336831224136214859190570711490982909446072569059621) (13740920670618283485495588459415181378147474681744754268134278704021560324224692674100056598308495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P08LogH2 = N3.frac (6827806398636348943727609900143972129632807188577316024985213613139736224) (33663802793006457807261827228588419530164364822585497796308197789297431495) := rfl
  have hInt19 : (408180880666070016804601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33663802793006457807261827228588419530164364822585497796308197789297431495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13740920670618283485495588459415181378147474681744754268134278704021560324224692674100056598308495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7944965715262228088569 : Int) * (6827806398636348943727609900143972129632807188577316024985213613139736224 : Int) * (13740920670618283485495588459415181378147474681744754268134278704021560324224692674100056598308495 : Int) = (54246687747613857731725922387177025419753823421913134758121957850050603416085351412720369623456 : Int) * 408180880666070016804601 * 33663802793006457807261827228588419530164364822585497796308197789297431495 := rfl
  have hBridge23 : ((q11EdgeS003G022082P08LogY ^ 2) * q11EdgeS003G022082P08LogH2) = N3.frac (54246687747613857731725922387177025419753823421913134758121957850050603416085351412720369623456) (13740920670618283485495588459415181378147474681744754268134278704021560324224692674100056598308495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13740920670618283485495588459415181378147474681744754268134278704021560324224692674100056598308495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13740920670618283485495588459415181378147474681744754268134278704021560324224692674100056598308495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13740920670618283485495588459415181378147474681744754268134278704021560324224692674100056598308495 + (54246687747613857731725922387177025419753823421913134758121957850050603416085351412720369623456 : Int) * 3) * (13740920670618283485495588459415181378147474681744754268134278704021560324224692674100056598308495 : Int) = (4634553577953708352896922075525570818135578717336831224136214859190570711490982909446072569059621 : Int) * 3 * 13740920670618283485495588459415181378147474681744754268134278704021560324224692674100056598308495 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G022082P08LogY ^ 2) * q11EdgeS003G022082P08LogH2)) = N3.frac (4634553577953708352896922075525570818135578717336831224136214859190570711490982909446072569059621) (13740920670618283485495588459415181378147474681744754268134278704021560324224692674100056598308495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13740920670618283485495588459415181378147474681744754268134278704021560324224692674100056598308495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13740920670618283485495588459415181378147474681744754268134278704021560324224692674100056598308495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4634553577953708352896922075525570818135578717336831224136214859190570711490982909446072569059621 : Int) * 13740920670618283485495588459415181378147474681744754268134278704021560324224692674100056598308495 = (4634553577953708352896922075525570818135578717336831224136214859190570711490982909446072569059621 : Int) * 13740920670618283485495588459415181378147474681744754268134278704021560324224692674100056598308495 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G022082P08LogY ^ 2) * q11EdgeS003G022082P08LogH2)) = q11EdgeS003G022082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P08LogY ^ 2) 1 4 q11EdgeS003G022082P08LogH2 q11EdgeS003G022082P08LogH1 q11EdgeS003G022082P08LogH2_exact hBridge32
theorem q11EdgeS003G022082P08LogH0_exact : hsum (q11EdgeS003G022082P08LogY ^ 2) 0 6 = q11EdgeS003G022082P08LogH0 := by
  have hBridge1 : q11EdgeS003G022082P08LogY = N3.frac (89134537163) (638890351051) := rfl
  have hInt2 : (638890351051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (638890351051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (408180880666070016804601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89134537163 : Int) * (89134537163 : Int) * (408180880666070016804601 : Int) = (7944965715262228088569 : Int) * 638890351051 * 638890351051 := rfl
  have hBridge6 : (q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogY) = N3.frac (7944965715262228088569) (408180880666070016804601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P08LogY ^ 2) = (q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogY) := pow_two q11EdgeS003G022082P08LogY
  have hBridge8 : (q11EdgeS003G022082P08LogY ^ 2) = N3.frac (7944965715262228088569) (408180880666070016804601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P08LogH0 = N3.frac (5645602469777964462035458444757479654042810250414445734728809080811749600541024357066854516826791183545687059306162957844) (5608781100495576359188465857058656904097170166591798596218965499271558367546329102479472005811787434885424476641533385495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P08LogH1 = N3.frac (4634553577953708352896922075525570818135578717336831224136214859190570711490982909446072569059621) (13740920670618283485495588459415181378147474681744754268134278704021560324224692674100056598308495) := rfl
  have hInt19 : (408180880666070016804601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13740920670618283485495588459415181378147474681744754268134278704021560324224692674100056598308495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5608781100495576359188465857058656904097170166591798596218965499271558367546329102479472005811787434885424476641533385495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7944965715262228088569 : Int) * (4634553577953708352896922075525570818135578717336831224136214859190570711490982909446072569059621 : Int) * (5608781100495576359188465857058656904097170166591798596218965499271558367546329102479472005811787434885424476641533385495 : Int) = (36821369282388102846992587698822749945640083822647138509843581540191232994695254587382511015003748660262582664629572349 : Int) * 408180880666070016804601 * 13740920670618283485495588459415181378147474681744754268134278704021560324224692674100056598308495 := rfl
  have hBridge23 : ((q11EdgeS003G022082P08LogY ^ 2) * q11EdgeS003G022082P08LogH1) = N3.frac (36821369282388102846992587698822749945640083822647138509843581540191232994695254587382511015003748660262582664629572349) (5608781100495576359188465857058656904097170166591798596218965499271558367546329102479472005811787434885424476641533385495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5608781100495576359188465857058656904097170166591798596218965499271558367546329102479472005811787434885424476641533385495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5608781100495576359188465857058656904097170166591798596218965499271558367546329102479472005811787434885424476641533385495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5608781100495576359188465857058656904097170166591798596218965499271558367546329102479472005811787434885424476641533385495 + (36821369282388102846992587698822749945640083822647138509843581540191232994695254587382511015003748660262582664629572349 : Int) * 1) * (5608781100495576359188465857058656904097170166591798596218965499271558367546329102479472005811787434885424476641533385495 : Int) = (5645602469777964462035458444757479654042810250414445734728809080811749600541024357066854516826791183545687059306162957844 : Int) * 1 * 5608781100495576359188465857058656904097170166591798596218965499271558367546329102479472005811787434885424476641533385495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G022082P08LogY ^ 2) * q11EdgeS003G022082P08LogH1)) = N3.frac (5645602469777964462035458444757479654042810250414445734728809080811749600541024357066854516826791183545687059306162957844) (5608781100495576359188465857058656904097170166591798596218965499271558367546329102479472005811787434885424476641533385495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5608781100495576359188465857058656904097170166591798596218965499271558367546329102479472005811787434885424476641533385495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5608781100495576359188465857058656904097170166591798596218965499271558367546329102479472005811787434885424476641533385495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5645602469777964462035458444757479654042810250414445734728809080811749600541024357066854516826791183545687059306162957844 : Int) * 5608781100495576359188465857058656904097170166591798596218965499271558367546329102479472005811787434885424476641533385495 = (5645602469777964462035458444757479654042810250414445734728809080811749600541024357066854516826791183545687059306162957844 : Int) * 5608781100495576359188465857058656904097170166591798596218965499271558367546329102479472005811787434885424476641533385495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G022082P08LogY ^ 2) * q11EdgeS003G022082P08LogH1)) = q11EdgeS003G022082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P08LogY ^ 2) 0 5 q11EdgeS003G022082P08LogH1 q11EdgeS003G022082P08LogH0 q11EdgeS003G022082P08LogH1_exact hBridge32
theorem q11EdgeS003G022082P08LogP0_exact : (q11EdgeS003G022082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G022082P08LogP0 := by
  have hBridge1 : q11EdgeS003G022082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G022082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G022082P08LogP1_exact : (q11EdgeS003G022082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G022082P08LogP1 := by
  have hBridge1 : q11EdgeS003G022082P08LogP1 = N3.frac (7944965715262228088569) (408180880666070016804601) := rfl
  have hBridge2 : q11EdgeS003G022082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G022082P08LogY = N3.frac (89134537163) (638890351051) := rfl
  have hInt4 : (638890351051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (638890351051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (408180880666070016804601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89134537163 : Int) * (89134537163 : Int) * (408180880666070016804601 : Int) = (7944965715262228088569 : Int) * 638890351051 * 638890351051 := rfl
  have hBridge8 : (q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogY) = N3.frac (7944965715262228088569) (408180880666070016804601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P08LogY ^ 2) = (q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogY) := pow_two q11EdgeS003G022082P08LogY
  have hBridge10 : (q11EdgeS003G022082P08LogY ^ 2) = N3.frac (7944965715262228088569) (408180880666070016804601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (408180880666070016804601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (408180880666070016804601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7944965715262228088569 : Int) * (408180880666070016804601 : Int) = (7944965715262228088569 : Int) * 1 * 408180880666070016804601 := rfl
  have hBridge15 : (q11EdgeS003G022082P08LogP0 * (q11EdgeS003G022082P08LogY ^ 2)) = N3.frac (7944965715262228088569) (408180880666070016804601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (408180880666070016804601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (408180880666070016804601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7944965715262228088569 : Int) * 408180880666070016804601 = (7944965715262228088569 : Int) * 408180880666070016804601 := rfl
  have hBridge19 : (q11EdgeS003G022082P08LogP0 * (q11EdgeS003G022082P08LogY ^ 2)) = q11EdgeS003G022082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P08LogY ^ 2) 0 q11EdgeS003G022082P08LogP0 q11EdgeS003G022082P08LogP1 q11EdgeS003G022082P08LogP0_exact hBridge19
theorem q11EdgeS003G022082P08LogP2_exact : (q11EdgeS003G022082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G022082P08LogP2 := by
  have hBridge1 : q11EdgeS003G022082P08LogP2 = N3.frac (63122480216692247571450140394104551308467761) (166611631341328491645482915743841458534614769201) := rfl
  have hBridge2 : q11EdgeS003G022082P08LogP1 = N3.frac (7944965715262228088569) (408180880666070016804601) := rfl
  have hBridge3 : q11EdgeS003G022082P08LogY = N3.frac (89134537163) (638890351051) := rfl
  have hInt4 : (638890351051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (638890351051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (408180880666070016804601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89134537163 : Int) * (89134537163 : Int) * (408180880666070016804601 : Int) = (7944965715262228088569 : Int) * 638890351051 * 638890351051 := rfl
  have hBridge8 : (q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogY) = N3.frac (7944965715262228088569) (408180880666070016804601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P08LogY ^ 2) = (q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogY) := pow_two q11EdgeS003G022082P08LogY
  have hBridge10 : (q11EdgeS003G022082P08LogY ^ 2) = N3.frac (7944965715262228088569) (408180880666070016804601) := hBridge9.trans hBridge8
  have hInt11 : (408180880666070016804601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (408180880666070016804601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (166611631341328491645482915743841458534614769201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7944965715262228088569 : Int) * (7944965715262228088569 : Int) * (166611631341328491645482915743841458534614769201 : Int) = (63122480216692247571450140394104551308467761 : Int) * 408180880666070016804601 * 408180880666070016804601 := rfl
  have hBridge15 : (q11EdgeS003G022082P08LogP1 * (q11EdgeS003G022082P08LogY ^ 2)) = N3.frac (63122480216692247571450140394104551308467761) (166611631341328491645482915743841458534614769201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (166611631341328491645482915743841458534614769201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (166611631341328491645482915743841458534614769201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63122480216692247571450140394104551308467761 : Int) * 166611631341328491645482915743841458534614769201 = (63122480216692247571450140394104551308467761 : Int) * 166611631341328491645482915743841458534614769201 := rfl
  have hBridge19 : (q11EdgeS003G022082P08LogP1 * (q11EdgeS003G022082P08LogY ^ 2)) = q11EdgeS003G022082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P08LogY ^ 2) 1 q11EdgeS003G022082P08LogP1 q11EdgeS003G022082P08LogP2 q11EdgeS003G022082P08LogP1_exact hBridge19
theorem q11EdgeS003G022082P08LogP3_exact : (q11EdgeS003G022082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G022082P08LogP3 := by
  have hBridge1 : q11EdgeS003G022082P08LogP3 = N3.frac (501505941183938164994421103271479150842267483173777003871189124009) (68007682410114056176286519653713978848816898631485854133955955129893801) := rfl
  have hBridge2 : q11EdgeS003G022082P08LogP2 = N3.frac (63122480216692247571450140394104551308467761) (166611631341328491645482915743841458534614769201) := rfl
  have hBridge3 : q11EdgeS003G022082P08LogY = N3.frac (89134537163) (638890351051) := rfl
  have hInt4 : (638890351051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (638890351051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (408180880666070016804601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89134537163 : Int) * (89134537163 : Int) * (408180880666070016804601 : Int) = (7944965715262228088569 : Int) * 638890351051 * 638890351051 := rfl
  have hBridge8 : (q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogY) = N3.frac (7944965715262228088569) (408180880666070016804601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P08LogY ^ 2) = (q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogY) := pow_two q11EdgeS003G022082P08LogY
  have hBridge10 : (q11EdgeS003G022082P08LogY ^ 2) = N3.frac (7944965715262228088569) (408180880666070016804601) := hBridge9.trans hBridge8
  have hInt11 : (166611631341328491645482915743841458534614769201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (408180880666070016804601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (68007682410114056176286519653713978848816898631485854133955955129893801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (63122480216692247571450140394104551308467761 : Int) * (7944965715262228088569 : Int) * (68007682410114056176286519653713978848816898631485854133955955129893801 : Int) = (501505941183938164994421103271479150842267483173777003871189124009 : Int) * 166611631341328491645482915743841458534614769201 * 408180880666070016804601 := rfl
  have hBridge15 : (q11EdgeS003G022082P08LogP2 * (q11EdgeS003G022082P08LogY ^ 2)) = N3.frac (501505941183938164994421103271479150842267483173777003871189124009) (68007682410114056176286519653713978848816898631485854133955955129893801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (68007682410114056176286519653713978848816898631485854133955955129893801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (68007682410114056176286519653713978848816898631485854133955955129893801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (501505941183938164994421103271479150842267483173777003871189124009 : Int) * 68007682410114056176286519653713978848816898631485854133955955129893801 = (501505941183938164994421103271479150842267483173777003871189124009 : Int) * 68007682410114056176286519653713978848816898631485854133955955129893801 := rfl
  have hBridge19 : (q11EdgeS003G022082P08LogP2 * (q11EdgeS003G022082P08LogY ^ 2)) = q11EdgeS003G022082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P08LogY ^ 2) 2 q11EdgeS003G022082P08LogP2 q11EdgeS003G022082P08LogP3 q11EdgeS003G022082P08LogP2_exact hBridge19
theorem q11EdgeS003G022082P08LogP4_exact : (q11EdgeS003G022082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G022082P08LogP4 := by
  have hBridge1 : q11EdgeS003G022082P08LogP4 = N3.frac (3984447508706704173923350273614752583238684657093700711338501779921777988912981576353121) (27759435698218754516152703958414507834641362993423745996230866068730424897423621563838498178401) := rfl
  have hBridge2 : q11EdgeS003G022082P08LogP3 = N3.frac (501505941183938164994421103271479150842267483173777003871189124009) (68007682410114056176286519653713978848816898631485854133955955129893801) := rfl
  have hBridge3 : q11EdgeS003G022082P08LogY = N3.frac (89134537163) (638890351051) := rfl
  have hInt4 : (638890351051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (638890351051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (408180880666070016804601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89134537163 : Int) * (89134537163 : Int) * (408180880666070016804601 : Int) = (7944965715262228088569 : Int) * 638890351051 * 638890351051 := rfl
  have hBridge8 : (q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogY) = N3.frac (7944965715262228088569) (408180880666070016804601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P08LogY ^ 2) = (q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogY) := pow_two q11EdgeS003G022082P08LogY
  have hBridge10 : (q11EdgeS003G022082P08LogY ^ 2) = N3.frac (7944965715262228088569) (408180880666070016804601) := hBridge9.trans hBridge8
  have hInt11 : (68007682410114056176286519653713978848816898631485854133955955129893801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (408180880666070016804601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27759435698218754516152703958414507834641362993423745996230866068730424897423621563838498178401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (501505941183938164994421103271479150842267483173777003871189124009 : Int) * (7944965715262228088569 : Int) * (27759435698218754516152703958414507834641362993423745996230866068730424897423621563838498178401 : Int) = (3984447508706704173923350273614752583238684657093700711338501779921777988912981576353121 : Int) * 68007682410114056176286519653713978848816898631485854133955955129893801 * 408180880666070016804601 := rfl
  have hBridge15 : (q11EdgeS003G022082P08LogP3 * (q11EdgeS003G022082P08LogY ^ 2)) = N3.frac (3984447508706704173923350273614752583238684657093700711338501779921777988912981576353121) (27759435698218754516152703958414507834641362993423745996230866068730424897423621563838498178401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27759435698218754516152703958414507834641362993423745996230866068730424897423621563838498178401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27759435698218754516152703958414507834641362993423745996230866068730424897423621563838498178401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3984447508706704173923350273614752583238684657093700711338501779921777988912981576353121 : Int) * 27759435698218754516152703958414507834641362993423745996230866068730424897423621563838498178401 = (3984447508706704173923350273614752583238684657093700711338501779921777988912981576353121 : Int) * 27759435698218754516152703958414507834641362993423745996230866068730424897423621563838498178401 := rfl
  have hBridge19 : (q11EdgeS003G022082P08LogP3 * (q11EdgeS003G022082P08LogY ^ 2)) = q11EdgeS003G022082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P08LogY ^ 2) 3 q11EdgeS003G022082P08LogP3 q11EdgeS003G022082P08LogP4 q11EdgeS003G022082P08LogP3_exact hBridge19
theorem q11EdgeS003G022082P08LogP5_exact : (q11EdgeS003G022082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G022082P08LogP5 := by
  have hBridge1 : q11EdgeS003G022082P08LogP5 = N3.frac (31656298850936762706680087982568732667805692986488519039182936745209852451040380886920829111084306449607573849) (11330870910092073452905991630421529099186202356751108275189829291457693671810765863594892941033914009869544397255623001) := rfl
  have hBridge2 : q11EdgeS003G022082P08LogP4 = N3.frac (3984447508706704173923350273614752583238684657093700711338501779921777988912981576353121) (27759435698218754516152703958414507834641362993423745996230866068730424897423621563838498178401) := rfl
  have hBridge3 : q11EdgeS003G022082P08LogY = N3.frac (89134537163) (638890351051) := rfl
  have hInt4 : (638890351051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (638890351051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (408180880666070016804601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89134537163 : Int) * (89134537163 : Int) * (408180880666070016804601 : Int) = (7944965715262228088569 : Int) * 638890351051 * 638890351051 := rfl
  have hBridge8 : (q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogY) = N3.frac (7944965715262228088569) (408180880666070016804601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P08LogY ^ 2) = (q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogY) := pow_two q11EdgeS003G022082P08LogY
  have hBridge10 : (q11EdgeS003G022082P08LogY ^ 2) = N3.frac (7944965715262228088569) (408180880666070016804601) := hBridge9.trans hBridge8
  have hInt11 : (27759435698218754516152703958414507834641362993423745996230866068730424897423621563838498178401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (408180880666070016804601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11330870910092073452905991630421529099186202356751108275189829291457693671810765863594892941033914009869544397255623001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3984447508706704173923350273614752583238684657093700711338501779921777988912981576353121 : Int) * (7944965715262228088569 : Int) * (11330870910092073452905991630421529099186202356751108275189829291457693671810765863594892941033914009869544397255623001 : Int) = (31656298850936762706680087982568732667805692986488519039182936745209852451040380886920829111084306449607573849 : Int) * 27759435698218754516152703958414507834641362993423745996230866068730424897423621563838498178401 * 408180880666070016804601 := rfl
  have hBridge15 : (q11EdgeS003G022082P08LogP4 * (q11EdgeS003G022082P08LogY ^ 2)) = N3.frac (31656298850936762706680087982568732667805692986488519039182936745209852451040380886920829111084306449607573849) (11330870910092073452905991630421529099186202356751108275189829291457693671810765863594892941033914009869544397255623001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11330870910092073452905991630421529099186202356751108275189829291457693671810765863594892941033914009869544397255623001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11330870910092073452905991630421529099186202356751108275189829291457693671810765863594892941033914009869544397255623001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31656298850936762706680087982568732667805692986488519039182936745209852451040380886920829111084306449607573849 : Int) * 11330870910092073452905991630421529099186202356751108275189829291457693671810765863594892941033914009869544397255623001 = (31656298850936762706680087982568732667805692986488519039182936745209852451040380886920829111084306449607573849 : Int) * 11330870910092073452905991630421529099186202356751108275189829291457693671810765863594892941033914009869544397255623001 := rfl
  have hBridge19 : (q11EdgeS003G022082P08LogP4 * (q11EdgeS003G022082P08LogY ^ 2)) = q11EdgeS003G022082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P08LogY ^ 2) 4 q11EdgeS003G022082P08LogP4 q11EdgeS003G022082P08LogP5 q11EdgeS003G022082P08LogP4_exact hBridge19
theorem q11EdgeS003G022082P08LogP6_exact : (q11EdgeS003G022082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G022082P08LogP6 := by
  have hBridge1 : q11EdgeS003G022082P08LogP6 = N3.frac (251508209042787646076514078834357540956158461217610676922776507544614474121940956002150117942349711166517878485929219845568780232081) (4625044866794936800527598212359356002703779107504953442217032686554698354254656128718370717946529313759939933616129622344229339942309538227601) := rfl
  have hBridge2 : q11EdgeS003G022082P08LogP5 = N3.frac (31656298850936762706680087982568732667805692986488519039182936745209852451040380886920829111084306449607573849) (11330870910092073452905991630421529099186202356751108275189829291457693671810765863594892941033914009869544397255623001) := rfl
  have hBridge3 : q11EdgeS003G022082P08LogY = N3.frac (89134537163) (638890351051) := rfl
  have hInt4 : (638890351051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (638890351051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (408180880666070016804601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89134537163 : Int) * (89134537163 : Int) * (408180880666070016804601 : Int) = (7944965715262228088569 : Int) * 638890351051 * 638890351051 := rfl
  have hBridge8 : (q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogY) = N3.frac (7944965715262228088569) (408180880666070016804601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P08LogY ^ 2) = (q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogY) := pow_two q11EdgeS003G022082P08LogY
  have hBridge10 : (q11EdgeS003G022082P08LogY ^ 2) = N3.frac (7944965715262228088569) (408180880666070016804601) := hBridge9.trans hBridge8
  have hInt11 : (11330870910092073452905991630421529099186202356751108275189829291457693671810765863594892941033914009869544397255623001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (408180880666070016804601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4625044866794936800527598212359356002703779107504953442217032686554698354254656128718370717946529313759939933616129622344229339942309538227601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31656298850936762706680087982568732667805692986488519039182936745209852451040380886920829111084306449607573849 : Int) * (7944965715262228088569 : Int) * (4625044866794936800527598212359356002703779107504953442217032686554698354254656128718370717946529313759939933616129622344229339942309538227601 : Int) = (251508209042787646076514078834357540956158461217610676922776507544614474121940956002150117942349711166517878485929219845568780232081 : Int) * 11330870910092073452905991630421529099186202356751108275189829291457693671810765863594892941033914009869544397255623001 * 408180880666070016804601 := rfl
  have hBridge15 : (q11EdgeS003G022082P08LogP5 * (q11EdgeS003G022082P08LogY ^ 2)) = N3.frac (251508209042787646076514078834357540956158461217610676922776507544614474121940956002150117942349711166517878485929219845568780232081) (4625044866794936800527598212359356002703779107504953442217032686554698354254656128718370717946529313759939933616129622344229339942309538227601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4625044866794936800527598212359356002703779107504953442217032686554698354254656128718370717946529313759939933616129622344229339942309538227601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4625044866794936800527598212359356002703779107504953442217032686554698354254656128718370717946529313759939933616129622344229339942309538227601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (251508209042787646076514078834357540956158461217610676922776507544614474121940956002150117942349711166517878485929219845568780232081 : Int) * 4625044866794936800527598212359356002703779107504953442217032686554698354254656128718370717946529313759939933616129622344229339942309538227601 = (251508209042787646076514078834357540956158461217610676922776507544614474121940956002150117942349711166517878485929219845568780232081 : Int) * 4625044866794936800527598212359356002703779107504953442217032686554698354254656128718370717946529313759939933616129622344229339942309538227601 := rfl
  have hBridge19 : (q11EdgeS003G022082P08LogP5 * (q11EdgeS003G022082P08LogY ^ 2)) = q11EdgeS003G022082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P08LogY ^ 2) 5 q11EdgeS003G022082P08LogP5 q11EdgeS003G022082P08LogP6 q11EdgeS003G022082P08LogP5_exact hBridge19
def q11EdgeS003G022082P08LogPositive : QI := ⟨((154404984033 : Rat) / 549755813888), ((154404984051 : Rat) / 549755813888)⟩
theorem q11EdgeS003G022082P08LogPositive_exact : logPos q11EdgeS003G022082P08LogArgument q11EdgeS003G022082P08LogK = q11EdgeS003G022082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G022082P08LogArgument q11EdgeS003G022082P08LogK q11EdgeS003G022082P08LogDown q11EdgeS003G022082P08LogUp q11EdgeS003G022082P08LogY q11EdgeS003G022082P08LogH0 q11EdgeS003G022082P08LogP6 q11EdgeS003G022082P08LogPositive
    q11EdgeS003G022082P08LogDown_exact q11EdgeS003G022082P08LogUp_exact q11EdgeS003G022082P08LogY_exact q11EdgeS003G022082P08LogH0_exact q11EdgeS003G022082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P08LogDown = N3.frac (364012444107) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G022082P08LogUp = N3.frac (1456049776429) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G022082P08LogY = N3.frac (89134537163) (638890351051) := rfl
  have hBridge7 : q11EdgeS003G022082P08LogH0 = N3.frac (5645602469777964462035458444757479654042810250414445734728809080811749600541024357066854516826791183545687059306162957844) (5608781100495576359188465857058656904097170166591798596218965499271558367546329102479472005811787434885424476641533385495) := rfl
  have hBridge8 : q11EdgeS003G022082P08LogP6 = N3.frac (251508209042787646076514078834357540956158461217610676922776507544614474121940956002150117942349711166517878485929219845568780232081) (4625044866794936800527598212359356002703779107504953442217032686554698354254656128718370717946529313759939933616129622344229339942309538227601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (364012444107 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364012444106 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G022082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (638890351051 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 638890351050 rfl
  have hInt15 : (0 : Int) * 638890351051 ≤ (89134537163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89134537163 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G022082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (638890351051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5608781100495576359188465857058656904097170166591798596218965499271558367546329102479472005811787434885424476641533385495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3583396126263832890194495420886332895757205887949518357355823869093663410221510685789487624314219986507739647844657214145837061405245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (89134537163 : Int) * (5645602469777964462035458444757479654042810250414445734728809080811749600541024357066854516826791183545687059306162957844 : Int) * (3583396126263832890194495420886332895757205887949518357355823869093663410221510685789487624314219986507739647844657214145837061405245 : Int) = (503218163149948557699792873367977752745495253458523749494231872740346764976474340461063725605612027583793797296093367160880020356572 : Int) * 638890351051 * 5608781100495576359188465857058656904097170166591798596218965499271558367546329102479472005811787434885424476641533385495 := rfl
  have hBridge21 : (q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogH0) = N3.frac (503218163149948557699792873367977752745495253458523749494231872740346764976474340461063725605612027583793797296093367160880020356572) (3583396126263832890194495420886332895757205887949518357355823869093663410221510685789487624314219986507739647844657214145837061405245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3583396126263832890194495420886332895757205887949518357355823869093663410221510685789487624314219986507739647844657214145837061405245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3583396126263832890194495420886332895757205887949518357355823869093663410221510685789487624314219986507739647844657214145837061405245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (503218163149948557699792873367977752745495253458523749494231872740346764976474340461063725605612027583793797296093367160880020356572 : Int) * (3583396126263832890194495420886332895757205887949518357355823869093663410221510685789487624314219986507739647844657214145837061405245 : Int) = (1006436326299897115399585746735955505490990506917047498988463745480693529952948680922127451211224055167587594592186734321760040713144 : Int) * 1 * 3583396126263832890194495420886332895757205887949518357355823869093663410221510685789487624314219986507739647844657214145837061405245 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogH0)) = N3.frac (1006436326299897115399585746735955505490990506917047498988463745480693529952948680922127451211224055167587594592186734321760040713144) (3583396126263832890194495420886332895757205887949518357355823869093663410221510685789487624314219986507739647844657214145837061405245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (638890351051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4625044866794936800527598212359356002703779107504953442217032686554698354254656128718370717946529313759939933616129622344229339942309538227601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2954896538573242705718435983908149003531701539158199173419450856844472879263169213528168510701617019115150148928682690295424736559796156965937707227558651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89134537163 : Int) * (251508209042787646076514078834357540956158461217610676922776507544614474121940956002150117942349711166517878485929219845568780232081 : Int) * (2954896538573242705718435983908149003531701539158199173419450856844472879263169213528168510701617019115150148928682690295424736559796156965937707227558651 : Int) = (22418067805723928096324335301353753955586000915118013112238809092878788724129847936465397595637203421514303921207976218912447562469003659326203 : Int) * 638890351051 * 4625044866794936800527598212359356002703779107504953442217032686554698354254656128718370717946529313759939933616129622344229339942309538227601 := rfl
  have hBridge31 : (q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogP6) = N3.frac (22418067805723928096324335301353753955586000915118013112238809092878788724129847936465397595637203421514303921207976218912447562469003659326203) (2954896538573242705718435983908149003531701539158199173419450856844472879263169213528168510701617019115150148928682690295424736559796156965937707227558651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (638890351051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (638890351051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (408180880666070016804601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (89134537163 : Int) * (89134537163 : Int) * (408180880666070016804601 : Int) = (7944965715262228088569 : Int) * 638890351051 * 638890351051 := rfl
  have hBridge36 : (q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogY) = N3.frac (7944965715262228088569) (408180880666070016804601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G022082P08LogY ^ 2) = (q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogY) := pow_two q11EdgeS003G022082P08LogY
  have hBridge38 : (q11EdgeS003G022082P08LogY ^ 2) = N3.frac (7944965715262228088569) (408180880666070016804601) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (408180880666070016804601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (408180880666070016804601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 408180880666070016804601 - (7944965715262228088569 : Int) * 1) * (408180880666070016804601 : Int) = (400235914950807788716032 : Int) * 1 * 408180880666070016804601 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G022082P08LogY ^ 2)) = N3.frac (400235914950807788716032) (408180880666070016804601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (2954896538573242705718435983908149003531701539158199173419450856844472879263169213528168510701617019115150148928682690295424736559796156965937707227558651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (408180880666070016804601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2897381469144213149205586792637729312287798274554107670732864324955298337258820647094641525314515071902605597896803747366747786853239590083521561212485632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (400235914950807788716032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (22418067805723928096324335301353753955586000915118013112238809092878788724129847936465397595637203421514303921207976218912447562469003659326203 : Int) * 408180880666070016804601 * (2897381469144213149205586792637729312287798274554107670732864324955298337258820647094641525314515071902605597896803747366747786853239590083521561212485632 : Int) = (22418067805723928096324335301353753955586000915118013112238809092878788724129847936465397595637203421514303921207976218912447562469003659326203 : Int) * 2954896538573242705718435983908149003531701539158199173419450856844472879263169213528168510701617019115150148928682690295424736559796156965937707227558651 * (400235914950807788716032 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogP6) / ((1 : Rat) - (q11EdgeS003G022082P08LogY ^ 2))) = N3.frac (22418067805723928096324335301353753955586000915118013112238809092878788724129847936465397595637203421514303921207976218912447562469003659326203) (2897381469144213149205586792637729312287798274554107670732864324955298337258820647094641525314515071902605597896803747366747786853239590083521561212485632) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2897381469144213149205586792637729312287798274554107670732864324955298337258820647094641525314515071902605597896803747366747786853239590083521561212485632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1448690734572106574602793396318864656143899137277053835366432162477649168629410323547320762657257535951302798948401873683373893426619795041760780606242816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (22418067805723928096324335301353753955586000915118013112238809092878788724129847936465397595637203421514303921207976218912447562469003659326203 : Int) * (1448690734572106574602793396318864656143899137277053835366432162477649168629410323547320762657257535951302798948401873683373893426619795041760780606242816 : Int) = (22418067805723928096324335301353753955586000915118013112238809092878788724129847936465397595637203421514303921207976218912447562469003659326203 : Int) * 1 * 2897381469144213149205586792637729312287798274554107670732864324955298337258820647094641525314515071902605597896803747366747786853239590083521561212485632 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogP6) / ((1 : Rat) - (q11EdgeS003G022082P08LogY ^ 2)))) = N3.frac (22418067805723928096324335301353753955586000915118013112238809092878788724129847936465397595637203421514303921207976218912447562469003659326203) (1448690734572106574602793396318864656143899137277053835366432162477649168629410323547320762657257535951302798948401873683373893426619795041760780606242816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS003G022082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS003G022082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS003G022082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G022082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1456049776429 : Int) * 274877906944 - (364012444107 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS003G022082P08LogUp - q11EdgeS003G022082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1456049776428 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (364012444107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1456049776428 : Int) = (1 : Int) * 1099511627776 * (364012444107 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G022082P08LogUp - q11EdgeS003G022082P08LogDown) / q11EdgeS003G022082P08LogDown) = N3.frac (1) (1456049776428) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3583396126263832890194495420886332895757205887949518357355823869093663410221510685789487624314219986507739647844657214145837061405245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1448690734572106574602793396318864656143899137277053835366432162477649168629410323547320762657257535951302798948401873683373893426619795041760780606242816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (26559330133821953867717878932512518695971484183412653648384589645423568091539189265034213982049721492440551314054034350861854712821362909098947644447784960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1006436326299897115399585746735955505490990506917047498988463745480693529952948680922127451211224055167587594592186734321760040713144 : Int) * 1448690734572106574602793396318864656143899137277053835366432162477649168629410323547320762657257535951302798948401873683373893426619795041760780606242816 - (22418067805723928096324335301353753955586000915118013112238809092878788724129847936465397595637203421514303921207976218912447562469003659326203 : Int) * 3583396126263832890194495420886332895757205887949518357355823869093663410221510685789487624314219986507739647844657214145837061405245) * (26559330133821953867717878932512518695971484183412653648384589645423568091539189265034213982049721492440551314054034350861854712821362909098947644447784960 : Int) = (7459480812484725386165592671568617921468826732118294765770677338892465360501031036881117089393879170321474824468986421632311388911630998035269648419499697 : Int) * 3583396126263832890194495420886332895757205887949518357355823869093663410221510685789487624314219986507739647844657214145837061405245 * 1448690734572106574602793396318864656143899137277053835366432162477649168629410323547320762657257535951302798948401873683373893426619795041760780606242816 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogP6) / ((1 : Rat) - (q11EdgeS003G022082P08LogY ^ 2))))) = N3.frac (7459480812484725386165592671568617921468826732118294765770677338892465360501031036881117089393879170321474824468986421632311388911630998035269648419499697) (26559330133821953867717878932512518695971484183412653648384589645423568091539189265034213982049721492440551314054034350861854712821362909098947644447784960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G022082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (26559330133821953867717878932512518695971484183412653648384589645423568091539189265034213982049721492440551314054034350861854712821362909098947644447784960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (26559330133821953867717878932512518695971484183412653648384589645423568091539189265034213982049721492440551314054034350861854712821362909098947644447784960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((7459480812484725386165592671568617921468826732118294765770677338892465360501031036881117089393879170321474824468986421632311388911630998035269648419499697 : Int) * 1 + (0 : Int) * 26559330133821953867717878932512518695971484183412653648384589645423568091539189265034213982049721492440551314054034350861854712821362909098947644447784960) * (26559330133821953867717878932512518695971484183412653648384589645423568091539189265034213982049721492440551314054034350861854712821362909098947644447784960 : Int) = (7459480812484725386165592671568617921468826732118294765770677338892465360501031036881117089393879170321474824468986421632311388911630998035269648419499697 : Int) * 26559330133821953867717878932512518695971484183412653648384589645423568091539189265034213982049721492440551314054034350861854712821362909098947644447784960 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogP6) / ((1 : Rat) - (q11EdgeS003G022082P08LogY ^ 2))))) + ((q11EdgeS003G022082P08LogK : Rat) * L2.lo)) = N3.frac (7459480812484725386165592671568617921468826732118294765770677338892465360501031036881117089393879170321474824468986421632311388911630998035269648419499697) (26559330133821953867717878932512518695971484183412653648384589645423568091539189265034213982049721492440551314054034350861854712821362909098947644447784960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3583396126263832890194495420886332895757205887949518357355823869093663410221510685789487624314219986507739647844657214145837061405245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1448690734572106574602793396318864656143899137277053835366432162477649168629410323547320762657257535951302798948401873683373893426619795041760780606242816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (79677990401465861603153636797537556087914452550237960945153768936270704274617567795102641946149164477321653942162103052585564138464088727296842933343354880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1006436326299897115399585746735955505490990506917047498988463745480693529952948680922127451211224055167587594592186734321760040713144 : Int) * 1448690734572106574602793396318864656143899137277053835366432162477649168629410323547320762657257535951302798948401873683373893426619795041760780606242816 + (22418067805723928096324335301353753955586000915118013112238809092878788724129847936465397595637203421514303921207976218912447562469003659326203 : Int) * 3583396126263832890194495420886332895757205887949518357355823869093663410221510685789487624314219986507739647844657214145837061405245) * (79677990401465861603153636797537556087914452550237960945153768936270704274617567795102641946149164477321653942162103052585564138464088727296842933343354880 : Int) = (22378442439920163617126410105301530647555393131469344397975013459023665081719759870297634541192831246484516849773532696229811550815262225977399347784381421 : Int) * 3583396126263832890194495420886332895757205887949518357355823869093663410221510685789487624314219986507739647844657214145837061405245 * 1448690734572106574602793396318864656143899137277053835366432162477649168629410323547320762657257535951302798948401873683373893426619795041760780606242816 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogP6) / ((1 : Rat) - (q11EdgeS003G022082P08LogY ^ 2))))) = N3.frac (22378442439920163617126410105301530647555393131469344397975013459023665081719759870297634541192831246484516849773532696229811550815262225977399347784381421) (79677990401465861603153636797537556087914452550237960945153768936270704274617567795102641946149164477321653942162103052585564138464088727296842933343354880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (79677990401465861603153636797537556087914452550237960945153768936270704274617567795102641946149164477321653942162103052585564138464088727296842933343354880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1456049776428 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (8853110044607317955905959644170839565323828061137551216128196548474522697179729755011404660683240497480183771351344783620618237607120969699649214815928320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((22378442439920163617126410105301530647555393131469344397975013459023665081719759870297634541192831246484516849773532696229811550815262225977399347784381421 : Int) * 1456049776428 + (1 : Int) * 79677990401465861603153636797537556087914452550237960945153768936270704274617567795102641946149164477321653942162103052585564138464088727296842933343354880) * (8853110044607317955905959644170839565323828061137551216128196548474522697179729755011404660683240497480183771351344783620618237607120969699649214815928320 : Int) = (2486493604441653960093913714981550621841731505519565150963181968274252131866301603171928073173990782957351772155498814361682906978717763875327935858656709 : Int) * 79677990401465861603153636797537556087914452550237960945153768936270704274617567795102641946149164477321653942162103052585564138464088727296842933343354880 * 1456049776428 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogP6) / ((1 : Rat) - (q11EdgeS003G022082P08LogY ^ 2))))) + ((q11EdgeS003G022082P08LogUp - q11EdgeS003G022082P08LogDown) / q11EdgeS003G022082P08LogDown)) = N3.frac (2486493604441653960093913714981550621841731505519565150963181968274252131866301603171928073173990782957351772155498814361682906978717763875327935858656709) (8853110044607317955905959644170839565323828061137551216128196548474522697179729755011404660683240497480183771351344783620618237607120969699649214815928320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G022082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (8853110044607317955905959644170839565323828061137551216128196548474522697179729755011404660683240497480183771351344783620618237607120969699649214815928320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (8853110044607317955905959644170839565323828061137551216128196548474522697179729755011404660683240497480183771351344783620618237607120969699649214815928320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2486493604441653960093913714981550621841731505519565150963181968274252131866301603171928073173990782957351772155498814361682906978717763875327935858656709 : Int) * 1 + (0 : Int) * 8853110044607317955905959644170839565323828061137551216128196548474522697179729755011404660683240497480183771351344783620618237607120969699649214815928320) * (8853110044607317955905959644170839565323828061137551216128196548474522697179729755011404660683240497480183771351344783620618237607120969699649214815928320 : Int) = (2486493604441653960093913714981550621841731505519565150963181968274252131866301603171928073173990782957351772155498814361682906978717763875327935858656709 : Int) * 8853110044607317955905959644170839565323828061137551216128196548474522697179729755011404660683240497480183771351344783620618237607120969699649214815928320 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogP6) / ((1 : Rat) - (q11EdgeS003G022082P08LogY ^ 2))))) + ((q11EdgeS003G022082P08LogUp - q11EdgeS003G022082P08LogDown) / q11EdgeS003G022082P08LogDown)) + ((q11EdgeS003G022082P08LogK : Rat) * L2.hi)) = N3.frac (2486493604441653960093913714981550621841731505519565150963181968274252131866301603171928073173990782957351772155498814361682906978717763875327935858656709) (8853110044607317955905959644170839565323828061137551216128196548474522697179729755011404660683240497480183771351344783620618237607120969699649214815928320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (26559330133821953867717878932512518695971484183412653648384589645423568091539189265034213982049721492440551314054034350861854712821362909098947644447784960 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (308809968066 : Int) * 26559330133821953867717878932512518695971484183412653648384589645423568091539189265034213982049721492440551314054034350861854712821362909098947644447784960 ≤ (7459480812484725386165592671568617921468826732118294765770677338892465360501031036881117089393879170321474824468986421632311388911630998035269648419499697 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19010352059597607953742578464613423546003318443934567125964256154189688564708510962530200466464621764438450389667760735634114947375906076684941845973696512 rfl
  have hInt114 : (7459480812484725386165592671568617921468826732118294765770677338892465360501031036881117089393879170321474824468986421632311388911630998035269648419499697 : Int) * 1099511627776 < ((308809968066 : Int)+1) * 26559330133821953867717878932512518695971484183412653648384589645423568091539189265034213982049721492440551314054034350861854712821362909098947644447784960 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7548978074224345913975300467899095149968165739478086522420333491233879526830678302504013515585099728002100924386273615227739765445456832414005798474088447 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogP6) / ((1 : Rat) - (q11EdgeS003G022082P08LogY ^ 2))))) + ((q11EdgeS003G022082P08LogK : Rat) * L2.lo))) = N3.frac (308809968066) 1099511627776 := root129_rdn_cert (308809968066 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (8853110044607317955905959644170839565323828061137551216128196548474522697179729755011404660683240497480183771351344783620618237607120969699649214815928320 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((308809968102 : Int)-1) * 8853110044607317955905959644170839565323828061137551216128196548474522697179729755011404660683240497480183771351344783620618237607120969699649214815928320 < (2486493604441653960093913714981550621841731505519565150963181968274252131866301603171928073173990782957351772155498814361682906978717763875327935858656709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4427864246091692317665765267707177385064338925409247320638896770082648195652622367131617743291644878304113274716154213571693524451767103561237287470628863 rfl
  have hInt118 : (2486493604441653960093913714981550621841731505519565150963181968274252131866301603171928073173990782957351772155498814361682906978717763875327935858656709 : Int) * 1099511627776 ≤ (308809968102 : Int) * 8853110044607317955905959644170839565323828061137551216128196548474522697179729755011404660683240497480183771351344783620618237607120969699649214815928320 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4425245798515625638240194376463662180259489135728303895489299778391874501527107387879786917391595619176070496635190570048924713155353866138411927345299456 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogP6) / ((1 : Rat) - (q11EdgeS003G022082P08LogY ^ 2))))) + ((q11EdgeS003G022082P08LogUp - q11EdgeS003G022082P08LogDown) / q11EdgeS003G022082P08LogDown)) + ((q11EdgeS003G022082P08LogK : Rat) * L2.hi))) = N3.frac (308809968102) 1099511627776 := root129_rup_cert (308809968102 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G022082P08LogPositive.lo = N3.frac (154404984033) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G022082P08LogPositive.hi = N3.frac (154404984051) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (308809968066 : Int) * 549755813888 = (154404984033 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogP6) / ((1 : Rat) - (q11EdgeS003G022082P08LogY ^ 2))))) + ((q11EdgeS003G022082P08LogK : Rat) * L2.lo))) = q11EdgeS003G022082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (308809968102 : Int) * 549755813888 = (154404984051 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G022082P08LogY * q11EdgeS003G022082P08LogP6) / ((1 : Rat) - (q11EdgeS003G022082P08LogY ^ 2))))) + ((q11EdgeS003G022082P08LogUp - q11EdgeS003G022082P08LogDown) / q11EdgeS003G022082P08LogDown)) + ((q11EdgeS003G022082P08LogK : Rat) * L2.hi))) = q11EdgeS003G022082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G022082P08LogValue : QI := ⟨((154404984033 : Rat) / 549755813888), ((154404984051 : Rat) / 549755813888)⟩
theorem q11EdgeS003G022082P08LogValue_exact : logI q11EdgeS003G022082P08LogArgument = q11EdgeS003G022082P08LogValue := by
  refine q11LogI082_exact q11EdgeS003G022082P08LogArgument q11EdgeS003G022082P08LogK q11EdgeS003G022082P08LogPositive q11EdgeS003G022082P08LogValue q11EdgeS003G022082P08LogK_exact q11EdgeS003G022082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P08LogArgument = N3.frac (34486900232908448984295926214994922615951441) (26042205717066336838811277728069436025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26042205717066336838811277728069436025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26042205717066336838811277728069436024999999 rfl
  have hInt7 : (0 : Int) * 26042205717066336838811277728069436025000000 < (34486900232908448984295926214994922615951441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34486900232908448984295926214994922615951440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G022082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G022082P08LogPositive.lo = N3.frac (154404984033) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G022082P08LogPositive.hi = N3.frac (154404984051) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G022082P08LogValue.lo = N3.frac (154404984033) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G022082P08LogValue.hi = N3.frac (154404984051) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (154404984033 : Int) * 549755813888 = (154404984033 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G022082P08LogPositive.lo = q11EdgeS003G022082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (154404984051 : Int) * 549755813888 = (154404984051 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G022082P08LogPositive.hi = q11EdgeS003G022082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G022082P08AtanMagnitude : Rat := ((805365763380564708497 : Rat) / 234947393350000000000)
def q11EdgeS003G022082P08AtanReduced : Rat := ((234947393350000000000 : Rat) / 805365763380564708497)
def q11EdgeS003G022082P08AtanRatio : Rat := ((134423810019435291503 : Rat) / 3456410446872258833988)
def q11EdgeS003G022082P08AtanDown : Rat := ((21380641049 : Rat) / 549755813888)
def q11EdgeS003G022082P08AtanUp : Rat := ((42761282099 : Rat) / 1099511627776)
def q11EdgeS003G022082P08AtanIndex : Nat := 1
theorem q11EdgeS003G022082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G022082P08AtanArgument = q11EdgeS003G022082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS003G022082P08AtanArgument = N3.frac (805365763380564708497) (234947393350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (234947393350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 234947393349999999999 rfl
  have hInt5 : (0 : Int) * 234947393350000000000 ≤ (805365763380564708497 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 805365763380564708497 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G022082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G022082P08AtanMagnitude = N3.frac (805365763380564708497) (234947393350000000000) := rfl
  have hInt8 : (234947393350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (234947393350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (805365763380564708497 : Int) * 234947393350000000000 = (805365763380564708497 : Int) * 234947393350000000000 := rfl
  have hBridge11 : q11EdgeS003G022082P08AtanArgument = q11EdgeS003G022082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G022082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS003G022082P08AtanMagnitude = q11EdgeS003G022082P08AtanReduced := by
  have hBridge1 : q11EdgeS003G022082P08AtanMagnitude = N3.frac (805365763380564708497) (234947393350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (234947393350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 234947393349999999999 rfl
  have hInt5 : (1 : Int) * 234947393350000000000 < (805365763380564708497 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 570418370030564708496 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G022082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (234947393350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (805365763380564708497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (805365763380564708497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 234947393350000000000 * (805365763380564708497 : Int) = (234947393350000000000 : Int) * 1 * (805365763380564708497 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G022082P08AtanMagnitude) = N3.frac (234947393350000000000) (805365763380564708497) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G022082P08AtanReduced = N3.frac (234947393350000000000) (805365763380564708497) := rfl
  have hInt14 : (805365763380564708497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (805365763380564708497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (234947393350000000000 : Int) * 805365763380564708497 = (234947393350000000000 : Int) * 805365763380564708497 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G022082P08AtanMagnitude) = q11EdgeS003G022082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G022082P08AtanIndex_exact : atIdx q11EdgeS003G022082P08AtanReduced = q11EdgeS003G022082P08AtanIndex := by
  have hBridge1 : q11EdgeS003G022082P08AtanReduced = N3.frac (234947393350000000000) (805365763380564708497) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (805365763380564708497 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 805365763380564708496 rfl
  have hInt12 : (1 : Int) * 805365763380564708497 ≤ (234947393350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1074213383419435291503 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G022082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (805365763380564708497 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 805365763380564708496 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (234947393350000000000 : Int) * 8 < (3 : Int) * 805365763380564708497 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 536518143341694125490 rfl
  have hBridge25 : q11EdgeS003G022082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G022082P08AtanIndex]
theorem q11EdgeS003G022082P08AtanRatio_exact : (q11EdgeS003G022082P08AtanReduced - (q11EdgeS003G022082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS003G022082P08AtanReduced * ((q11EdgeS003G022082P08AtanIndex : Rat) / 4)) = q11EdgeS003G022082P08AtanRatio := by
  have hBridge1 : q11EdgeS003G022082P08AtanReduced = N3.frac (234947393350000000000) (805365763380564708497) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G022082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G022082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G022082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G022082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (805365763380564708497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3221463053522258833988 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((234947393350000000000 : Int) * 4 - (1 : Int) * 805365763380564708497) * (3221463053522258833988 : Int) = (134423810019435291503 : Int) * 805365763380564708497 * 4 := rfl
  have hBridge16 : (q11EdgeS003G022082P08AtanReduced - ((q11EdgeS003G022082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (134423810019435291503) (3221463053522258833988) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (805365763380564708497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (805365763380564708497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (234947393350000000000 : Int) * (1 : Int) * (805365763380564708497 : Int) = (58736848337500000000 : Int) * 805365763380564708497 * 4 := rfl
  have hBridge22 : (q11EdgeS003G022082P08AtanReduced * ((q11EdgeS003G022082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (58736848337500000000) (805365763380564708497) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (805365763380564708497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (805365763380564708497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 805365763380564708497 + (58736848337500000000 : Int) * 1) * (805365763380564708497 : Int) = (864102611718064708497 : Int) * 1 * 805365763380564708497 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G022082P08AtanReduced * ((q11EdgeS003G022082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (864102611718064708497) (805365763380564708497) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3221463053522258833988 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (805365763380564708497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3456410446872258833988 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (864102611718064708497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (134423810019435291503 : Int) * 805365763380564708497 * (3456410446872258833988 : Int) = (134423810019435291503 : Int) * 3221463053522258833988 * (864102611718064708497 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G022082P08AtanReduced - ((q11EdgeS003G022082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G022082P08AtanReduced * ((q11EdgeS003G022082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (134423810019435291503) (3456410446872258833988) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G022082P08AtanRatio = N3.frac (134423810019435291503) (3456410446872258833988) := rfl
  have hInt35 : (3456410446872258833988 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3456410446872258833988 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (134423810019435291503 : Int) * 3456410446872258833988 = (134423810019435291503 : Int) * 3456410446872258833988 := rfl
  have hBridge38 : ((q11EdgeS003G022082P08AtanReduced - ((q11EdgeS003G022082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G022082P08AtanReduced * ((q11EdgeS003G022082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G022082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G022082P08AtanDown_exact : rdn q11EdgeS003G022082P08AtanRatio = q11EdgeS003G022082P08AtanDown := by
  have hBridge1 : q11EdgeS003G022082P08AtanRatio = N3.frac (134423810019435291503) (3456410446872258833988) := rfl
  have hInt2 : 0 < (3456410446872258833988 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (42761282098 : Int) * 3456410446872258833988 ≤ (134423810019435291503 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1142173786131173240504 rfl
  have hInt4 : (134423810019435291503 : Int) * 1099511627776 < ((42761282098 : Int)+1) * 3456410446872258833988 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2314236660741085593483 rfl
  have hBridge5 : (rdn q11EdgeS003G022082P08AtanRatio) = N3.frac (42761282098) 1099511627776 := root129_rdn_cert (42761282098 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G022082P08AtanDown = N3.frac (21380641049) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42761282098 : Int) * 549755813888 = (21380641049 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G022082P08AtanRatio) = q11EdgeS003G022082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G022082P08AtanUp_exact : rup q11EdgeS003G022082P08AtanRatio = q11EdgeS003G022082P08AtanUp := by
  have hBridge1 : q11EdgeS003G022082P08AtanRatio = N3.frac (134423810019435291503) (3456410446872258833988) := rfl
  have hInt2 : 0 < (3456410446872258833988 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((42761282099 : Int)-1) * 3456410446872258833988 < (134423810019435291503 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1142173786131173240503 rfl
  have hInt4 : (134423810019435291503 : Int) * 1099511627776 ≤ (42761282099 : Int) * 3456410446872258833988 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2314236660741085593484 rfl
  have hBridge5 : (rup q11EdgeS003G022082P08AtanRatio) = N3.frac (42761282099) 1099511627776 := root129_rup_cert (42761282099 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G022082P08AtanUp = N3.frac (42761282099) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42761282099 : Int) * 1099511627776 = (42761282099 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G022082P08AtanRatio) = q11EdgeS003G022082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G022082P08AtanH0 : Rat := ((8733387520910928532242884645948326654128922016723819863668901641088893035775575003706036715044762202326339210861636662197 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G022082P08AtanH1 : Rat := ((9628236515565972035254258654776339329220392395916631398211385861053657629949845879389737312688763 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G022082P08AtanH2 : Rat := ((19110995849269532294420991491121150798610679929074103048863231056728415317 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G022082P08AtanH3 : Rat := ((9032416255898794365075583287326306664062639251039 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G022082P08AtanH4 : Rat := ((3320431817635234576058375 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G022082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G022082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G022082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G022082P08AtanP1 : Rat := ((457131811666183820401 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G022082P08AtanP2 : Rat := ((208969493237207354001416634986071823800801 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G022082P08AtanP3 : Rat := ((95526603026488945669209410925585140851268109384010330583941201 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G022082P08AtanP4 : Rat := ((43668249103815250059362439781964370635739291137954219297522089541505933501728241601 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G022082P08AtanP5 : Rat := ((19962145825117273287256397352339030058464053368329605221873365147673391132339431951901845336830120702001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G022082P08AtanP6 : Rat := ((9125331885780406994363937685370796592418024912395519939031797049119937369140808435997193611483197880105624934199986225322401 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G022082P08AtanH6_exact : hsum (-q11EdgeS003G022082P08AtanDown ^ 2) 6 0 = q11EdgeS003G022082P08AtanH6 := by
  have hBridge1 : q11EdgeS003G022082P08AtanDown = N3.frac (21380641049) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21380641049 : Int) * (21380641049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (457131811666183820401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082P08AtanDown * q11EdgeS003G022082P08AtanDown) = N3.frac (457131811666183820401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P08AtanDown ^ 2) = (q11EdgeS003G022082P08AtanDown * q11EdgeS003G022082P08AtanDown) := pow_two q11EdgeS003G022082P08AtanDown
  have hBridge8 : (q11EdgeS003G022082P08AtanDown ^ 2) = N3.frac (457131811666183820401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P08AtanDown ^ 2)) = N3.frac (-457131811666183820401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (457131811666183820401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G022082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G022082P08AtanH5_exact : hsum (-q11EdgeS003G022082P08AtanDown ^ 2) 5 1 = q11EdgeS003G022082P08AtanH5 := by
  have hBridge1 : q11EdgeS003G022082P08AtanDown = N3.frac (21380641049) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21380641049 : Int) * (21380641049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (457131811666183820401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082P08AtanDown * q11EdgeS003G022082P08AtanDown) = N3.frac (457131811666183820401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P08AtanDown ^ 2) = (q11EdgeS003G022082P08AtanDown * q11EdgeS003G022082P08AtanDown) := pow_two q11EdgeS003G022082P08AtanDown
  have hBridge8 : (q11EdgeS003G022082P08AtanDown ^ 2) = N3.frac (457131811666183820401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P08AtanDown ^ 2)) = N3.frac (-457131811666183820401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (457131811666183820401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-457131811666183820401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P08AtanDown ^ 2)) * q11EdgeS003G022082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G022082P08AtanDown ^ 2)) * q11EdgeS003G022082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G022082P08AtanDown ^ 2)) * q11EdgeS003G022082P08AtanH6)) = q11EdgeS003G022082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P08AtanDown ^ 2) 5 0 q11EdgeS003G022082P08AtanH6 q11EdgeS003G022082P08AtanH5 q11EdgeS003G022082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ce24c1871b65182f : q11EdgeS003G022082P08AtanH4 = N3.frac (3320431817635234576058375) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G022082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P08AtanH4_exact : hsum (-q11EdgeS003G022082P08AtanDown ^ 2) 4 2 = q11EdgeS003G022082P08AtanH4 := by
  have hBridge1 : q11EdgeS003G022082P08AtanDown = N3.frac (21380641049) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21380641049 : Int) * (21380641049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (457131811666183820401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082P08AtanDown * q11EdgeS003G022082P08AtanDown) = N3.frac (457131811666183820401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P08AtanDown ^ 2) = (q11EdgeS003G022082P08AtanDown * q11EdgeS003G022082P08AtanDown) := pow_two q11EdgeS003G022082P08AtanDown
  have hBridge8 : (q11EdgeS003G022082P08AtanDown ^ 2) = N3.frac (457131811666183820401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P08AtanDown ^ 2)) = N3.frac (-457131811666183820401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (457131811666183820401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P08AtanH4 = N3.frac (3320431817635234576058375) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ce24c1871b65182f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-457131811666183820401 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-457131811666183820401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P08AtanDown ^ 2)) * q11EdgeS003G022082P08AtanH5) = N3.frac (-457131811666183820401) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-457131811666183820401 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3320431817635234576058375 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G022082P08AtanDown ^ 2)) * q11EdgeS003G022082P08AtanH5)) = N3.frac (3320431817635234576058375) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3320431817635234576058375 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3320431817635234576058375 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G022082P08AtanDown ^ 2)) * q11EdgeS003G022082P08AtanH5)) = q11EdgeS003G022082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P08AtanDown ^ 2) 4 1 q11EdgeS003G022082P08AtanH5 q11EdgeS003G022082P08AtanH4 q11EdgeS003G022082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_80d2b80b90f9a834 : q11EdgeS003G022082P08AtanH3 = N3.frac (9032416255898794365075583287326306664062639251039) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G022082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P08AtanH3_exact : hsum (-q11EdgeS003G022082P08AtanDown ^ 2) 3 3 = q11EdgeS003G022082P08AtanH3 := by
  have hBridge1 : q11EdgeS003G022082P08AtanDown = N3.frac (21380641049) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21380641049 : Int) * (21380641049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (457131811666183820401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082P08AtanDown * q11EdgeS003G022082P08AtanDown) = N3.frac (457131811666183820401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P08AtanDown ^ 2) = (q11EdgeS003G022082P08AtanDown * q11EdgeS003G022082P08AtanDown) := pow_two q11EdgeS003G022082P08AtanDown
  have hBridge8 : (q11EdgeS003G022082P08AtanDown ^ 2) = N3.frac (457131811666183820401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P08AtanDown ^ 2)) = N3.frac (-457131811666183820401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (457131811666183820401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P08AtanH3 = N3.frac (9032416255898794365075583287326306664062639251039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_80d2b80b90f9a834
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P08AtanH4 = N3.frac (3320431817635234576058375) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ce24c1871b65182f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-457131811666183820401 : Int) * (3320431817635234576058375 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1517875012309634472816659300813502865491908375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P08AtanDown ^ 2)) * q11EdgeS003G022082P08AtanH4) = N3.frac (-1517875012309634472816659300813502865491908375) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1517875012309634472816659300813502865491908375 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9032416255898794365075583287326306664062639251039 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G022082P08AtanDown ^ 2)) * q11EdgeS003G022082P08AtanH4)) = N3.frac (9032416255898794365075583287326306664062639251039) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9032416255898794365075583287326306664062639251039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9032416255898794365075583287326306664062639251039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G022082P08AtanDown ^ 2)) * q11EdgeS003G022082P08AtanH4)) = q11EdgeS003G022082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P08AtanDown ^ 2) 3 2 q11EdgeS003G022082P08AtanH4 q11EdgeS003G022082P08AtanH3 q11EdgeS003G022082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1e9431b0fcf8388c : q11EdgeS003G022082P08AtanH2 = N3.frac (19110995849269532294420991491121150798610679929074103048863231056728415317) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G022082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P08AtanH2_exact : hsum (-q11EdgeS003G022082P08AtanDown ^ 2) 2 4 = q11EdgeS003G022082P08AtanH2 := by
  have hBridge1 : q11EdgeS003G022082P08AtanDown = N3.frac (21380641049) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21380641049 : Int) * (21380641049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (457131811666183820401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082P08AtanDown * q11EdgeS003G022082P08AtanDown) = N3.frac (457131811666183820401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P08AtanDown ^ 2) = (q11EdgeS003G022082P08AtanDown * q11EdgeS003G022082P08AtanDown) := pow_two q11EdgeS003G022082P08AtanDown
  have hBridge8 : (q11EdgeS003G022082P08AtanDown ^ 2) = N3.frac (457131811666183820401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P08AtanDown ^ 2)) = N3.frac (-457131811666183820401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (457131811666183820401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P08AtanH2 = N3.frac (19110995849269532294420991491121150798610679929074103048863231056728415317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1e9431b0fcf8388c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P08AtanH3 = N3.frac (9032416255898794365075583287326306664062639251039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_80d2b80b90f9a834
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-457131811666183820401 : Int) * (9032416255898794365075583287326306664062639251039 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-4129004806782104869630351822152751116758828356441696409457218328646639 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P08AtanDown ^ 2)) * q11EdgeS003G022082P08AtanH3) = N3.frac (-4129004806782104869630351822152751116758828356441696409457218328646639) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-4129004806782104869630351822152751116758828356441696409457218328646639 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19110995849269532294420991491121150798610679929074103048863231056728415317 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G022082P08AtanDown ^ 2)) * q11EdgeS003G022082P08AtanH3)) = N3.frac (19110995849269532294420991491121150798610679929074103048863231056728415317) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19110995849269532294420991491121150798610679929074103048863231056728415317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19110995849269532294420991491121150798610679929074103048863231056728415317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G022082P08AtanDown ^ 2)) * q11EdgeS003G022082P08AtanH3)) = q11EdgeS003G022082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P08AtanDown ^ 2) 2 3 q11EdgeS003G022082P08AtanH3 q11EdgeS003G022082P08AtanH2 q11EdgeS003G022082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1d16a0d088ae722e : q11EdgeS003G022082P08AtanH1 = N3.frac (9628236515565972035254258654776339329220392395916631398211385861053657629949845879389737312688763) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G022082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P08AtanH1_exact : hsum (-q11EdgeS003G022082P08AtanDown ^ 2) 1 5 = q11EdgeS003G022082P08AtanH1 := by
  have hBridge1 : q11EdgeS003G022082P08AtanDown = N3.frac (21380641049) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21380641049 : Int) * (21380641049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (457131811666183820401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082P08AtanDown * q11EdgeS003G022082P08AtanDown) = N3.frac (457131811666183820401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P08AtanDown ^ 2) = (q11EdgeS003G022082P08AtanDown * q11EdgeS003G022082P08AtanDown) := pow_two q11EdgeS003G022082P08AtanDown
  have hBridge8 : (q11EdgeS003G022082P08AtanDown ^ 2) = N3.frac (457131811666183820401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P08AtanDown ^ 2)) = N3.frac (-457131811666183820401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (457131811666183820401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P08AtanH1 = N3.frac (9628236515565972035254258654776339329220392395916631398211385861053657629949845879389737312688763) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1d16a0d088ae722e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P08AtanH2 = N3.frac (19110995849269532294420991491121150798610679929074103048863231056728415317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1e9431b0fcf8388c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-457131811666183820401 : Int) * (19110995849269532294420991491121150798610679929074103048863231056728415317 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-8736244155321500551405683605819625334778398309673091198118267987997773474528477159173665482117 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P08AtanDown ^ 2)) * q11EdgeS003G022082P08AtanH2) = N3.frac (-8736244155321500551405683605819625334778398309673091198118267987997773474528477159173665482117) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-8736244155321500551405683605819625334778398309673091198118267987997773474528477159173665482117 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9628236515565972035254258654776339329220392395916631398211385861053657629949845879389737312688763 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G022082P08AtanDown ^ 2)) * q11EdgeS003G022082P08AtanH2)) = N3.frac (9628236515565972035254258654776339329220392395916631398211385861053657629949845879389737312688763) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9628236515565972035254258654776339329220392395916631398211385861053657629949845879389737312688763 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9628236515565972035254258654776339329220392395916631398211385861053657629949845879389737312688763 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G022082P08AtanDown ^ 2)) * q11EdgeS003G022082P08AtanH2)) = q11EdgeS003G022082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P08AtanDown ^ 2) 1 4 q11EdgeS003G022082P08AtanH2 q11EdgeS003G022082P08AtanH1 q11EdgeS003G022082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b091e3fc44278848 : q11EdgeS003G022082P08AtanH0 = N3.frac (8733387520910928532242884645948326654128922016723819863668901641088893035775575003706036715044762202326339210861636662197) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G022082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P08AtanH0_exact : hsum (-q11EdgeS003G022082P08AtanDown ^ 2) 0 6 = q11EdgeS003G022082P08AtanH0 := by
  have hBridge1 : q11EdgeS003G022082P08AtanDown = N3.frac (21380641049) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21380641049 : Int) * (21380641049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (457131811666183820401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082P08AtanDown * q11EdgeS003G022082P08AtanDown) = N3.frac (457131811666183820401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P08AtanDown ^ 2) = (q11EdgeS003G022082P08AtanDown * q11EdgeS003G022082P08AtanDown) := pow_two q11EdgeS003G022082P08AtanDown
  have hBridge8 : (q11EdgeS003G022082P08AtanDown ^ 2) = N3.frac (457131811666183820401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P08AtanDown ^ 2)) = N3.frac (-457131811666183820401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (457131811666183820401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P08AtanH0 = N3.frac (8733387520910928532242884645948326654128922016723819863668901641088893035775575003706036715044762202326339210861636662197) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b091e3fc44278848
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P08AtanH1 = N3.frac (9628236515565972035254258654776339329220392395916631398211385861053657629949845879389737312688763) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1d16a0d088ae722e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-457131811666183820401 : Int) * (9628236515565972035254258654776339329220392395916631398211385861053657629949845879389737312688763 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-4401373201511177872115286659521143285560963894597589415311904236638224271646421481190969638516690178938612268802853963 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P08AtanDown ^ 2)) * q11EdgeS003G022082P08AtanH1) = N3.frac (-4401373201511177872115286659521143285560963894597589415311904236638224271646421481190969638516690178938612268802853963) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-4401373201511177872115286659521143285560963894597589415311904236638224271646421481190969638516690178938612268802853963 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8733387520910928532242884645948326654128922016723819863668901641088893035775575003706036715044762202326339210861636662197 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G022082P08AtanDown ^ 2)) * q11EdgeS003G022082P08AtanH1)) = N3.frac (8733387520910928532242884645948326654128922016723819863668901641088893035775575003706036715044762202326339210861636662197) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8733387520910928532242884645948326654128922016723819863668901641088893035775575003706036715044762202326339210861636662197 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8733387520910928532242884645948326654128922016723819863668901641088893035775575003706036715044762202326339210861636662197 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G022082P08AtanDown ^ 2)) * q11EdgeS003G022082P08AtanH1)) = q11EdgeS003G022082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P08AtanDown ^ 2) 0 5 q11EdgeS003G022082P08AtanH1 q11EdgeS003G022082P08AtanH0 q11EdgeS003G022082P08AtanH1_exact hBridge33
theorem q11EdgeS003G022082P08AtanP0_exact : (q11EdgeS003G022082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G022082P08AtanP0 := by
  have hBridge1 : q11EdgeS003G022082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G022082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_eaf698601123eb23 : q11EdgeS003G022082P08AtanP1 = N3.frac (457131811666183820401) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G022082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P08AtanP1_exact : (q11EdgeS003G022082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G022082P08AtanP1 := by
  have hBridge1 : q11EdgeS003G022082P08AtanP1 = N3.frac (457131811666183820401) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_eaf698601123eb23
  have hBridge2 : q11EdgeS003G022082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G022082P08AtanDown = N3.frac (21380641049) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21380641049 : Int) * (21380641049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (457131811666183820401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G022082P08AtanDown * q11EdgeS003G022082P08AtanDown) = N3.frac (457131811666183820401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P08AtanDown ^ 2) = (q11EdgeS003G022082P08AtanDown * q11EdgeS003G022082P08AtanDown) := pow_two q11EdgeS003G022082P08AtanDown
  have hBridge10 : (q11EdgeS003G022082P08AtanDown ^ 2) = N3.frac (457131811666183820401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (457131811666183820401 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (457131811666183820401 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P08AtanP0 * (q11EdgeS003G022082P08AtanDown ^ 2)) = N3.frac (457131811666183820401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (457131811666183820401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (457131811666183820401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P08AtanP0 * (q11EdgeS003G022082P08AtanDown ^ 2)) = q11EdgeS003G022082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P08AtanDown ^ 2) 0 q11EdgeS003G022082P08AtanP0 q11EdgeS003G022082P08AtanP1 q11EdgeS003G022082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b1276c9390b3be8b : q11EdgeS003G022082P08AtanP2 = N3.frac (208969493237207354001416634986071823800801) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G022082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P08AtanP2_exact : (q11EdgeS003G022082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G022082P08AtanP2 := by
  have hBridge1 : q11EdgeS003G022082P08AtanP2 = N3.frac (208969493237207354001416634986071823800801) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b1276c9390b3be8b
  have hBridge2 : q11EdgeS003G022082P08AtanP1 = N3.frac (457131811666183820401) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_eaf698601123eb23
  have hBridge3 : q11EdgeS003G022082P08AtanDown = N3.frac (21380641049) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21380641049 : Int) * (21380641049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (457131811666183820401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G022082P08AtanDown * q11EdgeS003G022082P08AtanDown) = N3.frac (457131811666183820401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P08AtanDown ^ 2) = (q11EdgeS003G022082P08AtanDown * q11EdgeS003G022082P08AtanDown) := pow_two q11EdgeS003G022082P08AtanDown
  have hBridge10 : (q11EdgeS003G022082P08AtanDown ^ 2) = N3.frac (457131811666183820401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (457131811666183820401 : Int) * (457131811666183820401 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (208969493237207354001416634986071823800801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P08AtanP1 * (q11EdgeS003G022082P08AtanDown ^ 2)) = N3.frac (208969493237207354001416634986071823800801) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (208969493237207354001416634986071823800801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (208969493237207354001416634986071823800801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P08AtanP1 * (q11EdgeS003G022082P08AtanDown ^ 2)) = q11EdgeS003G022082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P08AtanDown ^ 2) 1 q11EdgeS003G022082P08AtanP1 q11EdgeS003G022082P08AtanP2 q11EdgeS003G022082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6a247395cbf97382 : q11EdgeS003G022082P08AtanP3 = N3.frac (95526603026488945669209410925585140851268109384010330583941201) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G022082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P08AtanP3_exact : (q11EdgeS003G022082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G022082P08AtanP3 := by
  have hBridge1 : q11EdgeS003G022082P08AtanP3 = N3.frac (95526603026488945669209410925585140851268109384010330583941201) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6a247395cbf97382
  have hBridge2 : q11EdgeS003G022082P08AtanP2 = N3.frac (208969493237207354001416634986071823800801) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b1276c9390b3be8b
  have hBridge3 : q11EdgeS003G022082P08AtanDown = N3.frac (21380641049) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21380641049 : Int) * (21380641049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (457131811666183820401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G022082P08AtanDown * q11EdgeS003G022082P08AtanDown) = N3.frac (457131811666183820401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P08AtanDown ^ 2) = (q11EdgeS003G022082P08AtanDown * q11EdgeS003G022082P08AtanDown) := pow_two q11EdgeS003G022082P08AtanDown
  have hBridge10 : (q11EdgeS003G022082P08AtanDown ^ 2) = N3.frac (457131811666183820401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (208969493237207354001416634986071823800801 : Int) * (457131811666183820401 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (95526603026488945669209410925585140851268109384010330583941201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P08AtanP2 * (q11EdgeS003G022082P08AtanDown ^ 2)) = N3.frac (95526603026488945669209410925585140851268109384010330583941201) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (95526603026488945669209410925585140851268109384010330583941201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (95526603026488945669209410925585140851268109384010330583941201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P08AtanP2 * (q11EdgeS003G022082P08AtanDown ^ 2)) = q11EdgeS003G022082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P08AtanDown ^ 2) 2 q11EdgeS003G022082P08AtanP2 q11EdgeS003G022082P08AtanP3 q11EdgeS003G022082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5e05807d15ddbf3e : q11EdgeS003G022082P08AtanP4 = N3.frac (43668249103815250059362439781964370635739291137954219297522089541505933501728241601) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G022082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P08AtanP4_exact : (q11EdgeS003G022082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G022082P08AtanP4 := by
  have hBridge1 : q11EdgeS003G022082P08AtanP4 = N3.frac (43668249103815250059362439781964370635739291137954219297522089541505933501728241601) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5e05807d15ddbf3e
  have hBridge2 : q11EdgeS003G022082P08AtanP3 = N3.frac (95526603026488945669209410925585140851268109384010330583941201) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6a247395cbf97382
  have hBridge3 : q11EdgeS003G022082P08AtanDown = N3.frac (21380641049) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21380641049 : Int) * (21380641049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (457131811666183820401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G022082P08AtanDown * q11EdgeS003G022082P08AtanDown) = N3.frac (457131811666183820401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P08AtanDown ^ 2) = (q11EdgeS003G022082P08AtanDown * q11EdgeS003G022082P08AtanDown) := pow_two q11EdgeS003G022082P08AtanDown
  have hBridge10 : (q11EdgeS003G022082P08AtanDown ^ 2) = N3.frac (457131811666183820401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (95526603026488945669209410925585140851268109384010330583941201 : Int) * (457131811666183820401 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (43668249103815250059362439781964370635739291137954219297522089541505933501728241601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P08AtanP3 * (q11EdgeS003G022082P08AtanDown ^ 2)) = N3.frac (43668249103815250059362439781964370635739291137954219297522089541505933501728241601) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43668249103815250059362439781964370635739291137954219297522089541505933501728241601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (43668249103815250059362439781964370635739291137954219297522089541505933501728241601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P08AtanP3 * (q11EdgeS003G022082P08AtanDown ^ 2)) = q11EdgeS003G022082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P08AtanDown ^ 2) 3 q11EdgeS003G022082P08AtanP3 q11EdgeS003G022082P08AtanP4 q11EdgeS003G022082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f97a9da84998d2c7 : q11EdgeS003G022082P08AtanP5 = N3.frac (19962145825117273287256397352339030058464053368329605221873365147673391132339431951901845336830120702001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G022082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P08AtanP5_exact : (q11EdgeS003G022082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G022082P08AtanP5 := by
  have hBridge1 : q11EdgeS003G022082P08AtanP5 = N3.frac (19962145825117273287256397352339030058464053368329605221873365147673391132339431951901845336830120702001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f97a9da84998d2c7
  have hBridge2 : q11EdgeS003G022082P08AtanP4 = N3.frac (43668249103815250059362439781964370635739291137954219297522089541505933501728241601) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5e05807d15ddbf3e
  have hBridge3 : q11EdgeS003G022082P08AtanDown = N3.frac (21380641049) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21380641049 : Int) * (21380641049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (457131811666183820401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G022082P08AtanDown * q11EdgeS003G022082P08AtanDown) = N3.frac (457131811666183820401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P08AtanDown ^ 2) = (q11EdgeS003G022082P08AtanDown * q11EdgeS003G022082P08AtanDown) := pow_two q11EdgeS003G022082P08AtanDown
  have hBridge10 : (q11EdgeS003G022082P08AtanDown ^ 2) = N3.frac (457131811666183820401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43668249103815250059362439781964370635739291137954219297522089541505933501728241601 : Int) * (457131811666183820401 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (19962145825117273287256397352339030058464053368329605221873365147673391132339431951901845336830120702001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P08AtanP4 * (q11EdgeS003G022082P08AtanDown ^ 2)) = N3.frac (19962145825117273287256397352339030058464053368329605221873365147673391132339431951901845336830120702001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19962145825117273287256397352339030058464053368329605221873365147673391132339431951901845336830120702001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (19962145825117273287256397352339030058464053368329605221873365147673391132339431951901845336830120702001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P08AtanP4 * (q11EdgeS003G022082P08AtanDown ^ 2)) = q11EdgeS003G022082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P08AtanDown ^ 2) 4 q11EdgeS003G022082P08AtanP4 q11EdgeS003G022082P08AtanP5 q11EdgeS003G022082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0b5bce9e57bd2b39 : q11EdgeS003G022082P08AtanP6 = N3.frac (9125331885780406994363937685370796592418024912395519939031797049119937369140808435997193611483197880105624934199986225322401) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G022082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P08AtanP6_exact : (q11EdgeS003G022082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G022082P08AtanP6 := by
  have hBridge1 : q11EdgeS003G022082P08AtanP6 = N3.frac (9125331885780406994363937685370796592418024912395519939031797049119937369140808435997193611483197880105624934199986225322401) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0b5bce9e57bd2b39
  have hBridge2 : q11EdgeS003G022082P08AtanP5 = N3.frac (19962145825117273287256397352339030058464053368329605221873365147673391132339431951901845336830120702001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f97a9da84998d2c7
  have hBridge3 : q11EdgeS003G022082P08AtanDown = N3.frac (21380641049) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21380641049 : Int) * (21380641049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (457131811666183820401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G022082P08AtanDown * q11EdgeS003G022082P08AtanDown) = N3.frac (457131811666183820401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P08AtanDown ^ 2) = (q11EdgeS003G022082P08AtanDown * q11EdgeS003G022082P08AtanDown) := pow_two q11EdgeS003G022082P08AtanDown
  have hBridge10 : (q11EdgeS003G022082P08AtanDown ^ 2) = N3.frac (457131811666183820401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19962145825117273287256397352339030058464053368329605221873365147673391132339431951901845336830120702001 : Int) * (457131811666183820401 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (9125331885780406994363937685370796592418024912395519939031797049119937369140808435997193611483197880105624934199986225322401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P08AtanP5 * (q11EdgeS003G022082P08AtanDown ^ 2)) = N3.frac (9125331885780406994363937685370796592418024912395519939031797049119937369140808435997193611483197880105624934199986225322401) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9125331885780406994363937685370796592418024912395519939031797049119937369140808435997193611483197880105624934199986225322401 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (9125331885780406994363937685370796592418024912395519939031797049119937369140808435997193611483197880105624934199986225322401 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P08AtanP5 * (q11EdgeS003G022082P08AtanDown ^ 2)) = q11EdgeS003G022082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P08AtanDown ^ 2) 5 q11EdgeS003G022082P08AtanP5 q11EdgeS003G022082P08AtanP6 q11EdgeS003G022082P08AtanP5_exact hBridge19
def q11EdgeS003G022082P08AtanSeries : QI := ⟨((733645854244362182837055539244638618998621238174746790089510135172012624144583519663886580005276912515377158291735373072318712046259962718844032964739391231 : Rat) / (45045 * 2 ^ 507)), ((733645854261527609414842315405493132042313684816369820492125913216630107889131271939503400063063893344185514099573606560206648628286321786232155492877410561 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G022082P08AtanShifted : QI := ⟨((510909212651478018862203978216131106884158089935931083273102557170061789972990046972464775232168996764855667130255314907381524319824478204046627636331169405300539705252047 : Rat) / (4295825958251953125 * 2 ^ 507)), ((510909212653115041511543076710052485109540603353593172294631280899329292397780440453971575774399928385638126631798001731622831520997974505452756663348956161596918697568049 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G022082P08AtanPositive : QI := ⟨((2316406824756613587635547820246172912464853050690831456353779647649574168806406772999227392450683976825137853104268049832125852006801353547172215502009313387168330293172431 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2316406824758250610293886545200829258374240943130319668654824889992367663262586012896498984671323634356852740664210416390184401071166130573591173589153406755408507108075313 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G022082P08AtanValue : QI := ⟨((1415012195001 : Rat) / 1099511627776), ((1415012195003 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7c8de3c0bf503a9a : q11EdgeS003G022082P08AtanSeries.lo = N3.frac (733645854244362182837055539244638618998621238174746790089510135172012624144583519663886580005276912515377158291735373072318712046259962718844032964739391231) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G022082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3419572d0fc82597 : q11EdgeS003G022082P08AtanSeries.hi = N3.frac (733645854261527609414842315405493132042313684816369820492125913216630107889131271939503400063063893344185514099573606560206648628286321786232155492877410561) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G022082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P08AtanSeries_exact : atser q11EdgeS003G022082P08AtanRatio = q11EdgeS003G022082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G022082P08AtanRatio q11EdgeS003G022082P08AtanDown q11EdgeS003G022082P08AtanUp q11EdgeS003G022082P08AtanH0 q11EdgeS003G022082P08AtanP6 q11EdgeS003G022082P08AtanSeries
    q11EdgeS003G022082P08AtanDown_exact q11EdgeS003G022082P08AtanUp_exact q11EdgeS003G022082P08AtanH0_exact q11EdgeS003G022082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P08AtanDown = N3.frac (21380641049) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G022082P08AtanUp = N3.frac (42761282099) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G022082P08AtanH0 = N3.frac (8733387520910928532242884645948326654128922016723819863668901641088893035775575003706036715044762202326339210861636662197) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b091e3fc44278848
  have hBridge7 : q11EdgeS003G022082P08AtanP6 = N3.frac (9125331885780406994363937685370796592418024912395519939031797049119937369140808435997193611483197880105624934199986225322401) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0b5bce9e57bd2b39
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (21380641049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21380641049 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G022082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (21380641049 : Int) * (8733387520910928532242884645948326654128922016723819863668901641088893035775575003706036715044762202326339210861636662197 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (186725423726412544449177539499334624394129655408885167473240902172208651498673484475815615718787158615502171425646575479092524724653 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G022082P08AtanDown * q11EdgeS003G022082P08AtanH0) = N3.frac (186725423726412544449177539499334624394129655408885167473240902172208651498673484475815615718787158615502171425646575479092524724653) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (21380641049 : Int) * (9125331885780406994363937685370796592418024912395519939031797049119937369140808435997193611483197880105624934199986225322401 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (195105445502865149183624317721116900409682145609468282532161217304650802238961034707727086978478218369176104923954149464362690079838649 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G022082P08AtanDown * q11EdgeS003G022082P08AtanP6) = N3.frac (195105445502865149183624317721116900409682145609468282532161217304650802238961034707727086978478218369176104923954149464362690079838649) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (195105445502865149183624317721116900409682145609468282532161217304650802238961034707727086978478218369176104923954149464362690079838649 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (195105445502865149183624317721116900409682145609468282532161217304650802238961034707727086978478218369176104923954149464362690079838649 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G022082P08AtanDown * q11EdgeS003G022082P08AtanP6) / (13 : Rat)) = N3.frac (195105445502865149183624317721116900409682145609468282532161217304650802238961034707727086978478218369176104923954149464362690079838649) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((186725423726412544449177539499334624394129655408885167473240902172208651498673484475815615718787158615502171425646575479092524724653 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (195105445502865149183624317721116900409682145609468282532161217304650802238961034707727086978478218369176104923954149464362690079838649 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (733645854244362182837055539244638618998621238174746790089510135172012624144583519663886580005276912515377158291735373072318712046259962718844032964739391231 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G022082P08AtanDown * q11EdgeS003G022082P08AtanH0) - ((q11EdgeS003G022082P08AtanDown * q11EdgeS003G022082P08AtanP6) / (13 : Rat))) = N3.frac (733645854244362182837055539244638618998621238174746790089510135172012624144583519663886580005276912515377158291735373072318712046259962718844032964739391231) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((186725423726412544449177539499334624394129655408885167473240902172208651498673484475815615718787158615502171425646575479092524724653 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (195105445502865149183624317721116900409682145609468282532161217304650802238961034707727086978478218369176104923954149464362690079838649 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (733645854244362184189136276579494102841137759982086909928607404245627822092460755585116639521276883039925871052589426370709119169262218506877475218021228801 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G022082P08AtanDown * q11EdgeS003G022082P08AtanH0) + ((q11EdgeS003G022082P08AtanDown * q11EdgeS003G022082P08AtanP6) / (13 : Rat))) = N3.frac (733645854244362184189136276579494102841137759982086909928607404245627822092460755585116639521276883039925871052589426370709119169262218506877475218021228801) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((42761282099 : Int) * 549755813888 - (21380641049 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G022082P08AtanUp - q11EdgeS003G022082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((733645854244362184189136276579494102841137759982086909928607404245627822092460755585116639521276883039925871052589426370709119169262218506877475218021228801 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (733645854261527609414842315405493132042313684816369820492125913216630107889131271939503400063063893344185514099573606560206648628286321786232155492877410561 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G022082P08AtanDown * q11EdgeS003G022082P08AtanH0) + ((q11EdgeS003G022082P08AtanDown * q11EdgeS003G022082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G022082P08AtanUp - q11EdgeS003G022082P08AtanDown)) = N3.frac (733645854261527609414842315405493132042313684816369820492125913216630107889131271939503400063063893344185514099573606560206648628286321786232155492877410561) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G022082P08AtanSeries.lo = N3.frac (733645854244362182837055539244638618998621238174746790089510135172012624144583519663886580005276912515377158291735373072318712046259962718844032964739391231) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7c8de3c0bf503a9a
  have hBridge52 : q11EdgeS003G022082P08AtanSeries.hi = N3.frac (733645854261527609414842315405493132042313684816369820492125913216630107889131271939503400063063893344185514099573606560206648628286321786232155492877410561) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3419572d0fc82597
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (733645854244362182837055539244638618998621238174746790089510135172012624144583519663886580005276912515377158291735373072318712046259962718844032964739391231 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (733645854244362182837055539244638618998621238174746790089510135172012624144583519663886580005276912515377158291735373072318712046259962718844032964739391231 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G022082P08AtanDown * q11EdgeS003G022082P08AtanH0) - ((q11EdgeS003G022082P08AtanDown * q11EdgeS003G022082P08AtanP6) / (13 : Rat))) = q11EdgeS003G022082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (733645854261527609414842315405493132042313684816369820492125913216630107889131271939503400063063893344185514099573606560206648628286321786232155492877410561 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (733645854261527609414842315405493132042313684816369820492125913216630107889131271939503400063063893344185514099573606560206648628286321786232155492877410561 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G022082P08AtanDown * q11EdgeS003G022082P08AtanH0) + ((q11EdgeS003G022082P08AtanDown * q11EdgeS003G022082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G022082P08AtanUp - q11EdgeS003G022082P08AtanDown)) = q11EdgeS003G022082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cc74a5b638ae11fa : q11EdgeS003G022082P08AtanShifted.lo = N3.frac (510909212651478018862203978216131106884158089935931083273102557170061789972990046972464775232168996764855667130255314907381524319824478204046627636331169405300539705252047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G022082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_81da7d9e42fcf9be : q11EdgeS003G022082P08AtanShifted.hi = N3.frac (510909212653115041511543076710052485109540603353593172294631280899329292397780440453971575774399928385638126631798001731622831520997974505452756663348956161596918697568049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G022082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P08AtanShifted_exact : atanS q11EdgeS003G022082P08AtanReduced = q11EdgeS003G022082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G022082P08AtanReduced q11EdgeS003G022082P08AtanRatio q11EdgeS003G022082P08AtanIndex q11EdgeS003G022082P08AtanSeries q11EdgeS003G022082P08AtanShifted
    q11EdgeS003G022082P08AtanIndex_exact q11EdgeS003G022082P08AtanRatio_exact q11EdgeS003G022082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G022082P08AtanSeries.lo = N3.frac (733645854244362182837055539244638618998621238174746790089510135172012624144583519663886580005276912515377158291735373072318712046259962718844032964739391231) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7c8de3c0bf503a9a
  have hBridge9 : q11EdgeS003G022082P08AtanSeries.hi = N3.frac (733645854261527609414842315405493132042313684816369820492125913216630107889131271939503400063063893344185514099573606560206648628286321786232155492877410561) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3419572d0fc82597
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (733645854244362182837055539244638618998621238174746790089510135172012624144583519663886580005276912515377158291735373072318712046259962718844032964739391231 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (510909212651478018862203978216131106884158089935931083273102557170061789972990046972464775232168996764855667130255314907381524319824478204046627636331169405300539705252047 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G022082P08AtanSeries.lo) = N3.frac (510909212651478018862203978216131106884158089935931083273102557170061789972990046972464775232168996764855667130255314907381524319824478204046627636331169405300539705252047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (733645854261527609414842315405493132042313684816369820492125913216630107889131271939503400063063893344185514099573606560206648628286321786232155492877410561 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (510909212653115041511543076710052485109540603353593172294631280899329292397780440453971575774399928385638126631798001731622831520997974505452756663348956161596918697568049 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G022082P08AtanSeries.hi) = N3.frac (510909212653115041511543076710052485109540603353593172294631280899329292397780440453971575774399928385638126631798001731622831520997974505452756663348956161596918697568049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G022082P08AtanShifted.lo = N3.frac (510909212651478018862203978216131106884158089935931083273102557170061789972990046972464775232168996764855667130255314907381524319824478204046627636331169405300539705252047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cc74a5b638ae11fa
  have hBridge21 : q11EdgeS003G022082P08AtanShifted.hi = N3.frac (510909212653115041511543076710052485109540603353593172294631280899329292397780440453971575774399928385638126631798001731622831520997974505452756663348956161596918697568049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_81da7d9e42fcf9be
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (510909212651478018862203978216131106884158089935931083273102557170061789972990046972464775232168996764855667130255314907381524319824478204046627636331169405300539705252047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (510909212651478018862203978216131106884158089935931083273102557170061789972990046972464775232168996764855667130255314907381524319824478204046627636331169405300539705252047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G022082P08AtanSeries.lo) = q11EdgeS003G022082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (510909212653115041511543076710052485109540603353593172294631280899329292397780440453971575774399928385638126631798001731622831520997974505452756663348956161596918697568049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (510909212653115041511543076710052485109540603353593172294631280899329292397780440453971575774399928385638126631798001731622831520997974505452756663348956161596918697568049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G022082P08AtanSeries.hi) = q11EdgeS003G022082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G022082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_af939105e1d0dee6 : q11EdgeS003G022082P08AtanPositive.lo = N3.frac (2316406824756613587635547820246172912464853050690831456353779647649574168806406772999227392450683976825137853104268049832125852006801353547172215502009313387168330293172431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G022082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_80d708cd3426588b : q11EdgeS003G022082P08AtanPositive.hi = N3.frac (2316406824758250610293886545200829258374240943130319668654824889992367663262586012896498984671323634356852740664210416390184401071166130573591173589153406755408507108075313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G022082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P08AtanPositive_exact : atanP q11EdgeS003G022082P08AtanMagnitude = q11EdgeS003G022082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G022082P08AtanMagnitude q11EdgeS003G022082P08AtanReduced q11EdgeS003G022082P08AtanShifted q11EdgeS003G022082P08AtanPositive
    q11EdgeS003G022082P08AtanReduced_exact q11EdgeS003G022082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P08AtanMagnitude = N3.frac (805365763380564708497) (234947393350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (234947393350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 234947393349999999999 rfl
  have hInt7 : (1 : Int) * 234947393350000000000 < (805365763380564708497 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 570418370030564708496 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G022082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G022082P08AtanShifted.lo = N3.frac (510909212651478018862203978216131106884158089935931083273102557170061789972990046972464775232168996764855667130255314907381524319824478204046627636331169405300539705252047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cc74a5b638ae11fa
  have hBridge24 : q11EdgeS003G022082P08AtanShifted.hi = N3.frac (510909212653115041511543076710052485109540603353593172294631280899329292397780440453971575774399928385638126631798001731622831520997974505452756663348956161596918697568049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_81da7d9e42fcf9be
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (510909212653115041511543076710052485109540603353593172294631280899329292397780440453971575774399928385638126631798001731622831520997974505452756663348956161596918697568049 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2316406824756613587635547820246172912464853050690831456353779647649574168806406772999227392450683976825137853104268049832125852006801353547172215502009313387168330293172431 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G022082P08AtanShifted.hi) = N3.frac (2316406824756613587635547820246172912464853050690831456353779647649574168806406772999227392450683976825137853104268049832125852006801353547172215502009313387168330293172431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (510909212651478018862203978216131106884158089935931083273102557170061789972990046972464775232168996764855667130255314907381524319824478204046627636331169405300539705252047 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2316406824758250610293886545200829258374240943130319668654824889992367663262586012896498984671323634356852740664210416390184401071166130573591173589153406755408507108075313 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G022082P08AtanShifted.lo) = N3.frac (2316406824758250610293886545200829258374240943130319668654824889992367663262586012896498984671323634356852740664210416390184401071166130573591173589153406755408507108075313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G022082P08AtanPositive.lo = N3.frac (2316406824756613587635547820246172912464853050690831456353779647649574168806406772999227392450683976825137853104268049832125852006801353547172215502009313387168330293172431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_af939105e1d0dee6
  have hBridge46 : q11EdgeS003G022082P08AtanPositive.hi = N3.frac (2316406824758250610293886545200829258374240943130319668654824889992367663262586012896498984671323634356852740664210416390184401071166130573591173589153406755408507108075313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_80d708cd3426588b
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2316406824756613587635547820246172912464853050690831456353779647649574168806406772999227392450683976825137853104268049832125852006801353547172215502009313387168330293172431 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2316406824756613587635547820246172912464853050690831456353779647649574168806406772999227392450683976825137853104268049832125852006801353547172215502009313387168330293172431 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G022082P08AtanShifted.hi) = q11EdgeS003G022082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2316406824758250610293886545200829258374240943130319668654824889992367663262586012896498984671323634356852740664210416390184401071166130573591173589153406755408507108075313 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2316406824758250610293886545200829258374240943130319668654824889992367663262586012896498984671323634356852740664210416390184401071166130573591173589153406755408507108075313 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G022082P08AtanShifted.lo) = q11EdgeS003G022082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G022082P08AtanValue_exact : atanI q11EdgeS003G022082P08AtanArgument = q11EdgeS003G022082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G022082P08AtanArgument q11EdgeS003G022082P08AtanMagnitude q11EdgeS003G022082P08AtanPositive q11EdgeS003G022082P08AtanValue
    q11EdgeS003G022082P08AtanMagnitude_exact q11EdgeS003G022082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P08AtanArgument = N3.frac (805365763380564708497) (234947393350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (234947393350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 234947393349999999999 rfl
  have hInt7 : (0 : Int) * 234947393350000000000 ≤ (805365763380564708497 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 805365763380564708497 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G022082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G022082P08AtanPositive.lo = N3.frac (2316406824756613587635547820246172912464853050690831456353779647649574168806406772999227392450683976825137853104268049832125852006801353547172215502009313387168330293172431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_af939105e1d0dee6
  have hBridge10 : q11EdgeS003G022082P08AtanPositive.hi = N3.frac (2316406824758250610293886545200829258374240943130319668654824889992367663262586012896498984671323634356852740664210416390184401071166130573591173589153406755408507108075313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_80d708cd3426588b
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1415012195001 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2316406824756613587635547820246172912464853050690831456353779647649574168806406772999227392450683976825137853104268049832125852006801353547172215502009313387168330293172431 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 846268310749865047330030196370605081058097394095666653081162177848483985916185962489226062738217899467521038992592627664047407784818231049432196200182951962030907857043456 rfl
  have hInt13 : (2316406824756613587635547820246172912464853050690831456353779647649574168806406772999227392450683976825137853104268049832125852006801353547172215502009313387168330293172431 : Int) * 1099511627776 < ((1415012195001 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 953656981397128489471045607994619574845206328609531753196607105304474349765559219697259548941718047295927333645663517338518404240443091339327368317193048037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS003G022082P08AtanPositive.lo) = N3.frac (1415012195001) 1099511627776 := root129_rdn_cert (1415012195001 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1415012195003 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2316406824758250610293886545200829258374240943130319668654824889992367663262586012896498984671323634356852740664210416390184401071166130573591173589153406755408507108075313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 846268466379077685399505073524581041082481558876989201348667767232393611301932163981548847693296318469116893350958174733959379516754471202393990060290342237953751030693887 rfl
  have hInt17 : (2316406824758250610293886545200829258374240943130319668654824889992367663262586012896498984671323634356852740664210416390184401071166130573591173589153406755408507108075313 : Int) * 1099511627776 ≤ (1415012195003 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 953656825767915851401570730840643614820822163828209204929101515920564724379813018204936763986639628294331479287297970268606432508506851186365574457085657762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS003G022082P08AtanPositive.hi) = N3.frac (1415012195003) 1099511627776 := root129_rup_cert (1415012195003 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G022082P08AtanValue.lo = N3.frac (1415012195001) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G022082P08AtanValue.hi = N3.frac (1415012195003) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1415012195001 : Int) * 1099511627776 = (1415012195001 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G022082P08AtanPositive.lo) = q11EdgeS003G022082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1415012195003 : Int) * 1099511627776 = (1415012195003 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G022082P08AtanPositive.hi) = q11EdgeS003G022082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G022082P08 : EV := ⟨⟨((-1148539213 : Rat) / 2147483648), ((-294026038517 : Rat) / 549755813888)⟩, ⟨((154404984033 : Rat) / 1099511627776), ((154404984051 : Rat) / 1099511627776)⟩, ⟨((1415012195001 : Rat) / 1099511627776), ((1415012195003 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G022082P08AtU_exact : edge q11EdgeS003G022082P08U q11EdgeS003G022082Y = q11EdgeS003G022082P08 := by
  refine q11Edge082_exact q11EdgeS003G022082P08U q11EdgeS003G022082Y q11EdgeS003G022082P08LogArgument q11EdgeS003G022082P08AtanArgument q11EdgeS003G022082P08LogValue q11EdgeS003G022082P08AtanValue q11EdgeS003G022082P08
    q11EdgeS003G022082P08LogArgument_exact q11EdgeS003G022082P08AtanArgument_exact q11EdgeS003G022082P08LogValue_exact q11EdgeS003G022082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P08U = N3.frac (5637560343663952959479) (5103156446461967605000) := rfl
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
  have hInt18 : (0 : Int) * 5103156446461967605000 ≤ (5637560343663952959479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5637560343663952959479 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G022082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1020631289292393521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1020631289292393520 rfl
  have hInt22 : (0 : Int) * 1020631289292393521 ≤ (328926350690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 328926350690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G022082P08LogValue.lo = N3.frac (154404984033) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G022082P08LogValue.hi = N3.frac (154404984051) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (154404984033 : Int) * (1099511627776 : Int) = (154404984033 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P08LogValue.lo) = N3.frac (154404984033) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (154404984051 : Int) * (1099511627776 : Int) = (154404984051 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P08LogValue.hi) = N3.frac (154404984051) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G022082P08AtanValue.lo = N3.frac (1415012195001) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G022082P08AtanValue.hi = N3.frac (1415012195003) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((154404984033 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-945106643743 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P08LogValue.lo) - (1 : Rat)) = N3.frac (-945106643743) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5610979851244985797449330196480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5637560343663952959479 : Int) * (-945106643743 : Int) * (5610979851244985797449330196480000 : Int) = (-5328095735298872236985429767889897 : Int) * 5103156446461967605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P08LogValue.lo) - (1 : Rat))) = N3.frac (-5328095735298872236985429767889897) (5610979851244985797449330196480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (213833073599275373378404352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (328926350690000000 : Int) * (1415012195001 : Int) * (213833073599275373378404352 : Int) = (88688033057074236071015625 : Int) * 1020631289292393521 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G022082Y * q11EdgeS003G022082P08AtanValue.lo) = N3.frac (88688033057074236071015625) (213833073599275373378404352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5610979851244985797449330196480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (213833073599275373378404352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5610979851244985797449330196480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5328095735298872236985429767889897 : Int) * 213833073599275373378404352 + (88688033057074236071015625 : Int) * 5610979851244985797449330196480000) * (5610979851244985797449330196480000 : Int) = (-3000921747881244282481979767889897 : Int) * 5610979851244985797449330196480000 * 213833073599275373378404352 := rfl
  have hBridge57 : ((q11EdgeS003G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P08AtanValue.lo)) = N3.frac (-3000921747881244282481979767889897) (5610979851244985797449330196480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((154404984051 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-945106643725 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P08LogValue.hi) - (1 : Rat)) = N3.frac (-945106643725) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (224439194049799431897973207859200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5637560343663952959479 : Int) * (-945106643725 : Int) * (224439194049799431897973207859200 : Int) = (-213123829407895846031979144584771 : Int) * 5103156446461967605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P08LogValue.hi) - (1 : Rat))) = N3.frac (-213123829407895846031979144584771) (224439194049799431897973207859200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8767156017570290308514578432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (328926350690000000 : Int) * (1415012195003 : Int) * (8767156017570290308514578432 : Int) = (3636209355345183153141171875 : Int) * 1020631289292393521 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G022082Y * q11EdgeS003G022082P08AtanValue.hi) = N3.frac (3636209355345183153141171875) (8767156017570290308514578432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (224439194049799431897973207859200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8767156017570290308514578432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (224439194049799431897973207859200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-213123829407895846031979144584771 : Int) * 8767156017570290308514578432 + (3636209355345183153141171875 : Int) * 224439194049799431897973207859200) * (224439194049799431897973207859200 : Int) = (-120036869911059157311565144584771 : Int) * 224439194049799431897973207859200 * 8767156017570290308514578432 := rfl
  have hBridge77 : ((q11EdgeS003G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P08AtanValue.hi)) = N3.frac (-120036869911059157311565144584771) (224439194049799431897973207859200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5610979851244985797449330196480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-588052077056 : Int) * 5610979851244985797449330196480000 ≤ (-3000921747881244282481979767889897 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2673825523244392976325272747900928 rfl
  have hInt80 : (-3000921747881244282481979767889897 : Int) * 1099511627776 < ((-588052077056 : Int)+1) * 5610979851244985797449330196480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2937154328000592821124057448579071 rfl
  have hBridge81 : (rdn ((q11EdgeS003G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P08AtanValue.lo))) = N3.frac (-588052077056) 1099511627776 := root129_rdn_cert (-588052077056 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (224439194049799431897973207859200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-588052077034 : Int)-1) * 224439194049799431897973207859200 < (-120036869911059157311565144584771 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1358752896332975717992003272703 rfl
  have hInt84 : (-120036869911059157311565144584771 : Int) * 1099511627776 ≤ (-588052077034 : Int) * 224439194049799431897973207859200 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 223080441153466456179981204586496 rfl
  have hBridge85 : (rup ((q11EdgeS003G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P08AtanValue.hi))) = N3.frac (-588052077034) 1099511627776 := root129_rup_cert (-588052077034 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G022082P08.g.lo = N3.frac (-1148539213) (2147483648) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-588052077056 : Int) * 2147483648 = (-1148539213 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P08AtanValue.lo))) = q11EdgeS003G022082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G022082P08.g.hi = N3.frac (-294026038517) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-588052077034 : Int) * 549755813888 = (-294026038517 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P08AtanValue.hi))) = q11EdgeS003G022082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G022082P08.l.lo = N3.frac (154404984033) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (154404984033 : Int) * 1099511627776 = (154404984033 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P08LogValue.lo) = q11EdgeS003G022082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G022082P08.l.hi = N3.frac (154404984051) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (154404984051 : Int) * 1099511627776 = (154404984051 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P08LogValue.hi) = q11EdgeS003G022082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G022082P08.a.lo = N3.frac (1415012195001) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1415012195001 : Int) * 1099511627776 = (1415012195001 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G022082P08AtanValue.lo = q11EdgeS003G022082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G022082P08.a.hi = N3.frac (1415012195003) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1415012195003 : Int) * 1099511627776 = (1415012195003 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G022082P08AtanValue.hi = q11EdgeS003G022082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G022082P08_exact : edge (q11EdgeS003G022082X - pinnedEdge 8) q11EdgeS003G022082Y = q11EdgeS003G022082P08 := by
  rw [q11EdgeS003G022082P08U_exact]
  exact q11EdgeS003G022082P08AtU_exact

end Li2Lean.P0.Q11Data
end
