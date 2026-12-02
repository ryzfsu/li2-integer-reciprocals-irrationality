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
def q11EdgeS003G022082P00U : Rat := ((10740716790125920564479 : Rat) / 5103156446461967605000)
def q11EdgeS003G022082P00LogArgument : Rat := ((118067810770148879929130101793378709996541441 : Rat) / 26042205717066336838811277728069436025000000)
def q11EdgeS003G022082P00AtanArgument : Rat := ((10740716790125920564479 : Rat) / 1644631753450000000000)
theorem q11EdgeS003G022082P00U_exact : q11EdgeS003G022082X - pinnedEdge 0 = q11EdgeS003G022082P00U := by
  have hBridge1 : q11EdgeS003G022082X = N3.frac (12016505901741412465729) (5103156446461967605000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12016505901741412465729 : Int) * 32 - (8 : Int) * 5103156446461967605000) * (5103156446461967605000 : Int) = (10740716790125920564479 : Int) * 5103156446461967605000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G022082X - pinnedEdge 0) = N3.frac (10740716790125920564479) (5103156446461967605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G022082P00U = N3.frac (10740716790125920564479) (5103156446461967605000) := rfl
  have hInt9 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10740716790125920564479 : Int) * 5103156446461967605000 = (10740716790125920564479 : Int) * 5103156446461967605000 := rfl
  have hBridge12 : (q11EdgeS003G022082X - pinnedEdge 0) = q11EdgeS003G022082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G022082P00LogArgument_exact : q11EdgeS003G022082P00U ^ 2 + q11EdgeS003G022082Y ^ 2 = q11EdgeS003G022082P00LogArgument := by
  have hBridge1 : q11EdgeS003G022082P00U = N3.frac (10740716790125920564479) (5103156446461967605000) := rfl
  have hInt2 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10740716790125920564479 : Int) * (10740716790125920564479 : Int) * (26042205717066336838811277728069436025000000 : Int) = (115362997165692858342227601793378709996541441 : Int) * 5103156446461967605000 * 5103156446461967605000 := rfl
  have hBridge6 : (q11EdgeS003G022082P00U * q11EdgeS003G022082P00U) = N3.frac (115362997165692858342227601793378709996541441) (26042205717066336838811277728069436025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P00U ^ 2) = (q11EdgeS003G022082P00U * q11EdgeS003G022082P00U) := pow_two q11EdgeS003G022082P00U
  have hBridge8 : (q11EdgeS003G022082P00U ^ 2) = N3.frac (115362997165692858342227601793378709996541441) (26042205717066336838811277728069436025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((115362997165692858342227601793378709996541441 : Int) * 1041688228682653473552451109122777441 + (108192544178240863476100000000000000 : Int) * 26042205717066336838811277728069436025000000) * (26042205717066336838811277728069436025000000 : Int) = (118067810770148879929130101793378709996541441 : Int) * 26042205717066336838811277728069436025000000 * 1041688228682653473552451109122777441 := rfl
  have hBridge21 : ((q11EdgeS003G022082P00U ^ 2) + (q11EdgeS003G022082Y ^ 2)) = N3.frac (118067810770148879929130101793378709996541441) (26042205717066336838811277728069436025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G022082P00LogArgument = N3.frac (118067810770148879929130101793378709996541441) (26042205717066336838811277728069436025000000) := rfl
  have hInt23 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (118067810770148879929130101793378709996541441 : Int) * 26042205717066336838811277728069436025000000 = (118067810770148879929130101793378709996541441 : Int) * 26042205717066336838811277728069436025000000 := rfl
  have hBridge26 : ((q11EdgeS003G022082P00U ^ 2) + (q11EdgeS003G022082Y ^ 2)) = q11EdgeS003G022082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G022082P00AtanArgument_exact : q11EdgeS003G022082P00U / q11EdgeS003G022082Y = q11EdgeS003G022082P00AtanArgument := by
  have hBridge1 : q11EdgeS003G022082P00U = N3.frac (10740716790125920564479) (5103156446461967605000) := rfl
  have hBridge2 : q11EdgeS003G022082Y = N3.frac (328926350690000000) (1020631289292393521) := rfl
  have hInt3 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (328926350690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10740716790125920564479 : Int) * 1020631289292393521 * (1644631753450000000000 : Int) = (10740716790125920564479 : Int) * 5103156446461967605000 * (328926350690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G022082P00U / q11EdgeS003G022082Y) = N3.frac (10740716790125920564479) (1644631753450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G022082P00AtanArgument = N3.frac (10740716790125920564479) (1644631753450000000000) := rfl
  have hInt10 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10740716790125920564479 : Int) * 1644631753450000000000 = (10740716790125920564479 : Int) * 1644631753450000000000 := rfl
  have hBridge13 : (q11EdgeS003G022082P00U / q11EdgeS003G022082Y) = q11EdgeS003G022082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G022082P00LogK : Int := 2
def q11EdgeS003G022082P00LogDown : Rat := ((1246216739647 : Rat) / 1099511627776)
def q11EdgeS003G022082P00LogUp : Rat := ((19472136557 : Rat) / 17179869184)
def q11EdgeS003G022082P00LogY : Rat := ((146705111871 : Rat) / 2345728367423)
theorem q11EdgeS003G022082P00LogK_exact : logRed q11EdgeS003G022082P00LogArgument = q11EdgeS003G022082P00LogK := by
  have hBridge1 : q11EdgeS003G022082P00LogArgument = N3.frac (118067810770148879929130101793378709996541441) (26042205717066336838811277728069436025000000) := rfl
  have hInt2 : (26042205717066336838811277728069436025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6193936163549808022553526480767657401691839 : Int) * 118067810770148879929130101793378709996541441 + (28081510868379790673077819651045884881075363 : Int) * 26042205717066336838811277728069436025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G022082P00LogArgument.num = (118067810770148879929130101793378709996541441 : Int) ∧ q11EdgeS003G022082P00LogArgument.den = (26042205717066336838811277728069436025000000 : Nat) := N3.canonical hInt2 (-6193936163549808022553526480767657401691839) (28081510868379790673077819651045884881075363) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 118067810770148879929130101793378709996541441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (118067810770148879929130101793378709996541441 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 118067810770148879929130101793378709996541441 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26042205717066336838811277728069436025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26042205717066336838811277728069436025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26042205717066336838811277728069436025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (104168822868265347355245110912277744100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (118067810770148879929130101793378709996541441 : Int) * 1 * (104168822868265347355245110912277744100000000 : Int) = (118067810770148879929130101793378709996541441 : Int) * 26042205717066336838811277728069436025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G022082P00LogArgument / pow2z (2 : Int)) = N3.frac (118067810770148879929130101793378709996541441) (104168822868265347355245110912277744100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (104168822868265347355245110912277744100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104168822868265347355245110912277744099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (118067810770148879929130101793378709996541441 : Int) * 3 ≤ (4 : Int) * 104168822868265347355245110912277744100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62471859162614749633590138268974846410375677 rfl
  have hBridge42 : (q11EdgeS003G022082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (104168822868265347355245110912277744100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104168822868265347355245110912277744099999999 rfl
  have hInt45 : (2 : Int) * 104168822868265347355245110912277744100000000 ≤ (118067810770148879929130101793378709996541441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145865786573915945076900083555580641789624323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G022082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G022082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G022082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 118067810770148879929130101793378709996541441 : Int) - (Nat.log2 26042205717066336838811277728069436025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G022082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G022082P00LogDown_exact : rdn (q11EdgeS003G022082P00LogArgument / pow2z q11EdgeS003G022082P00LogK) = q11EdgeS003G022082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G022082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G022082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G022082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P00LogArgument = N3.frac (118067810770148879929130101793378709996541441) (26042205717066336838811277728069436025000000) := rfl
  have hInt10 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (104168822868265347355245110912277744100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (118067810770148879929130101793378709996541441 : Int) * 1 * (104168822868265347355245110912277744100000000 : Int) = (118067810770148879929130101793378709996541441 : Int) * 26042205717066336838811277728069436025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P00LogArgument / pow2z q11EdgeS003G022082P00LogK) = N3.frac (118067810770148879929130101793378709996541441) (104168822868265347355245110912277744100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (104168822868265347355245110912277744100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1246216739647 : Int) * 104168822868265347355245110912277744100000000 ≤ (118067810770148879929130101793378709996541441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79642997217497336882730172298132791450665216 rfl
  have hInt18 : (118067810770148879929130101793378709996541441 : Int) * 1099511627776 < ((1246216739647 : Int)+1) * 104168822868265347355245110912277744100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24525825650768010472514938614144952649334783 rfl
  have hBridge19 : (rdn (q11EdgeS003G022082P00LogArgument / pow2z q11EdgeS003G022082P00LogK)) = N3.frac (1246216739647) 1099511627776 := root129_rdn_cert (1246216739647 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G022082P00LogDown = N3.frac (1246216739647) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1246216739647 : Int) * 1099511627776 = (1246216739647 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G022082P00LogArgument / pow2z q11EdgeS003G022082P00LogK)) = q11EdgeS003G022082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G022082P00LogUp_exact : rup (q11EdgeS003G022082P00LogArgument / pow2z q11EdgeS003G022082P00LogK) = q11EdgeS003G022082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G022082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G022082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G022082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P00LogArgument = N3.frac (118067810770148879929130101793378709996541441) (26042205717066336838811277728069436025000000) := rfl
  have hInt10 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (104168822868265347355245110912277744100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (118067810770148879929130101793378709996541441 : Int) * 1 * (104168822868265347355245110912277744100000000 : Int) = (118067810770148879929130101793378709996541441 : Int) * 26042205717066336838811277728069436025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P00LogArgument / pow2z q11EdgeS003G022082P00LogK) = N3.frac (118067810770148879929130101793378709996541441) (104168822868265347355245110912277744100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (104168822868265347355245110912277744100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1246216739648 : Int)-1) * 104168822868265347355245110912277744100000000 < (118067810770148879929130101793378709996541441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79642997217497336882730172298132791450665215 rfl
  have hInt18 : (118067810770148879929130101793378709996541441 : Int) * 1099511627776 ≤ (1246216739648 : Int) * 104168822868265347355245110912277744100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24525825650768010472514938614144952649334784 rfl
  have hBridge19 : (rup (q11EdgeS003G022082P00LogArgument / pow2z q11EdgeS003G022082P00LogK)) = N3.frac (1246216739648) 1099511627776 := root129_rup_cert (1246216739648 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G022082P00LogUp = N3.frac (19472136557) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1246216739648 : Int) * 17179869184 = (19472136557 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G022082P00LogArgument / pow2z q11EdgeS003G022082P00LogK)) = q11EdgeS003G022082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G022082P00LogY_exact : logCoordinate q11EdgeS003G022082P00LogDown = q11EdgeS003G022082P00LogY := by
  have hBridge1 : q11EdgeS003G022082P00LogDown = N3.frac (1246216739647) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1246216739647 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (146705111871 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G022082P00LogDown - (1 : Rat)) = N3.frac (146705111871) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1246216739647 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2345728367423 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G022082P00LogDown + (1 : Rat)) = N3.frac (2345728367423) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2345728367423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2345728367423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (146705111871 : Int) * 1099511627776 * (2345728367423 : Int) = (146705111871 : Int) * 1099511627776 * (2345728367423 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G022082P00LogDown - (1 : Rat)) / (q11EdgeS003G022082P00LogDown + (1 : Rat))) = N3.frac (146705111871) (2345728367423) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G022082P00LogDown = ((q11EdgeS003G022082P00LogDown - (1 : Rat)) / (q11EdgeS003G022082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G022082P00LogDown = N3.frac (146705111871) (2345728367423) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G022082P00LogY = N3.frac (146705111871) (2345728367423) := rfl
  have hInt23 : (2345728367423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2345728367423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (146705111871 : Int) * 2345728367423 = (146705111871 : Int) * 2345728367423 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G022082P00LogDown = q11EdgeS003G022082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G022082P00LogH0 : Rat := ((277783910501792598884756115938698399052631852264516382236401812470288352726325296315286264914438683335871923547902111134515604 : Rat) / 277421354941906785672740837823312030889657998943708742129601535474690680061542173191815789539739036481502401566228929956160695)
def q11EdgeS003G022082P00LogH1 : Rat := ((50536519749167194355693279202536102962784758942801465474925749361638220084071421270331400256851610647 : Rat) / 151253594186025094085737309554834452024441701319804458097636867590084918250793429589871464057710067365)
def q11EdgeS003G022082P00LogH2 : Rat := ((1837698962556127262869337662890866439210091310239355649681752352240175673504 : Rat) / 9162816915558902380408214686330798323640354414576436291344219725320816979895)
def q11EdgeS003G022082P00LogH3 : Rat := ((47723133725929481831377713265729939767446214260305 : Rat) / 333045495995794948381751539857334983282909604573451)
def q11EdgeS003G022082P00LogH4 : Rat := ((60720558819704445390355988 : Rat) / 544741715799564315878431971)
def q11EdgeS003G022082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G022082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G022082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G022082P00LogP1 : Rat := ((21522389849082625120641 : Rat) / 5502441573732972887660929)
def q11EdgeS003G022082P00LogP2 : Rat := ((463213264815894822916519344456978939804250881 : Rat) / 30276863272344995307431958168848634843900873143041)
def q11EdgeS003G022082P00LogP3 : Rat := ((9969456468634036642478073303950862693557359327819429474967255534721 : Rat) / 166596671191980043280149357933287242248006443901389750751713085914923945089)
def q11EdgeS003G022082P00LogP4 : Rat := ((214566528701400304673410212192093504222547889588297555264921127155701278225209997589276161 : Rat) / 916688449612273297489317027605057284996616371635178533925071924788393443944202603574978570046727681)
def q11EdgeS003G022082P00LogP5 : Rat := ((4617984479275913654707985000335323948225456470644288554914888006207072905797173907313067601182462950970490339201 : Rat) / 5044024635307396103140742505878400561630145435340158947810937008630739637482584967123923446177073390572770937567798726475649)
def q11EdgeS003G022082P00LogP6 : Rat := ((99390062279989036437006065360506984217692890473861947262881343100610413074731892311311406927108820575489355450549618802956407636547841 : Rat) / 27754450852248713254673943846794209933970274427720048521631635663823842329632076521815764446551506198607327284336612655312703943531404427219487217921)
theorem q11EdgeS003G022082P00LogH6_exact : hsum (q11EdgeS003G022082P00LogY ^ 2) 6 0 = q11EdgeS003G022082P00LogH6 := by
  have hBridge1 : q11EdgeS003G022082P00LogY = N3.frac (146705111871) (2345728367423) := rfl
  have hInt2 : (2345728367423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2345728367423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5502441573732972887660929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (146705111871 : Int) * (146705111871 : Int) * (5502441573732972887660929 : Int) = (21522389849082625120641 : Int) * 2345728367423 * 2345728367423 := rfl
  have hBridge6 : (q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogY) = N3.frac (21522389849082625120641) (5502441573732972887660929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P00LogY ^ 2) = (q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogY) := pow_two q11EdgeS003G022082P00LogY
  have hBridge8 : (q11EdgeS003G022082P00LogY ^ 2) = N3.frac (21522389849082625120641) (5502441573732972887660929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G022082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G022082P00LogH5_exact : hsum (q11EdgeS003G022082P00LogY ^ 2) 5 1 = q11EdgeS003G022082P00LogH5 := by
  have hBridge1 : q11EdgeS003G022082P00LogY = N3.frac (146705111871) (2345728367423) := rfl
  have hInt2 : (2345728367423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2345728367423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5502441573732972887660929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (146705111871 : Int) * (146705111871 : Int) * (5502441573732972887660929 : Int) = (21522389849082625120641 : Int) * 2345728367423 * 2345728367423 := rfl
  have hBridge6 : (q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogY) = N3.frac (21522389849082625120641) (5502441573732972887660929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P00LogY ^ 2) = (q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogY) := pow_two q11EdgeS003G022082P00LogY
  have hBridge8 : (q11EdgeS003G022082P00LogY ^ 2) = N3.frac (21522389849082625120641) (5502441573732972887660929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5502441573732972887660929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21522389849082625120641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5502441573732972887660929 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G022082P00LogY ^ 2) * q11EdgeS003G022082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G022082P00LogY ^ 2) * q11EdgeS003G022082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G022082P00LogY ^ 2) * q11EdgeS003G022082P00LogH6)) = q11EdgeS003G022082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P00LogY ^ 2) 5 0 q11EdgeS003G022082P00LogH6 q11EdgeS003G022082P00LogH5 q11EdgeS003G022082P00LogH6_exact hBridge32
theorem q11EdgeS003G022082P00LogH4_exact : hsum (q11EdgeS003G022082P00LogY ^ 2) 4 2 = q11EdgeS003G022082P00LogH4 := by
  have hBridge1 : q11EdgeS003G022082P00LogY = N3.frac (146705111871) (2345728367423) := rfl
  have hInt2 : (2345728367423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2345728367423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5502441573732972887660929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (146705111871 : Int) * (146705111871 : Int) * (5502441573732972887660929 : Int) = (21522389849082625120641 : Int) * 2345728367423 * 2345728367423 := rfl
  have hBridge6 : (q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogY) = N3.frac (21522389849082625120641) (5502441573732972887660929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P00LogY ^ 2) = (q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogY) := pow_two q11EdgeS003G022082P00LogY
  have hBridge8 : (q11EdgeS003G022082P00LogY ^ 2) = N3.frac (21522389849082625120641) (5502441573732972887660929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P00LogH4 = N3.frac (60720558819704445390355988) (544741715799564315878431971) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5502441573732972887660929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60526857311062701764270219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21522389849082625120641 : Int) * (1 : Int) * (60526857311062701764270219 : Int) = (21522389849082625120641 : Int) * 5502441573732972887660929 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G022082P00LogY ^ 2) * q11EdgeS003G022082P00LogH5) = N3.frac (21522389849082625120641) (60526857311062701764270219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60526857311062701764270219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (544741715799564315878431971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60526857311062701764270219 + (21522389849082625120641 : Int) * 9) * (544741715799564315878431971 : Int) = (60720558819704445390355988 : Int) * 9 * 60526857311062701764270219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G022082P00LogY ^ 2) * q11EdgeS003G022082P00LogH5)) = N3.frac (60720558819704445390355988) (544741715799564315878431971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (544741715799564315878431971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (544741715799564315878431971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60720558819704445390355988 : Int) * 544741715799564315878431971 = (60720558819704445390355988 : Int) * 544741715799564315878431971 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G022082P00LogY ^ 2) * q11EdgeS003G022082P00LogH5)) = q11EdgeS003G022082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P00LogY ^ 2) 4 1 q11EdgeS003G022082P00LogH5 q11EdgeS003G022082P00LogH4 q11EdgeS003G022082P00LogH5_exact hBridge32
theorem q11EdgeS003G022082P00LogH3_exact : hsum (q11EdgeS003G022082P00LogY ^ 2) 3 3 = q11EdgeS003G022082P00LogH3 := by
  have hBridge1 : q11EdgeS003G022082P00LogY = N3.frac (146705111871) (2345728367423) := rfl
  have hInt2 : (2345728367423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2345728367423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5502441573732972887660929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (146705111871 : Int) * (146705111871 : Int) * (5502441573732972887660929 : Int) = (21522389849082625120641 : Int) * 2345728367423 * 2345728367423 := rfl
  have hBridge6 : (q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogY) = N3.frac (21522389849082625120641) (5502441573732972887660929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P00LogY ^ 2) = (q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogY) := pow_two q11EdgeS003G022082P00LogY
  have hBridge8 : (q11EdgeS003G022082P00LogY ^ 2) = N3.frac (21522389849082625120641) (5502441573732972887660929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P00LogH3 = N3.frac (47723133725929481831377713265729939767446214260305) (333045495995794948381751539857334983282909604573451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P00LogH4 = N3.frac (60720558819704445390355988) (544741715799564315878431971) := rfl
  have hInt19 : (5502441573732972887660929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (544741715799564315878431971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (333045495995794948381751539857334983282909604573451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21522389849082625120641 : Int) * (60720558819704445390355988 : Int) * (333045495995794948381751539857334983282909604573451 : Int) = (145205726530203491127493286110656441316270749812 : Int) * 5502441573732972887660929 * 544741715799564315878431971 := rfl
  have hBridge23 : ((q11EdgeS003G022082P00LogY ^ 2) * q11EdgeS003G022082P00LogH4) = N3.frac (145205726530203491127493286110656441316270749812) (333045495995794948381751539857334983282909604573451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (333045495995794948381751539857334983282909604573451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (333045495995794948381751539857334983282909604573451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 333045495995794948381751539857334983282909604573451 + (145205726530203491127493286110656441316270749812 : Int) * 7) * (333045495995794948381751539857334983282909604573451 : Int) = (47723133725929481831377713265729939767446214260305 : Int) * 7 * 333045495995794948381751539857334983282909604573451 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G022082P00LogY ^ 2) * q11EdgeS003G022082P00LogH4)) = N3.frac (47723133725929481831377713265729939767446214260305) (333045495995794948381751539857334983282909604573451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (333045495995794948381751539857334983282909604573451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (333045495995794948381751539857334983282909604573451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47723133725929481831377713265729939767446214260305 : Int) * 333045495995794948381751539857334983282909604573451 = (47723133725929481831377713265729939767446214260305 : Int) * 333045495995794948381751539857334983282909604573451 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G022082P00LogY ^ 2) * q11EdgeS003G022082P00LogH4)) = q11EdgeS003G022082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P00LogY ^ 2) 3 2 q11EdgeS003G022082P00LogH4 q11EdgeS003G022082P00LogH3 q11EdgeS003G022082P00LogH4_exact hBridge32
theorem q11EdgeS003G022082P00LogH2_exact : hsum (q11EdgeS003G022082P00LogY ^ 2) 2 4 = q11EdgeS003G022082P00LogH2 := by
  have hBridge1 : q11EdgeS003G022082P00LogY = N3.frac (146705111871) (2345728367423) := rfl
  have hInt2 : (2345728367423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2345728367423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5502441573732972887660929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (146705111871 : Int) * (146705111871 : Int) * (5502441573732972887660929 : Int) = (21522389849082625120641 : Int) * 2345728367423 * 2345728367423 := rfl
  have hBridge6 : (q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogY) = N3.frac (21522389849082625120641) (5502441573732972887660929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P00LogY ^ 2) = (q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogY) := pow_two q11EdgeS003G022082P00LogY
  have hBridge8 : (q11EdgeS003G022082P00LogY ^ 2) = N3.frac (21522389849082625120641) (5502441573732972887660929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P00LogH2 = N3.frac (1837698962556127262869337662890866439210091310239355649681752352240175673504) (9162816915558902380408214686330798323640354414576436291344219725320816979895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P00LogH3 = N3.frac (47723133725929481831377713265729939767446214260305) (333045495995794948381751539857334983282909604573451) := rfl
  have hInt19 : (5502441573732972887660929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (333045495995794948381751539857334983282909604573451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1832563383111780476081642937266159664728070882915287258268843945064163395979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21522389849082625120641 : Int) * (47723133725929481831377713265729939767446214260305 : Int) * (1832563383111780476081642937266159664728070882915287258268843945064163395979 : Int) = (1027115888869357357538945124941354896404085464813678282581681435202455505 : Int) * 5502441573732972887660929 * 333045495995794948381751539857334983282909604573451 := rfl
  have hBridge23 : ((q11EdgeS003G022082P00LogY ^ 2) * q11EdgeS003G022082P00LogH3) = N3.frac (1027115888869357357538945124941354896404085464813678282581681435202455505) (1832563383111780476081642937266159664728070882915287258268843945064163395979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1832563383111780476081642937266159664728070882915287258268843945064163395979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9162816915558902380408214686330798323640354414576436291344219725320816979895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1832563383111780476081642937266159664728070882915287258268843945064163395979 + (1027115888869357357538945124941354896404085464813678282581681435202455505 : Int) * 5) * (9162816915558902380408214686330798323640354414576436291344219725320816979895 : Int) = (1837698962556127262869337662890866439210091310239355649681752352240175673504 : Int) * 5 * 1832563383111780476081642937266159664728070882915287258268843945064163395979 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G022082P00LogY ^ 2) * q11EdgeS003G022082P00LogH3)) = N3.frac (1837698962556127262869337662890866439210091310239355649681752352240175673504) (9162816915558902380408214686330798323640354414576436291344219725320816979895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9162816915558902380408214686330798323640354414576436291344219725320816979895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9162816915558902380408214686330798323640354414576436291344219725320816979895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1837698962556127262869337662890866439210091310239355649681752352240175673504 : Int) * 9162816915558902380408214686330798323640354414576436291344219725320816979895 = (1837698962556127262869337662890866439210091310239355649681752352240175673504 : Int) * 9162816915558902380408214686330798323640354414576436291344219725320816979895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G022082P00LogY ^ 2) * q11EdgeS003G022082P00LogH3)) = q11EdgeS003G022082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P00LogY ^ 2) 2 3 q11EdgeS003G022082P00LogH3 q11EdgeS003G022082P00LogH2 q11EdgeS003G022082P00LogH3_exact hBridge32
theorem q11EdgeS003G022082P00LogH1_exact : hsum (q11EdgeS003G022082P00LogY ^ 2) 1 5 = q11EdgeS003G022082P00LogH1 := by
  have hBridge1 : q11EdgeS003G022082P00LogY = N3.frac (146705111871) (2345728367423) := rfl
  have hInt2 : (2345728367423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2345728367423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5502441573732972887660929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (146705111871 : Int) * (146705111871 : Int) * (5502441573732972887660929 : Int) = (21522389849082625120641 : Int) * 2345728367423 * 2345728367423 := rfl
  have hBridge6 : (q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogY) = N3.frac (21522389849082625120641) (5502441573732972887660929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P00LogY ^ 2) = (q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogY) := pow_two q11EdgeS003G022082P00LogY
  have hBridge8 : (q11EdgeS003G022082P00LogY ^ 2) = N3.frac (21522389849082625120641) (5502441573732972887660929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P00LogH1 = N3.frac (50536519749167194355693279202536102962784758942801465474925749361638220084071421270331400256851610647) (151253594186025094085737309554834452024441701319804458097636867590084918250793429589871464057710067365) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P00LogH2 = N3.frac (1837698962556127262869337662890866439210091310239355649681752352240175673504) (9162816915558902380408214686330798323640354414576436291344219725320816979895) := rfl
  have hInt19 : (5502441573732972887660929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9162816915558902380408214686330798323640354414576436291344219725320816979895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50417864728675031361912436518278150674813900439934819365878955863361639416931143196623821352570022455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21522389849082625120641 : Int) * (1837698962556127262869337662890866439210091310239355649681752352240175673504 : Int) * (50417864728675031361912436518278150674813900439934819365878955863361639416931143196623821352570022455 : Int) = (39551673497387664593614228085984095990286167622215369682264499425526889046759357902526301427196064 : Int) * 5502441573732972887660929 * 9162816915558902380408214686330798323640354414576436291344219725320816979895 := rfl
  have hBridge23 : ((q11EdgeS003G022082P00LogY ^ 2) * q11EdgeS003G022082P00LogH2) = N3.frac (39551673497387664593614228085984095990286167622215369682264499425526889046759357902526301427196064) (50417864728675031361912436518278150674813900439934819365878955863361639416931143196623821352570022455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50417864728675031361912436518278150674813900439934819365878955863361639416931143196623821352570022455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (151253594186025094085737309554834452024441701319804458097636867590084918250793429589871464057710067365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50417864728675031361912436518278150674813900439934819365878955863361639416931143196623821352570022455 + (39551673497387664593614228085984095990286167622215369682264499425526889046759357902526301427196064 : Int) * 3) * (151253594186025094085737309554834452024441701319804458097636867590084918250793429589871464057710067365 : Int) = (50536519749167194355693279202536102962784758942801465474925749361638220084071421270331400256851610647 : Int) * 3 * 50417864728675031361912436518278150674813900439934819365878955863361639416931143196623821352570022455 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G022082P00LogY ^ 2) * q11EdgeS003G022082P00LogH2)) = N3.frac (50536519749167194355693279202536102962784758942801465474925749361638220084071421270331400256851610647) (151253594186025094085737309554834452024441701319804458097636867590084918250793429589871464057710067365) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (151253594186025094085737309554834452024441701319804458097636867590084918250793429589871464057710067365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (151253594186025094085737309554834452024441701319804458097636867590084918250793429589871464057710067365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50536519749167194355693279202536102962784758942801465474925749361638220084071421270331400256851610647 : Int) * 151253594186025094085737309554834452024441701319804458097636867590084918250793429589871464057710067365 = (50536519749167194355693279202536102962784758942801465474925749361638220084071421270331400256851610647 : Int) * 151253594186025094085737309554834452024441701319804458097636867590084918250793429589871464057710067365 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G022082P00LogY ^ 2) * q11EdgeS003G022082P00LogH2)) = q11EdgeS003G022082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P00LogY ^ 2) 1 4 q11EdgeS003G022082P00LogH2 q11EdgeS003G022082P00LogH1 q11EdgeS003G022082P00LogH2_exact hBridge32
theorem q11EdgeS003G022082P00LogH0_exact : hsum (q11EdgeS003G022082P00LogY ^ 2) 0 6 = q11EdgeS003G022082P00LogH0 := by
  have hBridge1 : q11EdgeS003G022082P00LogY = N3.frac (146705111871) (2345728367423) := rfl
  have hInt2 : (2345728367423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2345728367423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5502441573732972887660929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (146705111871 : Int) * (146705111871 : Int) * (5502441573732972887660929 : Int) = (21522389849082625120641 : Int) * 2345728367423 * 2345728367423 := rfl
  have hBridge6 : (q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogY) = N3.frac (21522389849082625120641) (5502441573732972887660929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P00LogY ^ 2) = (q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogY) := pow_two q11EdgeS003G022082P00LogY
  have hBridge8 : (q11EdgeS003G022082P00LogY ^ 2) = N3.frac (21522389849082625120641) (5502441573732972887660929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P00LogH0 = N3.frac (277783910501792598884756115938698399052631852264516382236401812470288352726325296315286264914438683335871923547902111134515604) (277421354941906785672740837823312030889657998943708742129601535474690680061542173191815789539739036481502401566228929956160695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P00LogH1 = N3.frac (50536519749167194355693279202536102962784758942801465474925749361638220084071421270331400256851610647) (151253594186025094085737309554834452024441701319804458097636867590084918250793429589871464057710067365) := rfl
  have hInt19 : (5502441573732972887660929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (151253594186025094085737309554834452024441701319804458097636867590084918250793429589871464057710067365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (277421354941906785672740837823312030889657998943708742129601535474690680061542173191815789539739036481502401566228929956160695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21522389849082625120641 : Int) * (50536519749167194355693279202536102962784758942801465474925749361638220084071421270331400256851610647 : Int) * (277421354941906785672740837823312030889657998943708742129601535474690680061542173191815789539739036481502401566228929956160695 : Int) = (362555559885813212015278115386368162973853320807640106800276995597672664783123123470475374699646854369521981673181178354909 : Int) * 5502441573732972887660929 * 151253594186025094085737309554834452024441701319804458097636867590084918250793429589871464057710067365 := rfl
  have hBridge23 : ((q11EdgeS003G022082P00LogY ^ 2) * q11EdgeS003G022082P00LogH1) = N3.frac (362555559885813212015278115386368162973853320807640106800276995597672664783123123470475374699646854369521981673181178354909) (277421354941906785672740837823312030889657998943708742129601535474690680061542173191815789539739036481502401566228929956160695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (277421354941906785672740837823312030889657998943708742129601535474690680061542173191815789539739036481502401566228929956160695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (277421354941906785672740837823312030889657998943708742129601535474690680061542173191815789539739036481502401566228929956160695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 277421354941906785672740837823312030889657998943708742129601535474690680061542173191815789539739036481502401566228929956160695 + (362555559885813212015278115386368162973853320807640106800276995597672664783123123470475374699646854369521981673181178354909 : Int) * 1) * (277421354941906785672740837823312030889657998943708742129601535474690680061542173191815789539739036481502401566228929956160695 : Int) = (277783910501792598884756115938698399052631852264516382236401812470288352726325296315286264914438683335871923547902111134515604 : Int) * 1 * 277421354941906785672740837823312030889657998943708742129601535474690680061542173191815789539739036481502401566228929956160695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G022082P00LogY ^ 2) * q11EdgeS003G022082P00LogH1)) = N3.frac (277783910501792598884756115938698399052631852264516382236401812470288352726325296315286264914438683335871923547902111134515604) (277421354941906785672740837823312030889657998943708742129601535474690680061542173191815789539739036481502401566228929956160695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (277421354941906785672740837823312030889657998943708742129601535474690680061542173191815789539739036481502401566228929956160695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (277421354941906785672740837823312030889657998943708742129601535474690680061542173191815789539739036481502401566228929956160695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (277783910501792598884756115938698399052631852264516382236401812470288352726325296315286264914438683335871923547902111134515604 : Int) * 277421354941906785672740837823312030889657998943708742129601535474690680061542173191815789539739036481502401566228929956160695 = (277783910501792598884756115938698399052631852264516382236401812470288352726325296315286264914438683335871923547902111134515604 : Int) * 277421354941906785672740837823312030889657998943708742129601535474690680061542173191815789539739036481502401566228929956160695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G022082P00LogY ^ 2) * q11EdgeS003G022082P00LogH1)) = q11EdgeS003G022082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P00LogY ^ 2) 0 5 q11EdgeS003G022082P00LogH1 q11EdgeS003G022082P00LogH0 q11EdgeS003G022082P00LogH1_exact hBridge32
theorem q11EdgeS003G022082P00LogP0_exact : (q11EdgeS003G022082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G022082P00LogP0 := by
  have hBridge1 : q11EdgeS003G022082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G022082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G022082P00LogP1_exact : (q11EdgeS003G022082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G022082P00LogP1 := by
  have hBridge1 : q11EdgeS003G022082P00LogP1 = N3.frac (21522389849082625120641) (5502441573732972887660929) := rfl
  have hBridge2 : q11EdgeS003G022082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G022082P00LogY = N3.frac (146705111871) (2345728367423) := rfl
  have hInt4 : (2345728367423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2345728367423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5502441573732972887660929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (146705111871 : Int) * (146705111871 : Int) * (5502441573732972887660929 : Int) = (21522389849082625120641 : Int) * 2345728367423 * 2345728367423 := rfl
  have hBridge8 : (q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogY) = N3.frac (21522389849082625120641) (5502441573732972887660929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P00LogY ^ 2) = (q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogY) := pow_two q11EdgeS003G022082P00LogY
  have hBridge10 : (q11EdgeS003G022082P00LogY ^ 2) = N3.frac (21522389849082625120641) (5502441573732972887660929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5502441573732972887660929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5502441573732972887660929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (21522389849082625120641 : Int) * (5502441573732972887660929 : Int) = (21522389849082625120641 : Int) * 1 * 5502441573732972887660929 := rfl
  have hBridge15 : (q11EdgeS003G022082P00LogP0 * (q11EdgeS003G022082P00LogY ^ 2)) = N3.frac (21522389849082625120641) (5502441573732972887660929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5502441573732972887660929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5502441573732972887660929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21522389849082625120641 : Int) * 5502441573732972887660929 = (21522389849082625120641 : Int) * 5502441573732972887660929 := rfl
  have hBridge19 : (q11EdgeS003G022082P00LogP0 * (q11EdgeS003G022082P00LogY ^ 2)) = q11EdgeS003G022082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P00LogY ^ 2) 0 q11EdgeS003G022082P00LogP0 q11EdgeS003G022082P00LogP1 q11EdgeS003G022082P00LogP0_exact hBridge19
theorem q11EdgeS003G022082P00LogP2_exact : (q11EdgeS003G022082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G022082P00LogP2 := by
  have hBridge1 : q11EdgeS003G022082P00LogP2 = N3.frac (463213264815894822916519344456978939804250881) (30276863272344995307431958168848634843900873143041) := rfl
  have hBridge2 : q11EdgeS003G022082P00LogP1 = N3.frac (21522389849082625120641) (5502441573732972887660929) := rfl
  have hBridge3 : q11EdgeS003G022082P00LogY = N3.frac (146705111871) (2345728367423) := rfl
  have hInt4 : (2345728367423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2345728367423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5502441573732972887660929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (146705111871 : Int) * (146705111871 : Int) * (5502441573732972887660929 : Int) = (21522389849082625120641 : Int) * 2345728367423 * 2345728367423 := rfl
  have hBridge8 : (q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogY) = N3.frac (21522389849082625120641) (5502441573732972887660929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P00LogY ^ 2) = (q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogY) := pow_two q11EdgeS003G022082P00LogY
  have hBridge10 : (q11EdgeS003G022082P00LogY ^ 2) = N3.frac (21522389849082625120641) (5502441573732972887660929) := hBridge9.trans hBridge8
  have hInt11 : (5502441573732972887660929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5502441573732972887660929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30276863272344995307431958168848634843900873143041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21522389849082625120641 : Int) * (21522389849082625120641 : Int) * (30276863272344995307431958168848634843900873143041 : Int) = (463213264815894822916519344456978939804250881 : Int) * 5502441573732972887660929 * 5502441573732972887660929 := rfl
  have hBridge15 : (q11EdgeS003G022082P00LogP1 * (q11EdgeS003G022082P00LogY ^ 2)) = N3.frac (463213264815894822916519344456978939804250881) (30276863272344995307431958168848634843900873143041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30276863272344995307431958168848634843900873143041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30276863272344995307431958168848634843900873143041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (463213264815894822916519344456978939804250881 : Int) * 30276863272344995307431958168848634843900873143041 = (463213264815894822916519344456978939804250881 : Int) * 30276863272344995307431958168848634843900873143041 := rfl
  have hBridge19 : (q11EdgeS003G022082P00LogP1 * (q11EdgeS003G022082P00LogY ^ 2)) = q11EdgeS003G022082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P00LogY ^ 2) 1 q11EdgeS003G022082P00LogP1 q11EdgeS003G022082P00LogP2 q11EdgeS003G022082P00LogP1_exact hBridge19
theorem q11EdgeS003G022082P00LogP3_exact : (q11EdgeS003G022082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G022082P00LogP3 := by
  have hBridge1 : q11EdgeS003G022082P00LogP3 = N3.frac (9969456468634036642478073303950862693557359327819429474967255534721) (166596671191980043280149357933287242248006443901389750751713085914923945089) := rfl
  have hBridge2 : q11EdgeS003G022082P00LogP2 = N3.frac (463213264815894822916519344456978939804250881) (30276863272344995307431958168848634843900873143041) := rfl
  have hBridge3 : q11EdgeS003G022082P00LogY = N3.frac (146705111871) (2345728367423) := rfl
  have hInt4 : (2345728367423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2345728367423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5502441573732972887660929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (146705111871 : Int) * (146705111871 : Int) * (5502441573732972887660929 : Int) = (21522389849082625120641 : Int) * 2345728367423 * 2345728367423 := rfl
  have hBridge8 : (q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogY) = N3.frac (21522389849082625120641) (5502441573732972887660929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P00LogY ^ 2) = (q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogY) := pow_two q11EdgeS003G022082P00LogY
  have hBridge10 : (q11EdgeS003G022082P00LogY ^ 2) = N3.frac (21522389849082625120641) (5502441573732972887660929) := hBridge9.trans hBridge8
  have hInt11 : (30276863272344995307431958168848634843900873143041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5502441573732972887660929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (166596671191980043280149357933287242248006443901389750751713085914923945089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (463213264815894822916519344456978939804250881 : Int) * (21522389849082625120641 : Int) * (166596671191980043280149357933287242248006443901389750751713085914923945089 : Int) = (9969456468634036642478073303950862693557359327819429474967255534721 : Int) * 30276863272344995307431958168848634843900873143041 * 5502441573732972887660929 := rfl
  have hBridge15 : (q11EdgeS003G022082P00LogP2 * (q11EdgeS003G022082P00LogY ^ 2)) = N3.frac (9969456468634036642478073303950862693557359327819429474967255534721) (166596671191980043280149357933287242248006443901389750751713085914923945089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (166596671191980043280149357933287242248006443901389750751713085914923945089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (166596671191980043280149357933287242248006443901389750751713085914923945089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9969456468634036642478073303950862693557359327819429474967255534721 : Int) * 166596671191980043280149357933287242248006443901389750751713085914923945089 = (9969456468634036642478073303950862693557359327819429474967255534721 : Int) * 166596671191980043280149357933287242248006443901389750751713085914923945089 := rfl
  have hBridge19 : (q11EdgeS003G022082P00LogP2 * (q11EdgeS003G022082P00LogY ^ 2)) = q11EdgeS003G022082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P00LogY ^ 2) 2 q11EdgeS003G022082P00LogP2 q11EdgeS003G022082P00LogP3 q11EdgeS003G022082P00LogP2_exact hBridge19
theorem q11EdgeS003G022082P00LogP4_exact : (q11EdgeS003G022082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G022082P00LogP4 := by
  have hBridge1 : q11EdgeS003G022082P00LogP4 = N3.frac (214566528701400304673410212192093504222547889588297555264921127155701278225209997589276161) (916688449612273297489317027605057284996616371635178533925071924788393443944202603574978570046727681) := rfl
  have hBridge2 : q11EdgeS003G022082P00LogP3 = N3.frac (9969456468634036642478073303950862693557359327819429474967255534721) (166596671191980043280149357933287242248006443901389750751713085914923945089) := rfl
  have hBridge3 : q11EdgeS003G022082P00LogY = N3.frac (146705111871) (2345728367423) := rfl
  have hInt4 : (2345728367423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2345728367423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5502441573732972887660929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (146705111871 : Int) * (146705111871 : Int) * (5502441573732972887660929 : Int) = (21522389849082625120641 : Int) * 2345728367423 * 2345728367423 := rfl
  have hBridge8 : (q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogY) = N3.frac (21522389849082625120641) (5502441573732972887660929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P00LogY ^ 2) = (q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogY) := pow_two q11EdgeS003G022082P00LogY
  have hBridge10 : (q11EdgeS003G022082P00LogY ^ 2) = N3.frac (21522389849082625120641) (5502441573732972887660929) := hBridge9.trans hBridge8
  have hInt11 : (166596671191980043280149357933287242248006443901389750751713085914923945089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5502441573732972887660929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (916688449612273297489317027605057284996616371635178533925071924788393443944202603574978570046727681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9969456468634036642478073303950862693557359327819429474967255534721 : Int) * (21522389849082625120641 : Int) * (916688449612273297489317027605057284996616371635178533925071924788393443944202603574978570046727681 : Int) = (214566528701400304673410212192093504222547889588297555264921127155701278225209997589276161 : Int) * 166596671191980043280149357933287242248006443901389750751713085914923945089 * 5502441573732972887660929 := rfl
  have hBridge15 : (q11EdgeS003G022082P00LogP3 * (q11EdgeS003G022082P00LogY ^ 2)) = N3.frac (214566528701400304673410212192093504222547889588297555264921127155701278225209997589276161) (916688449612273297489317027605057284996616371635178533925071924788393443944202603574978570046727681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (916688449612273297489317027605057284996616371635178533925071924788393443944202603574978570046727681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (916688449612273297489317027605057284996616371635178533925071924788393443944202603574978570046727681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (214566528701400304673410212192093504222547889588297555264921127155701278225209997589276161 : Int) * 916688449612273297489317027605057284996616371635178533925071924788393443944202603574978570046727681 = (214566528701400304673410212192093504222547889588297555264921127155701278225209997589276161 : Int) * 916688449612273297489317027605057284996616371635178533925071924788393443944202603574978570046727681 := rfl
  have hBridge19 : (q11EdgeS003G022082P00LogP3 * (q11EdgeS003G022082P00LogY ^ 2)) = q11EdgeS003G022082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P00LogY ^ 2) 3 q11EdgeS003G022082P00LogP3 q11EdgeS003G022082P00LogP4 q11EdgeS003G022082P00LogP3_exact hBridge19
theorem q11EdgeS003G022082P00LogP5_exact : (q11EdgeS003G022082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G022082P00LogP5 := by
  have hBridge1 : q11EdgeS003G022082P00LogP5 = N3.frac (4617984479275913654707985000335323948225456470644288554914888006207072905797173907313067601182462950970490339201) (5044024635307396103140742505878400561630145435340158947810937008630739637482584967123923446177073390572770937567798726475649) := rfl
  have hBridge2 : q11EdgeS003G022082P00LogP4 = N3.frac (214566528701400304673410212192093504222547889588297555264921127155701278225209997589276161) (916688449612273297489317027605057284996616371635178533925071924788393443944202603574978570046727681) := rfl
  have hBridge3 : q11EdgeS003G022082P00LogY = N3.frac (146705111871) (2345728367423) := rfl
  have hInt4 : (2345728367423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2345728367423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5502441573732972887660929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (146705111871 : Int) * (146705111871 : Int) * (5502441573732972887660929 : Int) = (21522389849082625120641 : Int) * 2345728367423 * 2345728367423 := rfl
  have hBridge8 : (q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogY) = N3.frac (21522389849082625120641) (5502441573732972887660929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P00LogY ^ 2) = (q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogY) := pow_two q11EdgeS003G022082P00LogY
  have hBridge10 : (q11EdgeS003G022082P00LogY ^ 2) = N3.frac (21522389849082625120641) (5502441573732972887660929) := hBridge9.trans hBridge8
  have hInt11 : (916688449612273297489317027605057284996616371635178533925071924788393443944202603574978570046727681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5502441573732972887660929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5044024635307396103140742505878400561630145435340158947810937008630739637482584967123923446177073390572770937567798726475649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (214566528701400304673410212192093504222547889588297555264921127155701278225209997589276161 : Int) * (21522389849082625120641 : Int) * (5044024635307396103140742505878400561630145435340158947810937008630739637482584967123923446177073390572770937567798726475649 : Int) = (4617984479275913654707985000335323948225456470644288554914888006207072905797173907313067601182462950970490339201 : Int) * 916688449612273297489317027605057284996616371635178533925071924788393443944202603574978570046727681 * 5502441573732972887660929 := rfl
  have hBridge15 : (q11EdgeS003G022082P00LogP4 * (q11EdgeS003G022082P00LogY ^ 2)) = N3.frac (4617984479275913654707985000335323948225456470644288554914888006207072905797173907313067601182462950970490339201) (5044024635307396103140742505878400561630145435340158947810937008630739637482584967123923446177073390572770937567798726475649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5044024635307396103140742505878400561630145435340158947810937008630739637482584967123923446177073390572770937567798726475649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5044024635307396103140742505878400561630145435340158947810937008630739637482584967123923446177073390572770937567798726475649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4617984479275913654707985000335323948225456470644288554914888006207072905797173907313067601182462950970490339201 : Int) * 5044024635307396103140742505878400561630145435340158947810937008630739637482584967123923446177073390572770937567798726475649 = (4617984479275913654707985000335323948225456470644288554914888006207072905797173907313067601182462950970490339201 : Int) * 5044024635307396103140742505878400561630145435340158947810937008630739637482584967123923446177073390572770937567798726475649 := rfl
  have hBridge19 : (q11EdgeS003G022082P00LogP4 * (q11EdgeS003G022082P00LogY ^ 2)) = q11EdgeS003G022082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P00LogY ^ 2) 4 q11EdgeS003G022082P00LogP4 q11EdgeS003G022082P00LogP5 q11EdgeS003G022082P00LogP4_exact hBridge19
theorem q11EdgeS003G022082P00LogP6_exact : (q11EdgeS003G022082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G022082P00LogP6 := by
  have hBridge1 : q11EdgeS003G022082P00LogP6 = N3.frac (99390062279989036437006065360506984217692890473861947262881343100610413074731892311311406927108820575489355450549618802956407636547841) (27754450852248713254673943846794209933970274427720048521631635663823842329632076521815764446551506198607327284336612655312703943531404427219487217921) := rfl
  have hBridge2 : q11EdgeS003G022082P00LogP5 = N3.frac (4617984479275913654707985000335323948225456470644288554914888006207072905797173907313067601182462950970490339201) (5044024635307396103140742505878400561630145435340158947810937008630739637482584967123923446177073390572770937567798726475649) := rfl
  have hBridge3 : q11EdgeS003G022082P00LogY = N3.frac (146705111871) (2345728367423) := rfl
  have hInt4 : (2345728367423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2345728367423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5502441573732972887660929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (146705111871 : Int) * (146705111871 : Int) * (5502441573732972887660929 : Int) = (21522389849082625120641 : Int) * 2345728367423 * 2345728367423 := rfl
  have hBridge8 : (q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogY) = N3.frac (21522389849082625120641) (5502441573732972887660929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P00LogY ^ 2) = (q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogY) := pow_two q11EdgeS003G022082P00LogY
  have hBridge10 : (q11EdgeS003G022082P00LogY ^ 2) = N3.frac (21522389849082625120641) (5502441573732972887660929) := hBridge9.trans hBridge8
  have hInt11 : (5044024635307396103140742505878400561630145435340158947810937008630739637482584967123923446177073390572770937567798726475649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5502441573732972887660929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27754450852248713254673943846794209933970274427720048521631635663823842329632076521815764446551506198607327284336612655312703943531404427219487217921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4617984479275913654707985000335323948225456470644288554914888006207072905797173907313067601182462950970490339201 : Int) * (21522389849082625120641 : Int) * (27754450852248713254673943846794209933970274427720048521631635663823842329632076521815764446551506198607327284336612655312703943531404427219487217921 : Int) = (99390062279989036437006065360506984217692890473861947262881343100610413074731892311311406927108820575489355450549618802956407636547841 : Int) * 5044024635307396103140742505878400561630145435340158947810937008630739637482584967123923446177073390572770937567798726475649 * 5502441573732972887660929 := rfl
  have hBridge15 : (q11EdgeS003G022082P00LogP5 * (q11EdgeS003G022082P00LogY ^ 2)) = N3.frac (99390062279989036437006065360506984217692890473861947262881343100610413074731892311311406927108820575489355450549618802956407636547841) (27754450852248713254673943846794209933970274427720048521631635663823842329632076521815764446551506198607327284336612655312703943531404427219487217921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27754450852248713254673943846794209933970274427720048521631635663823842329632076521815764446551506198607327284336612655312703943531404427219487217921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27754450852248713254673943846794209933970274427720048521631635663823842329632076521815764446551506198607327284336612655312703943531404427219487217921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (99390062279989036437006065360506984217692890473861947262881343100610413074731892311311406927108820575489355450549618802956407636547841 : Int) * 27754450852248713254673943846794209933970274427720048521631635663823842329632076521815764446551506198607327284336612655312703943531404427219487217921 = (99390062279989036437006065360506984217692890473861947262881343100610413074731892311311406927108820575489355450549618802956407636547841 : Int) * 27754450852248713254673943846794209933970274427720048521631635663823842329632076521815764446551506198607327284336612655312703943531404427219487217921 := rfl
  have hBridge19 : (q11EdgeS003G022082P00LogP5 * (q11EdgeS003G022082P00LogY ^ 2)) = q11EdgeS003G022082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P00LogY ^ 2) 5 q11EdgeS003G022082P00LogP5 q11EdgeS003G022082P00LogP6 q11EdgeS003G022082P00LogP5_exact hBridge19
def q11EdgeS003G022082P00LogPositive : QI := ⟨((207744559327 : Rat) / 137438953472), ((830978237309 : Rat) / 549755813888)⟩
theorem q11EdgeS003G022082P00LogPositive_exact : logPos q11EdgeS003G022082P00LogArgument q11EdgeS003G022082P00LogK = q11EdgeS003G022082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G022082P00LogArgument q11EdgeS003G022082P00LogK q11EdgeS003G022082P00LogDown q11EdgeS003G022082P00LogUp q11EdgeS003G022082P00LogY q11EdgeS003G022082P00LogH0 q11EdgeS003G022082P00LogP6 q11EdgeS003G022082P00LogPositive
    q11EdgeS003G022082P00LogDown_exact q11EdgeS003G022082P00LogUp_exact q11EdgeS003G022082P00LogY_exact q11EdgeS003G022082P00LogH0_exact q11EdgeS003G022082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P00LogDown = N3.frac (1246216739647) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G022082P00LogUp = N3.frac (19472136557) (17179869184) := rfl
  have hBridge6 : q11EdgeS003G022082P00LogY = N3.frac (146705111871) (2345728367423) := rfl
  have hBridge7 : q11EdgeS003G022082P00LogH0 = N3.frac (277783910501792598884756115938698399052631852264516382236401812470288352726325296315286264914438683335871923547902111134515604) (277421354941906785672740837823312030889657998943708742129601535474690680061542173191815789539739036481502401566228929956160695) := rfl
  have hBridge8 : q11EdgeS003G022082P00LogP6 = N3.frac (99390062279989036437006065360506984217692890473861947262881343100610413074731892311311406927108820575489355450549618802956407636547841) (27754450852248713254673943846794209933970274427720048521631635663823842329632076521815764446551506198607327284336612655312703943531404427219487217921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1246216739647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1246216739646 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G022082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2345728367423 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2345728367422 rfl
  have hInt15 : (0 : Int) * 2345728367423 ≤ (146705111871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146705111871 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G022082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2345728367423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (277421354941906785672740837823312030889657998943708742129601535474690680061542173191815789539739036481502401566228929956160695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (650755142016155617362763932261058939149512004117038966152483110090560188276674939088901569022005810627217666564203946076737046043391038985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (146705111871 : Int) * (277783910501792598884756115938698399052631852264516382236401812470288352726325296315286264914438683335871923547902111134515604 : Int) * (650755142016155617362763932261058939149512004117038966152483110090560188276674939088901569022005810627217666564203946076737046043391038985 : Int) = (40752319666129334965427975825338194811144956303443820539703525066960815650343860442671295581662469281959034011422938441346186414215135084 : Int) * 2345728367423 * 277421354941906785672740837823312030889657998943708742129601535474690680061542173191815789539739036481502401566228929956160695 := rfl
  have hBridge21 : (q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogH0) = N3.frac (40752319666129334965427975825338194811144956303443820539703525066960815650343860442671295581662469281959034011422938441346186414215135084) (650755142016155617362763932261058939149512004117038966152483110090560188276674939088901569022005810627217666564203946076737046043391038985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (650755142016155617362763932261058939149512004117038966152483110090560188276674939088901569022005810627217666564203946076737046043391038985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (650755142016155617362763932261058939149512004117038966152483110090560188276674939088901569022005810627217666564203946076737046043391038985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (40752319666129334965427975825338194811144956303443820539703525066960815650343860442671295581662469281959034011422938441346186414215135084 : Int) * (650755142016155617362763932261058939149512004117038966152483110090560188276674939088901569022005810627217666564203946076737046043391038985 : Int) = (81504639332258669930855951650676389622289912606887641079407050133921631300687720885342591163324938563918068022845876882692372828430270168 : Int) * 1 * 650755142016155617362763932261058939149512004117038966152483110090560188276674939088901569022005810627217666564203946076737046043391038985 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogH0)) = N3.frac (81504639332258669930855951650676389622289912606887641079407050133921631300687720885342591163324938563918068022845876882692372828430270168) (650755142016155617362763932261058939149512004117038966152483110090560188276674939088901569022005810627217666564203946076737046043391038985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2345728367423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (27754450852248713254673943846794209933970274427720048521631635663823842329632076521815764446551506198607327284336612655312703943531404427219487217921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (65104402686367265131238771123917358500661220461947035034733321425890644529350811875772301378793991777540830626932366523532590049011655288391922174985043558187583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (146705111871 : Int) * (99390062279989036437006065360506984217692890473861947262881343100610413074731892311311406927108820575489355450549618802956407636547841 : Int) * (65104402686367265131238771123917358500661220461947035034733321425890644529350811875772301378793991777540830626932366523532590049011655288391922174985043558187583 : Int) = (14581030205651448915144470063018715064933466914489267174610909685373784658516063344862464711959903865118032491942565434924124887856029722148520511 : Int) * 2345728367423 * 27754450852248713254673943846794209933970274427720048521631635663823842329632076521815764446551506198607327284336612655312703943531404427219487217921 := rfl
  have hBridge31 : (q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogP6) = N3.frac (14581030205651448915144470063018715064933466914489267174610909685373784658516063344862464711959903865118032491942565434924124887856029722148520511) (65104402686367265131238771123917358500661220461947035034733321425890644529350811875772301378793991777540830626932366523532590049011655288391922174985043558187583) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2345728367423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2345728367423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5502441573732972887660929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (146705111871 : Int) * (146705111871 : Int) * (5502441573732972887660929 : Int) = (21522389849082625120641 : Int) * 2345728367423 * 2345728367423 := rfl
  have hBridge36 : (q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogY) = N3.frac (21522389849082625120641) (5502441573732972887660929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G022082P00LogY ^ 2) = (q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogY) := pow_two q11EdgeS003G022082P00LogY
  have hBridge38 : (q11EdgeS003G022082P00LogY ^ 2) = N3.frac (21522389849082625120641) (5502441573732972887660929) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5502441573732972887660929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5502441573732972887660929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5502441573732972887660929 - (21522389849082625120641 : Int) * 1) * (5502441573732972887660929 : Int) = (5480919183883890262540288 : Int) * 1 * 5502441573732972887660929 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G022082P00LogY ^ 2)) = N3.frac (5480919183883890262540288) (5502441573732972887660929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (65104402686367265131238771123917358500661220461947035034733321425890644529350811875772301378793991777540830626932366523532590049011655288391922174985043558187583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5502441573732972887660929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (64849751670680595498961507222969460923677467018356746933636337696653934185724223058817550462822938095085796749687607131252849273778505405336262240083554940747776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5480919183883890262540288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (14581030205651448915144470063018715064933466914489267174610909685373784658516063344862464711959903865118032491942565434924124887856029722148520511 : Int) * 5502441573732972887660929 * (64849751670680595498961507222969460923677467018356746933636337696653934185724223058817550462822938095085796749687607131252849273778505405336262240083554940747776 : Int) = (14581030205651448915144470063018715064933466914489267174610909685373784658516063344862464711959903865118032491942565434924124887856029722148520511 : Int) * 65104402686367265131238771123917358500661220461947035034733321425890644529350811875772301378793991777540830626932366523532590049011655288391922174985043558187583 * (5480919183883890262540288 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogP6) / ((1 : Rat) - (q11EdgeS003G022082P00LogY ^ 2))) = N3.frac (14581030205651448915144470063018715064933466914489267174610909685373784658516063344862464711959903865118032491942565434924124887856029722148520511) (64849751670680595498961507222969460923677467018356746933636337696653934185724223058817550462822938095085796749687607131252849273778505405336262240083554940747776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (64849751670680595498961507222969460923677467018356746933636337696653934185724223058817550462822938095085796749687607131252849273778505405336262240083554940747776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (32424875835340297749480753611484730461838733509178373466818168848326967092862111529408775231411469047542898374843803565626424636889252702668131120041777470373888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (14581030205651448915144470063018715064933466914489267174610909685373784658516063344862464711959903865118032491942565434924124887856029722148520511 : Int) * (32424875835340297749480753611484730461838733509178373466818168848326967092862111529408775231411469047542898374843803565626424636889252702668131120041777470373888 : Int) = (14581030205651448915144470063018715064933466914489267174610909685373784658516063344862464711959903865118032491942565434924124887856029722148520511 : Int) * 1 * 64849751670680595498961507222969460923677467018356746933636337696653934185724223058817550462822938095085796749687607131252849273778505405336262240083554940747776 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogP6) / ((1 : Rat) - (q11EdgeS003G022082P00LogY ^ 2)))) = N3.frac (14581030205651448915144470063018715064933466914489267174610909685373784658516063344862464711959903865118032491942565434924124887856029722148520511) (32424875835340297749480753611484730461838733509178373466818168848326967092862111529408775231411469047542898374843803565626424636889252702668131120041777470373888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G022082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G022082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G022082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G022082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((19472136557 : Int) * 1099511627776 - (1246216739647 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G022082P00LogUp - q11EdgeS003G022082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1246216739647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1246216739647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1246216739647 : Int) = (1 : Int) * 1099511627776 * (1246216739647 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G022082P00LogUp - q11EdgeS003G022082P00LogDown) / q11EdgeS003G022082P00LogDown) = N3.frac (1) (1246216739647) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (650755142016155617362763932261058939149512004117038966152483110090560188276674939088901569022005810627217666564203946076737046043391038985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (32424875835340297749480753611484730461838733509178373466818168848326967092862111529408775231411469047542898374843803565626424636889252702668131120041777470373888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (162124379176701488747403768057423652309193667545891867334090844241634835464310557647043876157057345237714491874219017828132123184446263513340655600208887351869440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((81504639332258669930855951650676389622289912606887641079407050133921631300687720885342591163324938563918068022845876882692372828430270168 : Int) * 32424875835340297749480753611484730461838733509178373466818168848326967092862111529408775231411469047542898374843803565626424636889252702668131120041777470373888 - (14581030205651448915144470063018715064933466914489267174610909685373784658516063344862464711959903865118032491942565434924124887856029722148520511 : Int) * 650755142016155617362763932261058939149512004117038966152483110090560188276674939088901569022005810627217666564203946076737046043391038985) * (162124379176701488747403768057423652309193667545891867334090844241634835464310557647043876157057345237714491874219017828132123184446263513340655600208887351869440 : Int) = (20305470058714200358473302124774328825575543692805792014849414813902443226616226429877274336033650416862128986824347053331817385469256895538417175408263703966917 : Int) * 650755142016155617362763932261058939149512004117038966152483110090560188276674939088901569022005810627217666564203946076737046043391038985 * 32424875835340297749480753611484730461838733509178373466818168848326967092862111529408775231411469047542898374843803565626424636889252702668131120041777470373888 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogP6) / ((1 : Rat) - (q11EdgeS003G022082P00LogY ^ 2))))) = N3.frac (20305470058714200358473302124774328825575543692805792014849414813902443226616226429877274336033650416862128986824347053331817385469256895538417175408263703966917) (162124379176701488747403768057423652309193667545891867334090844241634835464310557647043876157057345237714491874219017828132123184446263513340655600208887351869440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G022082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (162124379176701488747403768057423652309193667545891867334090844241634835464310557647043876157057345237714491874219017828132123184446263513340655600208887351869440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (15461385648412846445789696508161893111152045015896975263032040046847804590636306538299930206018194698115777194425489218533718412823320723852220115681542144000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((20305470058714200358473302124774328825575543692805792014849414813902443226616226429877274336033650416862128986824347053331817385469256895538417175408263703966917 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 162124379176701488747403768057423652309193667545891867334090844241634835464310557647043876157057345237714491874219017828132123184446263513340655600208887351869440) * (15461385648412846445789696508161893111152045015896975263032040046847804590636306538299930206018194698115777194425489218533718412823320723852220115681542144000000000000000000000 : Int) = (23370512267249916928947153481840895411787345618404586632298535663313113993917071828881033959351379369426307344151426888851149507226077443552036052918850028658681457949644343221 : Int) * 162124379176701488747403768057423652309193667545891867334090844241634835464310557647043876157057345237714491874219017828132123184446263513340655600208887351869440 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogP6) / ((1 : Rat) - (q11EdgeS003G022082P00LogY ^ 2))))) + ((q11EdgeS003G022082P00LogK : Rat) * L2.lo)) = N3.frac (23370512267249916928947153481840895411787345618404586632298535663313113993917071828881033959351379369426307344151426888851149507226077443552036052918850028658681457949644343221) (15461385648412846445789696508161893111152045015896975263032040046847804590636306538299930206018194698115777194425489218533718412823320723852220115681542144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (650755142016155617362763932261058939149512004117038966152483110090560188276674939088901569022005810627217666564203946076737046043391038985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (32424875835340297749480753611484730461838733509178373466818168848326967092862111529408775231411469047542898374843803565626424636889252702668131120041777470373888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (162124379176701488747403768057423652309193667545891867334090844241634835464310557647043876157057345237714491874219017828132123184446263513340655600208887351869440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((81504639332258669930855951650676389622289912606887641079407050133921631300687720885342591163324938563918068022845876882692372828430270168 : Int) * 32424875835340297749480753611484730461838733509178373466818168848326967092862111529408775231411469047542898374843803565626424636889252702668131120041777470373888 + (14581030205651448915144470063018715064933466914489267174610909685373784658516063344862464711959903865118032491942565434924124887856029722148520511 : Int) * 650755142016155617362763932261058939149512004117038966152483110090560188276674939088901569022005810627217666564203946076737046043391038985) * (162124379176701488747403768057423652309193667545891867334090844241634835464310557647043876157057345237714491874219017828132123184446263513340655600208887351869440 : Int) = (20305470058714346168775358639263480270276173879956441349518559706574189335713080167723859496667099041509248585862998233656736811123606136787295735705485189172027 : Int) * 650755142016155617362763932261058939149512004117038966152483110090560188276674939088901569022005810627217666564203946076737046043391038985 * 32424875835340297749480753611484730461838733509178373466818168848326967092862111529408775231411469047542898374843803565626424636889252702668131120041777470373888 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogP6) / ((1 : Rat) - (q11EdgeS003G022082P00LogY ^ 2))))) = N3.frac (20305470058714346168775358639263480270276173879956441349518559706574189335713080167723859496667099041509248585862998233656736811123606136787295735705485189172027) (162124379176701488747403768057423652309193667545891867334090844241634835464310557647043876157057345237714491874219017828132123184446263513340655600208887351869440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (162124379176701488747403768057423652309193667545891867334090844241634835464310557647043876157057345237714491874219017828132123184446263513340655600208887351869440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1246216739647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (162124379176701488747403768057423652309193667545891867334090844241634835464310557647043876157057345237714491874219017828132123184446263513340655600208887351869440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((20305470058714346168775358639263480270276173879956441349518559706574189335713080167723859496667099041509248585862998233656736811123606136787295735705485189172027 : Int) * 1246216739647 + (1 : Int) * 162124379176701488747403768057423652309193667545891867334090844241634835464310557647043876157057345237714491874219017828132123184446263513340655600208887351869440) * (162124379176701488747403768057423652309193667545891867334090844241634835464310557647043876157057345237714491874219017828132123184446263513340655600208887351869440 : Int) = (20305470058844439413408410514415527321085406518931306018006337438809014221567629048339093659309001553242198772264318687491986318389874441969457688723901411871547 : Int) * 162124379176701488747403768057423652309193667545891867334090844241634835464310557647043876157057345237714491874219017828132123184446263513340655600208887351869440 * 1246216739647 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogP6) / ((1 : Rat) - (q11EdgeS003G022082P00LogY ^ 2))))) + ((q11EdgeS003G022082P00LogUp - q11EdgeS003G022082P00LogDown) / q11EdgeS003G022082P00LogDown)) = N3.frac (20305470058844439413408410514415527321085406518931306018006337438809014221567629048339093659309001553242198772264318687491986318389874441969457688723901411871547) (162124379176701488747403768057423652309193667545891867334090844241634835464310557647043876157057345237714491874219017828132123184446263513340655600208887351869440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G022082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (162124379176701488747403768057423652309193667545891867334090844241634835464310557647043876157057345237714491874219017828132123184446263513340655600208887351869440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (15461385648412846445789696508161893111152045015896975263032040046847804590636306538299930206018194698115777194425489218533718412823320723852220115681542144000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((20305470058844439413408410514415527321085406518931306018006337438809014221567629048339093659309001553242198772264318687491986318389874441969457688723901411871547 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 162124379176701488747403768057423652309193667545891867334090844241634835464310557647043876157057345237714491874219017828132123184446263513340655600208887351869440) * (15461385648412846445789696508161893111152045015896975263032040046847804590636306538299930206018194698115777194425489218533718412823320723852220115681542144000000000000000000000 : Int) = (23370512267262337493146539806532153029070658450496906245543098762220427791831537190184848751431683729975676921345076784007590043407437266978025657838715659278809260912941021259 : Int) * 162124379176701488747403768057423652309193667545891867334090844241634835464310557647043876157057345237714491874219017828132123184446263513340655600208887351869440 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogP6) / ((1 : Rat) - (q11EdgeS003G022082P00LogY ^ 2))))) + ((q11EdgeS003G022082P00LogUp - q11EdgeS003G022082P00LogDown) / q11EdgeS003G022082P00LogDown)) + ((q11EdgeS003G022082P00LogK : Rat) * L2.hi)) = N3.frac (23370512267262337493146539806532153029070658450496906245543098762220427791831537190184848751431683729975676921345076784007590043407437266978025657838715659278809260912941021259) (15461385648412846445789696508161893111152045015896975263032040046847804590636306538299930206018194698115777194425489218533718412823320723852220115681542144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (15461385648412846445789696508161893111152045015896975263032040046847804590636306538299930206018194698115777194425489218533718412823320723852220115681542144000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1661956474616 : Int) * 15461385648412846445789696508161893111152045015896975263032040046847804590636306538299930206018194698115777194425489218533718412823320723852220115681542144000000000000000000000 ≤ (23370512267249916928947153481840895411787345618404586632298535663313113993917071828881033959351379369426307344151426888851149507226077443552036052918850028658681457949644343221 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8300962777074093859283826056805229471257707016484336236881051666027150320436190067519900395624191388481542868367359157391646911606909480907391260060883040082347255192140906496 rfl
  have hInt114 : (23370512267249916928947153481840895411787345618404586632298535663313113993917071828881033959351379369426307344151426888851149507226077443552036052918850028658681457949644343221 : Int) * 1099511627776 < ((1661956474616 : Int)+1) * 15461385648412846445789696508161893111152045015896975263032040046847804590636306538299930206018194698115777194425489218533718412823320723852220115681542144000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7160422871338752586505870451356663639894337999412639026150988380820654270200116470780029810394003309634234326058130061142071501216411242944828855620659103917652744807859093503 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogP6) / ((1 : Rat) - (q11EdgeS003G022082P00LogY ^ 2))))) + ((q11EdgeS003G022082P00LogK : Rat) * L2.lo))) = N3.frac (1661956474616) 1099511627776 := root129_rdn_cert (1661956474616 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (15461385648412846445789696508161893111152045015896975263032040046847804590636306538299930206018194698115777194425489218533718412823320723852220115681542144000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1661956474618 : Int)-1) * 15461385648412846445789696508161893111152045015896975263032040046847804590636306538299930206018194698115777194425489218533718412823320723852220115681542144000000000000000000000 < (23370512267262337493146539806532153029070658450496906245543098762220427791831537190184848751431683729975676921345076784007590043407437266978025657838715659278809260912941021259 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6496131889424815495052852964377859335760571866767702635372492515737869153725247247862410966754138121168647868051542045775091103061356326151768706712809841411274107966910889983 rfl
  have hInt118 : (23370512267262337493146539806532153029070658450496906245543098762220427791831537190184848751431683729975676921345076784007590043407437266978025657838715659278809260912941021259 : Int) * 1099511627776 ≤ (1661956474618 : Int) * 15461385648412846445789696508161893111152045015896975263032040046847804590636306538299930206018194698115777194425489218533718412823320723852220115681542144000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8965253758988030950736843543784033775391473149129272627659547531109935436911059290437519239264056576947129326373947172758627309761964397700451408968732302588725892033089110016 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogP6) / ((1 : Rat) - (q11EdgeS003G022082P00LogY ^ 2))))) + ((q11EdgeS003G022082P00LogUp - q11EdgeS003G022082P00LogDown) / q11EdgeS003G022082P00LogDown)) + ((q11EdgeS003G022082P00LogK : Rat) * L2.hi))) = N3.frac (1661956474618) 1099511627776 := root129_rup_cert (1661956474618 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G022082P00LogPositive.lo = N3.frac (207744559327) (137438953472) := rfl
  have hBridge121 : q11EdgeS003G022082P00LogPositive.hi = N3.frac (830978237309) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1661956474616 : Int) * 137438953472 = (207744559327 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogP6) / ((1 : Rat) - (q11EdgeS003G022082P00LogY ^ 2))))) + ((q11EdgeS003G022082P00LogK : Rat) * L2.lo))) = q11EdgeS003G022082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1661956474618 : Int) * 549755813888 = (830978237309 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G022082P00LogY * q11EdgeS003G022082P00LogP6) / ((1 : Rat) - (q11EdgeS003G022082P00LogY ^ 2))))) + ((q11EdgeS003G022082P00LogUp - q11EdgeS003G022082P00LogDown) / q11EdgeS003G022082P00LogDown)) + ((q11EdgeS003G022082P00LogK : Rat) * L2.hi))) = q11EdgeS003G022082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G022082P00LogValue : QI := ⟨((207744559327 : Rat) / 137438953472), ((830978237309 : Rat) / 549755813888)⟩
theorem q11EdgeS003G022082P00LogValue_exact : logI q11EdgeS003G022082P00LogArgument = q11EdgeS003G022082P00LogValue := by
  refine q11LogI082_exact q11EdgeS003G022082P00LogArgument q11EdgeS003G022082P00LogK q11EdgeS003G022082P00LogPositive q11EdgeS003G022082P00LogValue q11EdgeS003G022082P00LogK_exact q11EdgeS003G022082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P00LogArgument = N3.frac (118067810770148879929130101793378709996541441) (26042205717066336838811277728069436025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26042205717066336838811277728069436025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26042205717066336838811277728069436024999999 rfl
  have hInt7 : (0 : Int) * 26042205717066336838811277728069436025000000 < (118067810770148879929130101793378709996541441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118067810770148879929130101793378709996541440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G022082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G022082P00LogPositive.lo = N3.frac (207744559327) (137438953472) := rfl
  have hBridge10 : q11EdgeS003G022082P00LogPositive.hi = N3.frac (830978237309) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G022082P00LogValue.lo = N3.frac (207744559327) (137438953472) := rfl
  have hBridge12 : q11EdgeS003G022082P00LogValue.hi = N3.frac (830978237309) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (207744559327 : Int) * 137438953472 = (207744559327 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS003G022082P00LogPositive.lo = q11EdgeS003G022082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (830978237309 : Int) * 549755813888 = (830978237309 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G022082P00LogPositive.hi = q11EdgeS003G022082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G022082P00AtanMagnitude : Rat := ((10740716790125920564479 : Rat) / 1644631753450000000000)
def q11EdgeS003G022082P00AtanReduced : Rat := ((1644631753450000000000 : Rat) / 10740716790125920564479)
def q11EdgeS003G022082P00AtanRatio : Rat := ((-4162189776325920564479 : Rat) / 44607498913953682257916)
def q11EdgeS003G022082P00AtanDown : Rat := ((-102592079079 : Rat) / 1099511627776)
def q11EdgeS003G022082P00AtanUp : Rat := ((-51296039539 : Rat) / 549755813888)
def q11EdgeS003G022082P00AtanIndex : Nat := 1
theorem q11EdgeS003G022082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G022082P00AtanArgument = q11EdgeS003G022082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G022082P00AtanArgument = N3.frac (10740716790125920564479) (1644631753450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1644631753450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1644631753449999999999 rfl
  have hInt5 : (0 : Int) * 1644631753450000000000 ≤ (10740716790125920564479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10740716790125920564479 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G022082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G022082P00AtanMagnitude = N3.frac (10740716790125920564479) (1644631753450000000000) := rfl
  have hInt8 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10740716790125920564479 : Int) * 1644631753450000000000 = (10740716790125920564479 : Int) * 1644631753450000000000 := rfl
  have hBridge11 : q11EdgeS003G022082P00AtanArgument = q11EdgeS003G022082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G022082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G022082P00AtanMagnitude = q11EdgeS003G022082P00AtanReduced := by
  have hBridge1 : q11EdgeS003G022082P00AtanMagnitude = N3.frac (10740716790125920564479) (1644631753450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1644631753450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1644631753449999999999 rfl
  have hInt5 : (1 : Int) * 1644631753450000000000 < (10740716790125920564479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9096085036675920564478 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G022082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10740716790125920564479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10740716790125920564479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1644631753450000000000 * (10740716790125920564479 : Int) = (1644631753450000000000 : Int) * 1 * (10740716790125920564479 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G022082P00AtanMagnitude) = N3.frac (1644631753450000000000) (10740716790125920564479) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G022082P00AtanReduced = N3.frac (1644631753450000000000) (10740716790125920564479) := rfl
  have hInt14 : (10740716790125920564479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10740716790125920564479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1644631753450000000000 : Int) * 10740716790125920564479 = (1644631753450000000000 : Int) * 10740716790125920564479 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G022082P00AtanMagnitude) = q11EdgeS003G022082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G022082P00AtanIndex_exact : atIdx q11EdgeS003G022082P00AtanReduced = q11EdgeS003G022082P00AtanIndex := by
  have hBridge1 : q11EdgeS003G022082P00AtanReduced = N3.frac (1644631753450000000000) (10740716790125920564479) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (10740716790125920564479 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10740716790125920564478 rfl
  have hInt12 : (1 : Int) * 10740716790125920564479 ≤ (1644631753450000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2416337237474079435521 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G022082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (10740716790125920564479 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10740716790125920564478 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1644631753450000000000 : Int) * 8 < (3 : Int) * 10740716790125920564479 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19065096342777761693436 rfl
  have hBridge25 : q11EdgeS003G022082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G022082P00AtanIndex]
theorem q11EdgeS003G022082P00AtanRatio_exact : (q11EdgeS003G022082P00AtanReduced - (q11EdgeS003G022082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G022082P00AtanReduced * ((q11EdgeS003G022082P00AtanIndex : Rat) / 4)) = q11EdgeS003G022082P00AtanRatio := by
  have hBridge1 : q11EdgeS003G022082P00AtanReduced = N3.frac (1644631753450000000000) (10740716790125920564479) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G022082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G022082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G022082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G022082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10740716790125920564479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42962867160503682257916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1644631753450000000000 : Int) * 4 - (1 : Int) * 10740716790125920564479) * (42962867160503682257916 : Int) = (-4162189776325920564479 : Int) * 10740716790125920564479 * 4 := rfl
  have hBridge16 : (q11EdgeS003G022082P00AtanReduced - ((q11EdgeS003G022082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-4162189776325920564479) (42962867160503682257916) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10740716790125920564479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10740716790125920564479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1644631753450000000000 : Int) * (1 : Int) * (10740716790125920564479 : Int) = (411157938362500000000 : Int) * 10740716790125920564479 * 4 := rfl
  have hBridge22 : (q11EdgeS003G022082P00AtanReduced * ((q11EdgeS003G022082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (411157938362500000000) (10740716790125920564479) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10740716790125920564479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10740716790125920564479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 10740716790125920564479 + (411157938362500000000 : Int) * 1) * (10740716790125920564479 : Int) = (11151874728488420564479 : Int) * 1 * 10740716790125920564479 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G022082P00AtanReduced * ((q11EdgeS003G022082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (11151874728488420564479) (10740716790125920564479) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (42962867160503682257916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10740716790125920564479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44607498913953682257916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11151874728488420564479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-4162189776325920564479 : Int) * 10740716790125920564479 * (44607498913953682257916 : Int) = (-4162189776325920564479 : Int) * 42962867160503682257916 * (11151874728488420564479 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G022082P00AtanReduced - ((q11EdgeS003G022082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G022082P00AtanReduced * ((q11EdgeS003G022082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-4162189776325920564479) (44607498913953682257916) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G022082P00AtanRatio = N3.frac (-4162189776325920564479) (44607498913953682257916) := rfl
  have hInt35 : (44607498913953682257916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (44607498913953682257916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-4162189776325920564479 : Int) * 44607498913953682257916 = (-4162189776325920564479 : Int) * 44607498913953682257916 := rfl
  have hBridge38 : ((q11EdgeS003G022082P00AtanReduced - ((q11EdgeS003G022082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G022082P00AtanReduced * ((q11EdgeS003G022082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G022082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G022082P00AtanDown_exact : rdn q11EdgeS003G022082P00AtanRatio = q11EdgeS003G022082P00AtanDown := by
  have hBridge1 : q11EdgeS003G022082P00AtanRatio = N3.frac (-4162189776325920564479) (44607498913953682257916) := rfl
  have hInt2 : 0 < (44607498913953682257916 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-102592079079 : Int) * 44607498913953682257916 ≤ (-4162189776325920564479 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16004518195379490370660 rfl
  have hInt4 : (-4162189776325920564479 : Int) * 1099511627776 < ((-102592079079 : Int)+1) * 44607498913953682257916 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28602980718574191887255 rfl
  have hBridge5 : (rdn q11EdgeS003G022082P00AtanRatio) = N3.frac (-102592079079) 1099511627776 := root129_rdn_cert (-102592079079 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G022082P00AtanDown = N3.frac (-102592079079) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-102592079079 : Int) * 1099511627776 = (-102592079079 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G022082P00AtanRatio) = q11EdgeS003G022082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G022082P00AtanUp_exact : rup q11EdgeS003G022082P00AtanRatio = q11EdgeS003G022082P00AtanUp := by
  have hBridge1 : q11EdgeS003G022082P00AtanRatio = N3.frac (-4162189776325920564479) (44607498913953682257916) := rfl
  have hInt2 : 0 < (44607498913953682257916 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-102592079078 : Int)-1) * 44607498913953682257916 < (-4162189776325920564479 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16004518195379490370659 rfl
  have hInt4 : (-4162189776325920564479 : Int) * 1099511627776 ≤ (-102592079078 : Int) * 44607498913953682257916 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28602980718574191887256 rfl
  have hBridge5 : (rup q11EdgeS003G022082P00AtanRatio) = N3.frac (-102592079078) 1099511627776 := root129_rup_cert (-102592079078 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G022082P00AtanUp = N3.frac (-51296039539) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-102592079078 : Int) * 549755813888 = (-51296039539 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G022082P00AtanRatio) = q11EdgeS003G022082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G022082P00AtanH0 : Rat := ((141613721237513061606804964020239141589318971584044441461739975181759624912056890952344515520207532287648551141095610284811 : Rat) / (55 * 2 ^ 400))
def q11EdgeS003G022082P00AtanH1 : Rat := ((116869399590528250645417954449130257065319003221914045369728882678337795879056608230117523807106127 : Rat) / (165 * 2 ^ 320))
def q11EdgeS003G022082P00AtanH2 : Rat := ((19315267788311367247555735486236887256736505515229349155906556861079663211 : Rat) / (55 * 2 ^ 240))
def q11EdgeS003G022082P00AtanH3 : Rat := ((15968431654832158884019595963114110661621685570855 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G022082P00AtanH4 : Rat := ((13203457803553154816373767 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G022082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G022082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G022082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G022082P00AtanP1 : Rat := ((10525134689751789488241 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G022082P00AtanP2 : Rat := ((110778460237416497964587000818727664677274081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G022082P00AtanP3 : Rat := ((1165958214722121640397985852240429223825169738930172742777883581521 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G022082P00AtanP4 : Rat := ((12271867252572868102586758479203523207354629819996740086259050846996948908453748794394561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G022082P00AtanP5 : Rat := ((129163055728083679368330745502935179046128238396542819028579335487679400465945470599548990098782386743623857201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G022082P00AtanP6 : Rat := ((1359458558477997112779831330482115505600907903508399017108145418671082325334395782426713545733858882089301195561441067563938252673441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G022082P00AtanH6_exact : hsum (-q11EdgeS003G022082P00AtanDown ^ 2) 6 0 = q11EdgeS003G022082P00AtanH6 := by
  have hBridge1 : q11EdgeS003G022082P00AtanDown = N3.frac (-102592079079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-102592079079 : Int) * (-102592079079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10525134689751789488241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G022082P00AtanDown * q11EdgeS003G022082P00AtanDown) = N3.frac (10525134689751789488241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P00AtanDown ^ 2) = (q11EdgeS003G022082P00AtanDown * q11EdgeS003G022082P00AtanDown) := pow_two q11EdgeS003G022082P00AtanDown
  have hBridge8 : (q11EdgeS003G022082P00AtanDown ^ 2) = N3.frac (10525134689751789488241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P00AtanDown ^ 2)) = N3.frac (-10525134689751789488241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10525134689751789488241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G022082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G022082P00AtanH5_exact : hsum (-q11EdgeS003G022082P00AtanDown ^ 2) 5 1 = q11EdgeS003G022082P00AtanH5 := by
  have hBridge1 : q11EdgeS003G022082P00AtanDown = N3.frac (-102592079079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-102592079079 : Int) * (-102592079079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10525134689751789488241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G022082P00AtanDown * q11EdgeS003G022082P00AtanDown) = N3.frac (10525134689751789488241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P00AtanDown ^ 2) = (q11EdgeS003G022082P00AtanDown * q11EdgeS003G022082P00AtanDown) := pow_two q11EdgeS003G022082P00AtanDown
  have hBridge8 : (q11EdgeS003G022082P00AtanDown ^ 2) = N3.frac (10525134689751789488241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P00AtanDown ^ 2)) = N3.frac (-10525134689751789488241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10525134689751789488241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10525134689751789488241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P00AtanDown ^ 2)) * q11EdgeS003G022082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G022082P00AtanDown ^ 2)) * q11EdgeS003G022082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G022082P00AtanDown ^ 2)) * q11EdgeS003G022082P00AtanH6)) = q11EdgeS003G022082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P00AtanDown ^ 2) 5 0 q11EdgeS003G022082P00AtanH6 q11EdgeS003G022082P00AtanH5 q11EdgeS003G022082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_caa0e7c61bd8deda : q11EdgeS003G022082P00AtanH4 = N3.frac (13203457803553154816373767) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G022082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P00AtanH4_exact : hsum (-q11EdgeS003G022082P00AtanDown ^ 2) 4 2 = q11EdgeS003G022082P00AtanH4 := by
  have hBridge1 : q11EdgeS003G022082P00AtanDown = N3.frac (-102592079079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-102592079079 : Int) * (-102592079079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10525134689751789488241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G022082P00AtanDown * q11EdgeS003G022082P00AtanDown) = N3.frac (10525134689751789488241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P00AtanDown ^ 2) = (q11EdgeS003G022082P00AtanDown * q11EdgeS003G022082P00AtanDown) := pow_two q11EdgeS003G022082P00AtanDown
  have hBridge8 : (q11EdgeS003G022082P00AtanDown ^ 2) = N3.frac (10525134689751789488241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P00AtanDown ^ 2)) = N3.frac (-10525134689751789488241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10525134689751789488241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P00AtanH4 = N3.frac (13203457803553154816373767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_caa0e7c61bd8deda
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10525134689751789488241 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10525134689751789488241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P00AtanDown ^ 2)) * q11EdgeS003G022082P00AtanH5) = N3.frac (-10525134689751789488241) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10525134689751789488241 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13203457803553154816373767 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G022082P00AtanDown ^ 2)) * q11EdgeS003G022082P00AtanH5)) = N3.frac (13203457803553154816373767) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13203457803553154816373767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13203457803553154816373767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G022082P00AtanDown ^ 2)) * q11EdgeS003G022082P00AtanH5)) = q11EdgeS003G022082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P00AtanDown ^ 2) 4 1 q11EdgeS003G022082P00AtanH5 q11EdgeS003G022082P00AtanH4 q11EdgeS003G022082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_300acbaa7d5ea21c : q11EdgeS003G022082P00AtanH3 = N3.frac (15968431654832158884019595963114110661621685570855) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G022082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P00AtanH3_exact : hsum (-q11EdgeS003G022082P00AtanDown ^ 2) 3 3 = q11EdgeS003G022082P00AtanH3 := by
  have hBridge1 : q11EdgeS003G022082P00AtanDown = N3.frac (-102592079079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-102592079079 : Int) * (-102592079079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10525134689751789488241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G022082P00AtanDown * q11EdgeS003G022082P00AtanDown) = N3.frac (10525134689751789488241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P00AtanDown ^ 2) = (q11EdgeS003G022082P00AtanDown * q11EdgeS003G022082P00AtanDown) := pow_two q11EdgeS003G022082P00AtanDown
  have hBridge8 : (q11EdgeS003G022082P00AtanDown ^ 2) = N3.frac (10525134689751789488241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P00AtanDown ^ 2)) = N3.frac (-10525134689751789488241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10525134689751789488241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P00AtanH3 = N3.frac (15968431654832158884019595963114110661621685570855) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_300acbaa7d5ea21c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P00AtanH4 = N3.frac (13203457803553154816373767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_caa0e7c61bd8deda
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10525134689751789488241 : Int) * (13203457803553154816373767 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-15440907972539030888705313823571793513367485983 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P00AtanDown ^ 2)) * q11EdgeS003G022082P00AtanH4) = N3.frac (-15440907972539030888705313823571793513367485983) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-15440907972539030888705313823571793513367485983 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15968431654832158884019595963114110661621685570855 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G022082P00AtanDown ^ 2)) * q11EdgeS003G022082P00AtanH4)) = N3.frac (15968431654832158884019595963114110661621685570855) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15968431654832158884019595963114110661621685570855 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15968431654832158884019595963114110661621685570855 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G022082P00AtanDown ^ 2)) * q11EdgeS003G022082P00AtanH4)) = q11EdgeS003G022082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P00AtanDown ^ 2) 3 2 q11EdgeS003G022082P00AtanH4 q11EdgeS003G022082P00AtanH3 q11EdgeS003G022082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d113218f3d498ae1 : q11EdgeS003G022082P00AtanH2 = N3.frac (19315267788311367247555735486236887256736505515229349155906556861079663211) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G022082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P00AtanH2_exact : hsum (-q11EdgeS003G022082P00AtanDown ^ 2) 2 4 = q11EdgeS003G022082P00AtanH2 := by
  have hBridge1 : q11EdgeS003G022082P00AtanDown = N3.frac (-102592079079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-102592079079 : Int) * (-102592079079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10525134689751789488241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G022082P00AtanDown * q11EdgeS003G022082P00AtanDown) = N3.frac (10525134689751789488241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P00AtanDown ^ 2) = (q11EdgeS003G022082P00AtanDown * q11EdgeS003G022082P00AtanDown) := pow_two q11EdgeS003G022082P00AtanDown
  have hBridge8 : (q11EdgeS003G022082P00AtanDown ^ 2) = N3.frac (10525134689751789488241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P00AtanDown ^ 2)) = N3.frac (-10525134689751789488241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10525134689751789488241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P00AtanH2 = N3.frac (19315267788311367247555735486236887256736505515229349155906556861079663211) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d113218f3d498ae1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P00AtanH3 = N3.frac (15968431654832158884019595963114110661621685570855) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_300acbaa7d5ea21c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10525134689751789488241 : Int) * (15968431654832158884019595963114110661621685570855 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-24009984850172075572107404387043283473163470080491876686222270627830865 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P00AtanDown ^ 2)) * q11EdgeS003G022082P00AtanH3) = N3.frac (-24009984850172075572107404387043283473163470080491876686222270627830865) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-24009984850172075572107404387043283473163470080491876686222270627830865 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19315267788311367247555735486236887256736505515229349155906556861079663211 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G022082P00AtanDown ^ 2)) * q11EdgeS003G022082P00AtanH3)) = N3.frac (19315267788311367247555735486236887256736505515229349155906556861079663211) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19315267788311367247555735486236887256736505515229349155906556861079663211 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19315267788311367247555735486236887256736505515229349155906556861079663211 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G022082P00AtanDown ^ 2)) * q11EdgeS003G022082P00AtanH3)) = q11EdgeS003G022082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P00AtanDown ^ 2) 2 3 q11EdgeS003G022082P00AtanH3 q11EdgeS003G022082P00AtanH2 q11EdgeS003G022082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b3804d258153bc8b : q11EdgeS003G022082P00AtanH1 = N3.frac (116869399590528250645417954449130257065319003221914045369728882678337795879056608230117523807106127) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G022082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P00AtanH1_exact : hsum (-q11EdgeS003G022082P00AtanDown ^ 2) 1 5 = q11EdgeS003G022082P00AtanH1 := by
  have hBridge1 : q11EdgeS003G022082P00AtanDown = N3.frac (-102592079079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-102592079079 : Int) * (-102592079079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10525134689751789488241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G022082P00AtanDown * q11EdgeS003G022082P00AtanDown) = N3.frac (10525134689751789488241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P00AtanDown ^ 2) = (q11EdgeS003G022082P00AtanDown * q11EdgeS003G022082P00AtanDown) := pow_two q11EdgeS003G022082P00AtanDown
  have hBridge8 : (q11EdgeS003G022082P00AtanDown ^ 2) = N3.frac (10525134689751789488241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P00AtanDown ^ 2)) = N3.frac (-10525134689751789488241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10525134689751789488241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P00AtanH1 = N3.frac (116869399590528250645417954449130257065319003221914045369728882678337795879056608230117523807106127) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b3804d258153bc8b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P00AtanH2 = N3.frac (19315267788311367247555735486236887256736505515229349155906556861079663211) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d113218f3d498ae1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-10525134689751789488241 : Int) * (19315267788311367247555735486236887256736505515229349155906556861079663211 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-203295795040601295436079796731703079276581835900618992452801917294763012959540673715130324801851 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P00AtanDown ^ 2)) * q11EdgeS003G022082P00AtanH2) = N3.frac (-203295795040601295436079796731703079276581835900618992452801917294763012959540673715130324801851) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-203295795040601295436079796731703079276581835900618992452801917294763012959540673715130324801851 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (116869399590528250645417954449130257065319003221914045369728882678337795879056608230117523807106127 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G022082P00AtanDown ^ 2)) * q11EdgeS003G022082P00AtanH2)) = N3.frac (116869399590528250645417954449130257065319003221914045369728882678337795879056608230117523807106127) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (116869399590528250645417954449130257065319003221914045369728882678337795879056608230117523807106127 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (116869399590528250645417954449130257065319003221914045369728882678337795879056608230117523807106127 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G022082P00AtanDown ^ 2)) * q11EdgeS003G022082P00AtanH2)) = q11EdgeS003G022082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P00AtanDown ^ 2) 1 4 q11EdgeS003G022082P00AtanH2 q11EdgeS003G022082P00AtanH1 q11EdgeS003G022082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a5577700de4f089c : q11EdgeS003G022082P00AtanH0 = N3.frac (141613721237513061606804964020239141589318971584044441461739975181759624912056890952344515520207532287648551141095610284811) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G022082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P00AtanH0_exact : hsum (-q11EdgeS003G022082P00AtanDown ^ 2) 0 6 = q11EdgeS003G022082P00AtanH0 := by
  have hBridge1 : q11EdgeS003G022082P00AtanDown = N3.frac (-102592079079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-102592079079 : Int) * (-102592079079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10525134689751789488241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G022082P00AtanDown * q11EdgeS003G022082P00AtanDown) = N3.frac (10525134689751789488241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P00AtanDown ^ 2) = (q11EdgeS003G022082P00AtanDown * q11EdgeS003G022082P00AtanDown) := pow_two q11EdgeS003G022082P00AtanDown
  have hBridge8 : (q11EdgeS003G022082P00AtanDown ^ 2) = N3.frac (10525134689751789488241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P00AtanDown ^ 2)) = N3.frac (-10525134689751789488241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10525134689751789488241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P00AtanH0 = N3.frac (141613721237513061606804964020239141589318971584044441461739975181759624912056890952344515520207532287648551141095610284811) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a5577700de4f089c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P00AtanH1 = N3.frac (116869399590528250645417954449130257065319003221914045369728882678337795879056608230117523807106127) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b3804d258153bc8b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-10525134689751789488241 : Int) * (116869399590528250645417954449130257065319003221914045369728882678337795879056608230117523807106127 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-410022057266910824270590439926511498814847021562851743946289427975994298869374752285978910200048441326123317405501850869 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P00AtanDown ^ 2)) * q11EdgeS003G022082P00AtanH1) = N3.frac (-410022057266910824270590439926511498814847021562851743946289427975994298869374752285978910200048441326123317405501850869) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-410022057266910824270590439926511498814847021562851743946289427975994298869374752285978910200048441326123317405501850869 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141613721237513061606804964020239141589318971584044441461739975181759624912056890952344515520207532287648551141095610284811 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G022082P00AtanDown ^ 2)) * q11EdgeS003G022082P00AtanH1)) = N3.frac (141613721237513061606804964020239141589318971584044441461739975181759624912056890952344515520207532287648551141095610284811) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141613721237513061606804964020239141589318971584044441461739975181759624912056890952344515520207532287648551141095610284811 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141613721237513061606804964020239141589318971584044441461739975181759624912056890952344515520207532287648551141095610284811 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G022082P00AtanDown ^ 2)) * q11EdgeS003G022082P00AtanH1)) = q11EdgeS003G022082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P00AtanDown ^ 2) 0 5 q11EdgeS003G022082P00AtanH1 q11EdgeS003G022082P00AtanH0 q11EdgeS003G022082P00AtanH1_exact hBridge33
theorem q11EdgeS003G022082P00AtanP0_exact : (q11EdgeS003G022082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G022082P00AtanP0 := by
  have hBridge1 : q11EdgeS003G022082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G022082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a9a4d0522fe8687b : q11EdgeS003G022082P00AtanP1 = N3.frac (10525134689751789488241) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G022082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P00AtanP1_exact : (q11EdgeS003G022082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G022082P00AtanP1 := by
  have hBridge1 : q11EdgeS003G022082P00AtanP1 = N3.frac (10525134689751789488241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a9a4d0522fe8687b
  have hBridge2 : q11EdgeS003G022082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G022082P00AtanDown = N3.frac (-102592079079) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-102592079079 : Int) * (-102592079079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10525134689751789488241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G022082P00AtanDown * q11EdgeS003G022082P00AtanDown) = N3.frac (10525134689751789488241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P00AtanDown ^ 2) = (q11EdgeS003G022082P00AtanDown * q11EdgeS003G022082P00AtanDown) := pow_two q11EdgeS003G022082P00AtanDown
  have hBridge10 : (q11EdgeS003G022082P00AtanDown ^ 2) = N3.frac (10525134689751789488241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10525134689751789488241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10525134689751789488241 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P00AtanP0 * (q11EdgeS003G022082P00AtanDown ^ 2)) = N3.frac (10525134689751789488241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10525134689751789488241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10525134689751789488241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P00AtanP0 * (q11EdgeS003G022082P00AtanDown ^ 2)) = q11EdgeS003G022082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P00AtanDown ^ 2) 0 q11EdgeS003G022082P00AtanP0 q11EdgeS003G022082P00AtanP1 q11EdgeS003G022082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dbc418c33e6cc051 : q11EdgeS003G022082P00AtanP2 = N3.frac (110778460237416497964587000818727664677274081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G022082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P00AtanP2_exact : (q11EdgeS003G022082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G022082P00AtanP2 := by
  have hBridge1 : q11EdgeS003G022082P00AtanP2 = N3.frac (110778460237416497964587000818727664677274081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dbc418c33e6cc051
  have hBridge2 : q11EdgeS003G022082P00AtanP1 = N3.frac (10525134689751789488241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a9a4d0522fe8687b
  have hBridge3 : q11EdgeS003G022082P00AtanDown = N3.frac (-102592079079) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-102592079079 : Int) * (-102592079079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10525134689751789488241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G022082P00AtanDown * q11EdgeS003G022082P00AtanDown) = N3.frac (10525134689751789488241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P00AtanDown ^ 2) = (q11EdgeS003G022082P00AtanDown * q11EdgeS003G022082P00AtanDown) := pow_two q11EdgeS003G022082P00AtanDown
  have hBridge10 : (q11EdgeS003G022082P00AtanDown ^ 2) = N3.frac (10525134689751789488241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10525134689751789488241 : Int) * (10525134689751789488241 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (110778460237416497964587000818727664677274081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P00AtanP1 * (q11EdgeS003G022082P00AtanDown ^ 2)) = N3.frac (110778460237416497964587000818727664677274081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (110778460237416497964587000818727664677274081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (110778460237416497964587000818727664677274081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P00AtanP1 * (q11EdgeS003G022082P00AtanDown ^ 2)) = q11EdgeS003G022082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P00AtanDown ^ 2) 1 q11EdgeS003G022082P00AtanP1 q11EdgeS003G022082P00AtanP2 q11EdgeS003G022082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7a85e8a9d58f1d55 : q11EdgeS003G022082P00AtanP3 = N3.frac (1165958214722121640397985852240429223825169738930172742777883581521) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G022082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P00AtanP3_exact : (q11EdgeS003G022082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G022082P00AtanP3 := by
  have hBridge1 : q11EdgeS003G022082P00AtanP3 = N3.frac (1165958214722121640397985852240429223825169738930172742777883581521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7a85e8a9d58f1d55
  have hBridge2 : q11EdgeS003G022082P00AtanP2 = N3.frac (110778460237416497964587000818727664677274081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dbc418c33e6cc051
  have hBridge3 : q11EdgeS003G022082P00AtanDown = N3.frac (-102592079079) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-102592079079 : Int) * (-102592079079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10525134689751789488241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G022082P00AtanDown * q11EdgeS003G022082P00AtanDown) = N3.frac (10525134689751789488241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P00AtanDown ^ 2) = (q11EdgeS003G022082P00AtanDown * q11EdgeS003G022082P00AtanDown) := pow_two q11EdgeS003G022082P00AtanDown
  have hBridge10 : (q11EdgeS003G022082P00AtanDown ^ 2) = N3.frac (10525134689751789488241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (110778460237416497964587000818727664677274081 : Int) * (10525134689751789488241 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1165958214722121640397985852240429223825169738930172742777883581521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P00AtanP2 * (q11EdgeS003G022082P00AtanDown ^ 2)) = N3.frac (1165958214722121640397985852240429223825169738930172742777883581521) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1165958214722121640397985852240429223825169738930172742777883581521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1165958214722121640397985852240429223825169738930172742777883581521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P00AtanP2 * (q11EdgeS003G022082P00AtanDown ^ 2)) = q11EdgeS003G022082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P00AtanDown ^ 2) 2 q11EdgeS003G022082P00AtanP2 q11EdgeS003G022082P00AtanP3 q11EdgeS003G022082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_dfb93f8ac9273681 : q11EdgeS003G022082P00AtanP4 = N3.frac (12271867252572868102586758479203523207354629819996740086259050846996948908453748794394561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G022082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P00AtanP4_exact : (q11EdgeS003G022082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G022082P00AtanP4 := by
  have hBridge1 : q11EdgeS003G022082P00AtanP4 = N3.frac (12271867252572868102586758479203523207354629819996740086259050846996948908453748794394561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dfb93f8ac9273681
  have hBridge2 : q11EdgeS003G022082P00AtanP3 = N3.frac (1165958214722121640397985852240429223825169738930172742777883581521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7a85e8a9d58f1d55
  have hBridge3 : q11EdgeS003G022082P00AtanDown = N3.frac (-102592079079) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-102592079079 : Int) * (-102592079079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10525134689751789488241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G022082P00AtanDown * q11EdgeS003G022082P00AtanDown) = N3.frac (10525134689751789488241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P00AtanDown ^ 2) = (q11EdgeS003G022082P00AtanDown * q11EdgeS003G022082P00AtanDown) := pow_two q11EdgeS003G022082P00AtanDown
  have hBridge10 : (q11EdgeS003G022082P00AtanDown ^ 2) = N3.frac (10525134689751789488241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1165958214722121640397985852240429223825169738930172742777883581521 : Int) * (10525134689751789488241 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (12271867252572868102586758479203523207354629819996740086259050846996948908453748794394561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P00AtanP3 * (q11EdgeS003G022082P00AtanDown ^ 2)) = N3.frac (12271867252572868102586758479203523207354629819996740086259050846996948908453748794394561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12271867252572868102586758479203523207354629819996740086259050846996948908453748794394561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (12271867252572868102586758479203523207354629819996740086259050846996948908453748794394561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P00AtanP3 * (q11EdgeS003G022082P00AtanDown ^ 2)) = q11EdgeS003G022082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P00AtanDown ^ 2) 3 q11EdgeS003G022082P00AtanP3 q11EdgeS003G022082P00AtanP4 q11EdgeS003G022082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3d9dca74d257bf53 : q11EdgeS003G022082P00AtanP5 = N3.frac (129163055728083679368330745502935179046128238396542819028579335487679400465945470599548990098782386743623857201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G022082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P00AtanP5_exact : (q11EdgeS003G022082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G022082P00AtanP5 := by
  have hBridge1 : q11EdgeS003G022082P00AtanP5 = N3.frac (129163055728083679368330745502935179046128238396542819028579335487679400465945470599548990098782386743623857201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3d9dca74d257bf53
  have hBridge2 : q11EdgeS003G022082P00AtanP4 = N3.frac (12271867252572868102586758479203523207354629819996740086259050846996948908453748794394561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dfb93f8ac9273681
  have hBridge3 : q11EdgeS003G022082P00AtanDown = N3.frac (-102592079079) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-102592079079 : Int) * (-102592079079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10525134689751789488241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G022082P00AtanDown * q11EdgeS003G022082P00AtanDown) = N3.frac (10525134689751789488241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P00AtanDown ^ 2) = (q11EdgeS003G022082P00AtanDown * q11EdgeS003G022082P00AtanDown) := pow_two q11EdgeS003G022082P00AtanDown
  have hBridge10 : (q11EdgeS003G022082P00AtanDown ^ 2) = N3.frac (10525134689751789488241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12271867252572868102586758479203523207354629819996740086259050846996948908453748794394561 : Int) * (10525134689751789488241 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (129163055728083679368330745502935179046128238396542819028579335487679400465945470599548990098782386743623857201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P00AtanP4 * (q11EdgeS003G022082P00AtanDown ^ 2)) = N3.frac (129163055728083679368330745502935179046128238396542819028579335487679400465945470599548990098782386743623857201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (129163055728083679368330745502935179046128238396542819028579335487679400465945470599548990098782386743623857201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (129163055728083679368330745502935179046128238396542819028579335487679400465945470599548990098782386743623857201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P00AtanP4 * (q11EdgeS003G022082P00AtanDown ^ 2)) = q11EdgeS003G022082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P00AtanDown ^ 2) 4 q11EdgeS003G022082P00AtanP4 q11EdgeS003G022082P00AtanP5 q11EdgeS003G022082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_82bd255e39e6b9cb : q11EdgeS003G022082P00AtanP6 = N3.frac (1359458558477997112779831330482115505600907903508399017108145418671082325334395782426713545733858882089301195561441067563938252673441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G022082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P00AtanP6_exact : (q11EdgeS003G022082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G022082P00AtanP6 := by
  have hBridge1 : q11EdgeS003G022082P00AtanP6 = N3.frac (1359458558477997112779831330482115505600907903508399017108145418671082325334395782426713545733858882089301195561441067563938252673441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_82bd255e39e6b9cb
  have hBridge2 : q11EdgeS003G022082P00AtanP5 = N3.frac (129163055728083679368330745502935179046128238396542819028579335487679400465945470599548990098782386743623857201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3d9dca74d257bf53
  have hBridge3 : q11EdgeS003G022082P00AtanDown = N3.frac (-102592079079) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-102592079079 : Int) * (-102592079079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10525134689751789488241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G022082P00AtanDown * q11EdgeS003G022082P00AtanDown) = N3.frac (10525134689751789488241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P00AtanDown ^ 2) = (q11EdgeS003G022082P00AtanDown * q11EdgeS003G022082P00AtanDown) := pow_two q11EdgeS003G022082P00AtanDown
  have hBridge10 : (q11EdgeS003G022082P00AtanDown ^ 2) = N3.frac (10525134689751789488241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (129163055728083679368330745502935179046128238396542819028579335487679400465945470599548990098782386743623857201 : Int) * (10525134689751789488241 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1359458558477997112779831330482115505600907903508399017108145418671082325334395782426713545733858882089301195561441067563938252673441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P00AtanP5 * (q11EdgeS003G022082P00AtanDown ^ 2)) = N3.frac (1359458558477997112779831330482115505600907903508399017108145418671082325334395782426713545733858882089301195561441067563938252673441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1359458558477997112779831330482115505600907903508399017108145418671082325334395782426713545733858882089301195561441067563938252673441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1359458558477997112779831330482115505600907903508399017108145418671082325334395782426713545733858882089301195561441067563938252673441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P00AtanP5 * (q11EdgeS003G022082P00AtanDown ^ 2)) = q11EdgeS003G022082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P00AtanDown ^ 2) 5 q11EdgeS003G022082P00AtanP5 q11EdgeS003G022082P00AtanP6 q11EdgeS003G022082P00AtanP5_exact hBridge19
def q11EdgeS003G022082P00AtanSeries : QI := ⟨((-228329576728581487945766458779868611048236945027785809326000232155966251778855661831250890758170011410565278569227763165057957555092298236037657210411534558017 : Rat) / (715 * 2 ^ 520)), ((-228329576726334096067497564551606426393823789791689521408779175508016531632567914161483523530688757944668220871161382375556714073083313982565201944771682589887 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS003G022082P00AtanShifted : QI := ⟨((35561420833335909766448941999410884208435719225891027098466904559714775517787516477599121974029531598185154171757364632652845994119370420349603817712044050284202124132641423 : Rat) / (68187713623046875 * 2 ^ 520)), ((35561420833550237758237541448116135005767072824241502797659781650889109425296823293994407637978599433341088299673635918311683345408537163339048310725392569462210244691203441 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS003G022082P00AtanPositive : QI := ⟨((332079420094394157955619103438636221453430273428646220343416128296295289847476218810904099468368818844225210525689111612009415312682448478043551244490717655037550385977780879 : Rat) / (68187713623046875 * 2 ^ 520)), ((332079420094608485948577940029664342969291342343612562739526454918930019417225802291393752964532557832751913711611893633849694653547217946418790906719220202232123455149544817 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS003G022082P00AtanValue : QI := ⟨((1560047833613 : Rat) / 1099511627776), ((1560047833615 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8d7bd418578a052e : q11EdgeS003G022082P00AtanSeries.lo = N3.frac (-228329576728581487945766458779868611048236945027785809326000232155966251778855661831250890758170011410565278569227763165057957555092298236037657210411534558017) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G022082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f20ff7ba823a5cba : q11EdgeS003G022082P00AtanSeries.hi = N3.frac (-228329576726334096067497564551606426393823789791689521408779175508016531632567914161483523530688757944668220871161382375556714073083313982565201944771682589887) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G022082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P00AtanSeries_exact : atser q11EdgeS003G022082P00AtanRatio = q11EdgeS003G022082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G022082P00AtanRatio q11EdgeS003G022082P00AtanDown q11EdgeS003G022082P00AtanUp q11EdgeS003G022082P00AtanH0 q11EdgeS003G022082P00AtanP6 q11EdgeS003G022082P00AtanSeries
    q11EdgeS003G022082P00AtanDown_exact q11EdgeS003G022082P00AtanUp_exact q11EdgeS003G022082P00AtanH0_exact q11EdgeS003G022082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P00AtanDown = N3.frac (-102592079079) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G022082P00AtanUp = N3.frac (-51296039539) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G022082P00AtanH0 = N3.frac (141613721237513061606804964020239141589318971584044441461739975181759624912056890952344515520207532287648551141095610284811) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a5577700de4f089c
  have hBridge7 : q11EdgeS003G022082P00AtanP6 = N3.frac (1359458558477997112779831330482115505600907903508399017108145418671082325334395782426713545733858882089301195561441067563938252673441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_82bd255e39e6b9cb
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-102592079079 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102592079078 rfl
  have hBridge11 : q11EdgeS003G022082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (-102592079079 : Int) * (141613721237513061606804964020239141589318971584044441461739975181759624912056890952344515520207532287648551141095610284811 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (-14528446087870401757660733673294123770422489674505241233093213886782580837347118977129808156701073974945885933627056537039095824569069 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G022082P00AtanDown * q11EdgeS003G022082P00AtanH0) = N3.frac (-14528446087870401757660733673294123770422489674505241233093213886782580837347118977129808156701073974945885933627056537039095824569069) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G022082P00AtanDown) = N3.frac (102592079079) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-102592079079) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (102592079079 : Int) * (1359458558477997112779831330482115505600907903508399017108145418671082325334395782426713545733858882089301195561441067563938252673441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (139469679935998025675842137373102977145820411050929773503844728687335241011225537229405474606008533519132124994888605806717735106946742235040839 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G022082P00AtanDown) * q11EdgeS003G022082P00AtanP6) = N3.frac (139469679935998025675842137373102977145820411050929773503844728687335241011225537229405474606008533519132124994888605806717735106946742235040839) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (139469679935998025675842137373102977145820411050929773503844728687335241011225537229405474606008533519132124994888605806717735106946742235040839 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (139469679935998025675842137373102977145820411050929773503844728687335241011225537229405474606008533519132124994888605806717735106946742235040839 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G022082P00AtanDown) * q11EdgeS003G022082P00AtanP6) / (13 : Rat)) = N3.frac (139469679935998025675842137373102977145820411050929773503844728687335241011225537229405474606008533519132124994888605806717735106946742235040839) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt33 : ((-14528446087870401757660733673294123770422489674505241233093213886782580837347118977129808156701073974945885933627056537039095824569069 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (139469679935998025675842137373102977145820411050929773503844728687335241011225537229405474606008533519132124994888605806717735106946742235040839 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (-228329576728581487945766458779868611048236945027785809326000232155966251778855661831250890758170011410565278569227763165057957555092298236037657210411534558017 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G022082P00AtanDown * q11EdgeS003G022082P00AtanH0) - (((-q11EdgeS003G022082P00AtanDown) * q11EdgeS003G022082P00AtanP6) / (13 : Rat))) = N3.frac (-228329576728581487945766458779868611048236945027785809326000232155966251778855661831250890758170011410565278569227763165057957555092298236037657210411534558017) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt38 : ((-14528446087870401757660733673294123770422489674505241233093213886782580837347118977129808156701073974945885933627056537039095824569069 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (139469679935998025675842137373102977145820411050929773503844728687335241011225537229405474606008533519132124994888605806717735106946742235040839 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (-228329576728566146280973498997044268413125903700299769080784629880880828858700054954739655949074776808358617630540658631308519808453559285175893068765680065727 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G022082P00AtanDown * q11EdgeS003G022082P00AtanH0) + (((-q11EdgeS003G022082P00AtanDown) * q11EdgeS003G022082P00AtanP6) / (13 : Rat))) = N3.frac (-228329576728566146280973498997044268413125903700299769080784629880880828858700054954739655949074776808358617630540658631308519808453559285175893068765680065727) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-51296039539 : Int) * 1099511627776 - (-102592079079 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G022082P00AtanUp - q11EdgeS003G022082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt48 : ((-228329576728566146280973498997044268413125903700299769080784629880880828858700054954739655949074776808358617630540658631308519808453559285175893068765680065727 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (-228329576726334096067497564551606426393823789791689521408779175508016531632567914161483523530688757944668220871161382375556714073083313982565201944771682589887 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G022082P00AtanDown * q11EdgeS003G022082P00AtanH0) + (((-q11EdgeS003G022082P00AtanDown) * q11EdgeS003G022082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G022082P00AtanUp - q11EdgeS003G022082P00AtanDown)) = N3.frac (-228329576726334096067497564551606426393823789791689521408779175508016531632567914161483523530688757944668220871161382375556714073083313982565201944771682589887) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G022082P00AtanSeries.lo = N3.frac (-228329576728581487945766458779868611048236945027785809326000232155966251778855661831250890758170011410565278569227763165057957555092298236037657210411534558017) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d7bd418578a052e
  have hBridge53 : q11EdgeS003G022082P00AtanSeries.hi = N3.frac (-228329576726334096067497564551606426393823789791689521408779175508016531632567914161483523530688757944668220871161382375556714073083313982565201944771682589887) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f20ff7ba823a5cba
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt56 : (-228329576728581487945766458779868611048236945027785809326000232155966251778855661831250890758170011410565278569227763165057957555092298236037657210411534558017 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (-228329576728581487945766458779868611048236945027785809326000232155966251778855661831250890758170011410565278569227763165057957555092298236037657210411534558017 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G022082P00AtanDown * q11EdgeS003G022082P00AtanH0) - (((-q11EdgeS003G022082P00AtanDown) * q11EdgeS003G022082P00AtanP6) / (13 : Rat))) = q11EdgeS003G022082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt60 : (-228329576726334096067497564551606426393823789791689521408779175508016531632567914161483523530688757944668220871161382375556714073083313982565201944771682589887 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (-228329576726334096067497564551606426393823789791689521408779175508016531632567914161483523530688757944668220871161382375556714073083313982565201944771682589887 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G022082P00AtanDown * q11EdgeS003G022082P00AtanH0) + (((-q11EdgeS003G022082P00AtanDown) * q11EdgeS003G022082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G022082P00AtanUp - q11EdgeS003G022082P00AtanDown)) = q11EdgeS003G022082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_67e02464c1e386e8 : q11EdgeS003G022082P00AtanShifted.lo = N3.frac (35561420833335909766448941999410884208435719225891027098466904559714775517787516477599121974029531598185154171757364632652845994119370420349603817712044050284202124132641423) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G022082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d88c0f7b81600f6e : q11EdgeS003G022082P00AtanShifted.hi = N3.frac (35561420833550237758237541448116135005767072824241502797659781650889109425296823293994407637978599433341088299673635918311683345408537163339048310725392569462210244691203441) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G022082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P00AtanShifted_exact : atanS q11EdgeS003G022082P00AtanReduced = q11EdgeS003G022082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G022082P00AtanReduced q11EdgeS003G022082P00AtanRatio q11EdgeS003G022082P00AtanIndex q11EdgeS003G022082P00AtanSeries q11EdgeS003G022082P00AtanShifted
    q11EdgeS003G022082P00AtanIndex_exact q11EdgeS003G022082P00AtanRatio_exact q11EdgeS003G022082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G022082P00AtanSeries.lo = N3.frac (-228329576728581487945766458779868611048236945027785809326000232155966251778855661831250890758170011410565278569227763165057957555092298236037657210411534558017) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d7bd418578a052e
  have hBridge9 : q11EdgeS003G022082P00AtanSeries.hi = N3.frac (-228329576726334096067497564551606426393823789791689521408779175508016531632567914161483523530688757944668220871161382375556714073083313982565201944771682589887) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f20ff7ba823a5cba
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((244978663126864154172 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (-228329576728581487945766458779868611048236945027785809326000232155966251778855661831250890758170011410565278569227763165057957555092298236037657210411534558017 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (35561420833335909766448941999410884208435719225891027098466904559714775517787516477599121974029531598185154171757364632652845994119370420349603817712044050284202124132641423 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G022082P00AtanSeries.lo) = N3.frac (35561420833335909766448941999410884208435719225891027098466904559714775517787516477599121974029531598185154171757364632652845994119370420349603817712044050284202124132641423) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((244978663126864154174 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (-228329576726334096067497564551606426393823789791689521408779175508016531632567914161483523530688757944668220871161382375556714073083313982565201944771682589887 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (35561420833550237758237541448116135005767072824241502797659781650889109425296823293994407637978599433341088299673635918311683345408537163339048310725392569462210244691203441 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G022082P00AtanSeries.hi) = N3.frac (35561420833550237758237541448116135005767072824241502797659781650889109425296823293994407637978599433341088299673635918311683345408537163339048310725392569462210244691203441) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G022082P00AtanShifted.lo = N3.frac (35561420833335909766448941999410884208435719225891027098466904559714775517787516477599121974029531598185154171757364632652845994119370420349603817712044050284202124132641423) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67e02464c1e386e8
  have hBridge21 : q11EdgeS003G022082P00AtanShifted.hi = N3.frac (35561420833550237758237541448116135005767072824241502797659781650889109425296823293994407637978599433341088299673635918311683345408537163339048310725392569462210244691203441) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d88c0f7b81600f6e
  have hInt22 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (35561420833335909766448941999410884208435719225891027098466904559714775517787516477599121974029531598185154171757364632652845994119370420349603817712044050284202124132641423 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (35561420833335909766448941999410884208435719225891027098466904559714775517787516477599121974029531598185154171757364632652845994119370420349603817712044050284202124132641423 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G022082P00AtanSeries.lo) = q11EdgeS003G022082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt27 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt28 : (35561420833550237758237541448116135005767072824241502797659781650889109425296823293994407637978599433341088299673635918311683345408537163339048310725392569462210244691203441 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (35561420833550237758237541448116135005767072824241502797659781650889109425296823293994407637978599433341088299673635918311683345408537163339048310725392569462210244691203441 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G022082P00AtanSeries.hi) = q11EdgeS003G022082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G022082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3f50b9c2ae8b662f : q11EdgeS003G022082P00AtanPositive.lo = N3.frac (332079420094394157955619103438636221453430273428646220343416128296295289847476218810904099468368818844225210525689111612009415312682448478043551244490717655037550385977780879) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G022082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b8af4f08e3d68913 : q11EdgeS003G022082P00AtanPositive.hi = N3.frac (332079420094608485948577940029664342969291342343612562739526454918930019417225802291393752964532557832751913711611893633849694653547217946418790906719220202232123455149544817) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G022082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P00AtanPositive_exact : atanP q11EdgeS003G022082P00AtanMagnitude = q11EdgeS003G022082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G022082P00AtanMagnitude q11EdgeS003G022082P00AtanReduced q11EdgeS003G022082P00AtanShifted q11EdgeS003G022082P00AtanPositive
    q11EdgeS003G022082P00AtanReduced_exact q11EdgeS003G022082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P00AtanMagnitude = N3.frac (10740716790125920564479) (1644631753450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1644631753450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1644631753449999999999 rfl
  have hInt7 : (1 : Int) * 1644631753450000000000 < (10740716790125920564479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9096085036675920564478 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G022082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G022082P00AtanShifted.lo = N3.frac (35561420833335909766448941999410884208435719225891027098466904559714775517787516477599121974029531598185154171757364632652845994119370420349603817712044050284202124132641423) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67e02464c1e386e8
  have hBridge24 : q11EdgeS003G022082P00AtanShifted.hi = N3.frac (35561420833550237758237541448116135005767072824241502797659781650889109425296823293994407637978599433341088299673635918311683345408537163339048310725392569462210244691203441) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d88c0f7b81600f6e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt32 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt33 : ((157079632679489661923 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) - (35561420833550237758237541448116135005767072824241502797659781650889109425296823293994407637978599433341088299673635918311683345408537163339048310725392569462210244691203441 : Int) * 100000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (332079420094394157955619103438636221453430273428646220343416128296295289847476218810904099468368818844225210525689111612009415312682448478043551244490717655037550385977780879 : Int) * 100000000000000000000 * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G022082P00AtanShifted.hi) = N3.frac (332079420094394157955619103438636221453430273428646220343416128296295289847476218810904099468368818844225210525689111612009415312682448478043551244490717655037550385977780879) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt42 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt43 : ((314159265358979323847 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) - (35561420833335909766448941999410884208435719225891027098466904559714775517787516477599121974029531598185154171757364632652845994119370420349603817712044050284202124132641423 : Int) * 200000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (332079420094608485948577940029664342969291342343612562739526454918930019417225802291393752964532557832751913711611893633849694653547217946418790906719220202232123455149544817 : Int) * 200000000000000000000 * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G022082P00AtanShifted.lo) = N3.frac (332079420094608485948577940029664342969291342343612562739526454918930019417225802291393752964532557832751913711611893633849694653547217946418790906719220202232123455149544817) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G022082P00AtanPositive.lo = N3.frac (332079420094394157955619103438636221453430273428646220343416128296295289847476218810904099468368818844225210525689111612009415312682448478043551244490717655037550385977780879) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f50b9c2ae8b662f
  have hBridge46 : q11EdgeS003G022082P00AtanPositive.hi = N3.frac (332079420094608485948577940029664342969291342343612562739526454918930019417225802291393752964532557832751913711611893633849694653547217946418790906719220202232123455149544817) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b8af4f08e3d68913
  have hInt47 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt48 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt49 : (332079420094394157955619103438636221453430273428646220343416128296295289847476218810904099468368818844225210525689111612009415312682448478043551244490717655037550385977780879 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (332079420094394157955619103438636221453430273428646220343416128296295289847476218810904099468368818844225210525689111612009415312682448478043551244490717655037550385977780879 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G022082P00AtanShifted.hi) = q11EdgeS003G022082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt52 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt53 : (332079420094608485948577940029664342969291342343612562739526454918930019417225802291393752964532557832751913711611893633849694653547217946418790906719220202232123455149544817 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (332079420094608485948577940029664342969291342343612562739526454918930019417225802291393752964532557832751913711611893633849694653547217946418790906719220202232123455149544817 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G022082P00AtanShifted.lo) = q11EdgeS003G022082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G022082P00AtanValue_exact : atanI q11EdgeS003G022082P00AtanArgument = q11EdgeS003G022082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G022082P00AtanArgument q11EdgeS003G022082P00AtanMagnitude q11EdgeS003G022082P00AtanPositive q11EdgeS003G022082P00AtanValue
    q11EdgeS003G022082P00AtanMagnitude_exact q11EdgeS003G022082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P00AtanArgument = N3.frac (10740716790125920564479) (1644631753450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1644631753450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1644631753449999999999 rfl
  have hInt7 : (0 : Int) * 1644631753450000000000 ≤ (10740716790125920564479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10740716790125920564479 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G022082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G022082P00AtanPositive.lo = N3.frac (332079420094394157955619103438636221453430273428646220343416128296295289847476218810904099468368818844225210525689111612009415312682448478043551244490717655037550385977780879) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f50b9c2ae8b662f
  have hBridge10 : q11EdgeS003G022082P00AtanPositive.hi = N3.frac (332079420094608485948577940029664342969291342343612562739526454918930019417225802291393752964532557832751913711611893633849694653547217946418790906719220202232123455149544817) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b8af4f08e3d68913
  have hInt11 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt12 : (1560047833613 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) ≤ (332079420094394157955619103438636221453430273428646220343416128296295289847476218810904099468368818844225210525689111612009415312682448478043551244490717655037550385977780879 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 44960381256605537215186174082891186037138120666217728755879922309743155972251244139654945119653816266411569270152905193140763608347752262394723546331279290046939637538095104 rfl
  have hInt13 : (332079420094394157955619103438636221453430273428646220343416128296295289847476218810904099468368818844225210525689111612009415312682448478043551244490717655037550385977780879 : Int) * 1099511627776 < ((1560047833613 : Int)+1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 189087047207968606490756889240282153346351785625861403692175410509130410470682986534498866481648330969876828644967639884018270234683053340918266176309104709953060362461904895 rfl
  have hBridge14 : (rdn q11EdgeS003G022082P00AtanPositive.lo) = N3.frac (1560047833613) 1099511627776 := root129_rdn_cert (1560047833613 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((1560047833615 : Int)-1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) < (332079420094608485948577940029664342969291342343612562739526454918930019417225802291393752964532557832751913711611893633849694653547217946418790906719220202232123455149544817 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 46569073208164880273763796055650331615605470574363992043964584595794250860495466558703160219742877026886400831066281272748763429562861650058993152558192768465351245134036991 rfl
  have hInt17 : (332079420094608485948577940029664342969291342343612562739526454918930019417225802291393752964532557832751913711611893633849694653547217946418790906719220202232123455149544817 : Int) * 1099511627776 ≤ (1560047833615 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 187478355256409263432179267267523007767884435717715140404090748223079315582438764115450651381559270209401997084054263804410270413467943953253996570082191231534648754865963008 rfl
  have hBridge18 : (rup q11EdgeS003G022082P00AtanPositive.hi) = N3.frac (1560047833615) 1099511627776 := root129_rup_cert (1560047833615 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G022082P00AtanValue.lo = N3.frac (1560047833613) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G022082P00AtanValue.hi = N3.frac (1560047833615) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1560047833613 : Int) * 1099511627776 = (1560047833613 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G022082P00AtanPositive.lo) = q11EdgeS003G022082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1560047833615 : Int) * 1099511627776 = (1560047833615 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G022082P00AtanPositive.hi) = q11EdgeS003G022082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G022082P00 : EV := ⟨⟨((-62419581879 : Rat) / 1099511627776), ((-62419581875 : Rat) / 1099511627776)⟩, ⟨((207744559327 : Rat) / 274877906944), ((830978237309 : Rat) / 1099511627776)⟩, ⟨((1560047833613 : Rat) / 1099511627776), ((1560047833615 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G022082P00AtU_exact : edge q11EdgeS003G022082P00U q11EdgeS003G022082Y = q11EdgeS003G022082P00 := by
  refine q11Edge082_exact q11EdgeS003G022082P00U q11EdgeS003G022082Y q11EdgeS003G022082P00LogArgument q11EdgeS003G022082P00AtanArgument q11EdgeS003G022082P00LogValue q11EdgeS003G022082P00AtanValue q11EdgeS003G022082P00
    q11EdgeS003G022082P00LogArgument_exact q11EdgeS003G022082P00AtanArgument_exact q11EdgeS003G022082P00LogValue_exact q11EdgeS003G022082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P00U = N3.frac (10740716790125920564479) (5103156446461967605000) := rfl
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
  have hInt18 : (0 : Int) * 5103156446461967605000 ≤ (10740716790125920564479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10740716790125920564479 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G022082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1020631289292393521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1020631289292393520 rfl
  have hInt22 : (0 : Int) * 1020631289292393521 ≤ (328926350690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 328926350690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G022082P00LogValue.lo = N3.frac (207744559327) (137438953472) := rfl
  have hBridge25 : q11EdgeS003G022082P00LogValue.hi = N3.frac (830978237309) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (207744559327 : Int) * (274877906944 : Int) = (207744559327 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P00LogValue.lo) = N3.frac (207744559327) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (830978237309 : Int) * (1099511627776 : Int) = (830978237309 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P00LogValue.hi) = N3.frac (830978237309) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G022082P00AtanValue.lo = N3.frac (1560047833613) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G022082P00AtanValue.hi = N3.frac (1560047833615) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((207744559327 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-67133347617 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P00LogValue.lo) - (1 : Rat)) = N3.frac (-67133347617) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1402744962811246449362332549120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10740716790125920564479 : Int) * (-67133347617 : Int) * (1402744962811246449362332549120000 : Int) = (-721060273927271858457297569496543 : Int) * 5103156446461967605000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS003G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P00LogValue.lo) - (1 : Rat))) = N3.frac (-721060273927271858457297569496543) (1402744962811246449362332549120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8767156017570290308514578432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (328926350690000000 : Int) * (1560047833613 : Int) * (8767156017570290308514578432 : Int) = (4008912818845034435491953125 : Int) * 1020631289292393521 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G022082Y * q11EdgeS003G022082P00AtanValue.lo) = N3.frac (4008912818845034435491953125) (8767156017570290308514578432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1402744962811246449362332549120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8767156017570290308514578432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1402744962811246449362332549120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-721060273927271858457297569496543 : Int) * 8767156017570290308514578432 + (4008912818845034435491953125 : Int) * 1402744962811246449362332549120000) * (1402744962811246449362332549120000 : Int) = (-79634222912066348778585069496543 : Int) * 1402744962811246449362332549120000 * 8767156017570290308514578432 := rfl
  have hBridge57 : ((q11EdgeS003G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P00AtanValue.lo)) = N3.frac (-79634222912066348778585069496543) (1402744962811246449362332549120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((830978237309 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-268533390467 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P00LogValue.hi) - (1 : Rat)) = N3.frac (-268533390467) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5610979851244985797449330196480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10740716790125920564479 : Int) * (-268533390467 : Int) * (5610979851244985797449330196480000 : Int) = (-2884241095698346717039064357421693 : Int) * 5103156446461967605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P00LogValue.hi) - (1 : Rat))) = N3.frac (-2884241095698346717039064357421693) (5610979851244985797449330196480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8767156017570290308514578432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (328926350690000000 : Int) * (1560047833615 : Int) * (8767156017570290308514578432 : Int) = (4008912818850173909721484375 : Int) * 1020631289292393521 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G022082Y * q11EdgeS003G022082P00AtanValue.hi) = N3.frac (4008912818850173909721484375) (8767156017570290308514578432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5610979851244985797449330196480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8767156017570290308514578432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5610979851244985797449330196480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2884241095698346717039064357421693 : Int) * 8767156017570290308514578432 + (4008912818850173909721484375 : Int) * 5610979851244985797449330196480000) * (5610979851244985797449330196480000 : Int) = (-318536891634235414817314357421693 : Int) * 5610979851244985797449330196480000 * 8767156017570290308514578432 := rfl
  have hBridge77 : ((q11EdgeS003G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P00AtanValue.hi)) = N3.frac (-318536891634235414817314357421693) (5610979851244985797449330196480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1402744962811246449362332549120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-62419581879 : Int) * 1402744962811246449362332549120000 ≤ (-79634222912066348778585069496543 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 828501710765124715988550661701632 rfl
  have hInt80 : (-79634222912066348778585069496543 : Int) * 1099511627776 < ((-62419581879 : Int)+1) * 1402744962811246449362332549120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 574243252046121733373781887418367 rfl
  have hBridge81 : (rdn ((q11EdgeS003G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P00AtanValue.lo))) = N3.frac (-62419581879) 1099511627776 := root129_rdn_cert (-62419581879 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5610979851244985797449330196480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-62419581875 : Int)-1) * 5610979851244985797449330196480000 < (-318536891634235414817314357421693 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1907193763373719363121390112735231 rfl
  have hInt84 : (-318536891634235414817314357421693 : Int) * 1099511627776 ≤ (-62419581875 : Int) * 5610979851244985797449330196480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3703786087871266434327940083744768 rfl
  have hBridge85 : (rup ((q11EdgeS003G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P00AtanValue.hi))) = N3.frac (-62419581875) 1099511627776 := root129_rup_cert (-62419581875 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G022082P00.g.lo = N3.frac (-62419581879) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-62419581879 : Int) * 1099511627776 = (-62419581879 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P00AtanValue.lo))) = q11EdgeS003G022082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G022082P00.g.hi = N3.frac (-62419581875) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-62419581875 : Int) * 1099511627776 = (-62419581875 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P00AtanValue.hi))) = q11EdgeS003G022082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G022082P00.l.lo = N3.frac (207744559327) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (207744559327 : Int) * 274877906944 = (207744559327 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P00LogValue.lo) = q11EdgeS003G022082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G022082P00.l.hi = N3.frac (830978237309) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (830978237309 : Int) * 1099511627776 = (830978237309 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P00LogValue.hi) = q11EdgeS003G022082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G022082P00.a.lo = N3.frac (1560047833613) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1560047833613 : Int) * 1099511627776 = (1560047833613 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G022082P00AtanValue.lo = q11EdgeS003G022082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G022082P00.a.hi = N3.frac (1560047833615) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1560047833615 : Int) * 1099511627776 = (1560047833615 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G022082P00AtanValue.hi = q11EdgeS003G022082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G022082P00_exact : edge (q11EdgeS003G022082X - pinnedEdge 0) q11EdgeS003G022082Y = q11EdgeS003G022082P00 := by
  rw [q11EdgeS003G022082P00U_exact]
  exact q11EdgeS003G022082P00AtU_exact

end Li2Lean.P0.Q11Data
end
