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
def q11EdgeS002G032082P02U : Rat := ((9507674528650426123541 : Rat) / 5037412290602236045000)
def q11EdgeS002G032082P02LogArgument : Rat := ((91376843908484032776618647869480572194378681 : Rat) / 25375522585510466609490674353897242025000000)
def q11EdgeS002G032082P02AtanArgument : Rat := ((9507674528650426123541 : Rat) / 990438774350000000000)
theorem q11EdgeS002G032082P02U_exact : q11EdgeS002G032082X - pinnedEdge 2 = q11EdgeS002G032082P02U := by
  have hBridge1 : q11EdgeS002G032082X = N3.frac (12026380673951544146041) (5037412290602236045000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026380673951544146041 : Int) * 32 - (16 : Int) * 5037412290602236045000) * (5037412290602236045000 : Int) = (9507674528650426123541 : Int) * 5037412290602236045000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G032082X - pinnedEdge 2) = N3.frac (9507674528650426123541) (5037412290602236045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G032082P02U = N3.frac (9507674528650426123541) (5037412290602236045000) := rfl
  have hInt9 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9507674528650426123541 : Int) * 5037412290602236045000 = (9507674528650426123541 : Int) * 5037412290602236045000 := rfl
  have hBridge12 : (q11EdgeS002G032082X - pinnedEdge 2) = q11EdgeS002G032082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G032082P02LogArgument_exact : q11EdgeS002G032082P02U ^ 2 + q11EdgeS002G032082Y ^ 2 = q11EdgeS002G032082P02LogArgument := by
  have hBridge1 : q11EdgeS002G032082P02U = N3.frac (9507674528650426123541) (5037412290602236045000) := rfl
  have hInt2 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9507674528650426123541 : Int) * (9507674528650426123541 : Int) * (25375522585510466609490674353897242025000000 : Int) = (90395874942748102558696147869480572194378681 : Int) * 5037412290602236045000 * 5037412290602236045000 := rfl
  have hBridge6 : (q11EdgeS002G032082P02U * q11EdgeS002G032082P02U) = N3.frac (90395874942748102558696147869480572194378681) (25375522585510466609490674353897242025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P02U ^ 2) = (q11EdgeS002G032082P02U * q11EdgeS002G032082P02U) := pow_two q11EdgeS002G032082P02U
  have hBridge8 : (q11EdgeS002G032082P02U ^ 2) = N3.frac (90395874942748102558696147869480572194378681) (25375522585510466609490674353897242025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((90395874942748102558696147869480572194378681 : Int) * 1015020903420418664379626974155889681 + (39238758629437208716900000000000000 : Int) * 25375522585510466609490674353897242025000000) * (25375522585510466609490674353897242025000000 : Int) = (91376843908484032776618647869480572194378681 : Int) * 25375522585510466609490674353897242025000000 * 1015020903420418664379626974155889681 := rfl
  have hBridge21 : ((q11EdgeS002G032082P02U ^ 2) + (q11EdgeS002G032082Y ^ 2)) = N3.frac (91376843908484032776618647869480572194378681) (25375522585510466609490674353897242025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G032082P02LogArgument = N3.frac (91376843908484032776618647869480572194378681) (25375522585510466609490674353897242025000000) := rfl
  have hInt23 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91376843908484032776618647869480572194378681 : Int) * 25375522585510466609490674353897242025000000 = (91376843908484032776618647869480572194378681 : Int) * 25375522585510466609490674353897242025000000 := rfl
  have hBridge26 : ((q11EdgeS002G032082P02U ^ 2) + (q11EdgeS002G032082Y ^ 2)) = q11EdgeS002G032082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G032082P02AtanArgument_exact : q11EdgeS002G032082P02U / q11EdgeS002G032082Y = q11EdgeS002G032082P02AtanArgument := by
  have hBridge1 : q11EdgeS002G032082P02U = N3.frac (9507674528650426123541) (5037412290602236045000) := rfl
  have hBridge2 : q11EdgeS002G032082Y = N3.frac (198087754870000000) (1007482458120447209) := rfl
  have hInt3 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (198087754870000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9507674528650426123541 : Int) * 1007482458120447209 * (990438774350000000000 : Int) = (9507674528650426123541 : Int) * 5037412290602236045000 * (198087754870000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G032082P02U / q11EdgeS002G032082Y) = N3.frac (9507674528650426123541) (990438774350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G032082P02AtanArgument = N3.frac (9507674528650426123541) (990438774350000000000) := rfl
  have hInt10 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9507674528650426123541 : Int) * 990438774350000000000 = (9507674528650426123541 : Int) * 990438774350000000000 := rfl
  have hBridge13 : (q11EdgeS002G032082P02U / q11EdgeS002G032082Y) = q11EdgeS002G032082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G032082P02LogK : Int := 2
def q11EdgeS002G032082P02LogDown : Rat := ((61864429373 : Rat) / 68719476736)
def q11EdgeS002G032082P02LogUp : Rat := ((989830869969 : Rat) / 1099511627776)
def q11EdgeS002G032082P02LogY : Rat := ((-6855047363 : Rat) / 130583906109)
theorem q11EdgeS002G032082P02LogK_exact : logRed q11EdgeS002G032082P02LogArgument = q11EdgeS002G032082P02LogK := by
  have hBridge1 : q11EdgeS002G032082P02LogArgument = N3.frac (91376843908484032776618647869480572194378681) (25375522585510466609490674353897242025000000) := rfl
  have hInt2 : (25375522585510466609490674353897242025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11222554065550353390997325894911026103091721 : Int) * 91376843908484032776618647869480572194378681 + (-40412234571589550165112441601624699097579630 : Int) * 25375522585510466609490674353897242025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G032082P02LogArgument.num = (91376843908484032776618647869480572194378681 : Int) ∧ q11EdgeS002G032082P02LogArgument.den = (25375522585510466609490674353897242025000000 : Nat) := N3.canonical hInt2 (11222554065550353390997325894911026103091721) (-40412234571589550165112441601624699097579630) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 91376843908484032776618647869480572194378681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (91376843908484032776618647869480572194378681 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 91376843908484032776618647869480572194378681 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25375522585510466609490674353897242025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25375522585510466609490674353897242025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25375522585510466609490674353897242025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (101502090342041866437962697415588968100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91376843908484032776618647869480572194378681 : Int) * 1 * (101502090342041866437962697415588968100000000 : Int) = (91376843908484032776618647869480572194378681 : Int) * 25375522585510466609490674353897242025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G032082P02LogArgument / pow2z (2 : Int)) = N3.frac (91376843908484032776618647869480572194378681) (101502090342041866437962697415588968100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (101502090342041866437962697415588968100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101502090342041866437962697415588968099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (91376843908484032776618647869480572194378681 : Int) * 3 ≤ (4 : Int) * 101502090342041866437962697415588968100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 131877829642715367421994846053914155816863957 rfl
  have hBridge42 : (q11EdgeS002G032082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (101502090342041866437962697415588968100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101502090342041866437962697415588968099999999 rfl
  have hInt45 : (2 : Int) * 101502090342041866437962697415588968100000000 ≤ (91376843908484032776618647869480572194378681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71126351041368365453930548777263780383136043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G032082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G032082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G032082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 91376843908484032776618647869480572194378681 : Int) - (Nat.log2 25375522585510466609490674353897242025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G032082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G032082P02LogDown_exact : rdn (q11EdgeS002G032082P02LogArgument / pow2z q11EdgeS002G032082P02LogK) = q11EdgeS002G032082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G032082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G032082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G032082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P02LogArgument = N3.frac (91376843908484032776618647869480572194378681) (25375522585510466609490674353897242025000000) := rfl
  have hInt10 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101502090342041866437962697415588968100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91376843908484032776618647869480572194378681 : Int) * 1 * (101502090342041866437962697415588968100000000 : Int) = (91376843908484032776618647869480572194378681 : Int) * 25375522585510466609490674353897242025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P02LogArgument / pow2z q11EdgeS002G032082P02LogK) = N3.frac (91376843908484032776618647869480572194378681) (101502090342041866437962697415588968100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101502090342041866437962697415588968100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (989830869968 : Int) * 101502090342041866437962697415588968100000000 ≤ (91376843908484032776618647869480572194378681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16917512957828427764364785522787802461843456 rfl
  have hInt18 : (91376843908484032776618647869480572194378681 : Int) * 1099511627776 < ((989830869968 : Int)+1) * 101502090342041866437962697415588968100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84584577384213438673597911892801165638156543 rfl
  have hBridge19 : (rdn (q11EdgeS002G032082P02LogArgument / pow2z q11EdgeS002G032082P02LogK)) = N3.frac (989830869968) 1099511627776 := root129_rdn_cert (989830869968 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G032082P02LogDown = N3.frac (61864429373) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (989830869968 : Int) * 68719476736 = (61864429373 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G032082P02LogArgument / pow2z q11EdgeS002G032082P02LogK)) = q11EdgeS002G032082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G032082P02LogUp_exact : rup (q11EdgeS002G032082P02LogArgument / pow2z q11EdgeS002G032082P02LogK) = q11EdgeS002G032082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G032082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G032082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G032082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P02LogArgument = N3.frac (91376843908484032776618647869480572194378681) (25375522585510466609490674353897242025000000) := rfl
  have hInt10 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101502090342041866437962697415588968100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91376843908484032776618647869480572194378681 : Int) * 1 * (101502090342041866437962697415588968100000000 : Int) = (91376843908484032776618647869480572194378681 : Int) * 25375522585510466609490674353897242025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P02LogArgument / pow2z q11EdgeS002G032082P02LogK) = N3.frac (91376843908484032776618647869480572194378681) (101502090342041866437962697415588968100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101502090342041866437962697415588968100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((989830869969 : Int)-1) * 101502090342041866437962697415588968100000000 < (91376843908484032776618647869480572194378681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16917512957828427764364785522787802461843455 rfl
  have hInt18 : (91376843908484032776618647869480572194378681 : Int) * 1099511627776 ≤ (989830869969 : Int) * 101502090342041866437962697415588968100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84584577384213438673597911892801165638156544 rfl
  have hBridge19 : (rup (q11EdgeS002G032082P02LogArgument / pow2z q11EdgeS002G032082P02LogK)) = N3.frac (989830869969) 1099511627776 := root129_rup_cert (989830869969 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G032082P02LogUp = N3.frac (989830869969) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (989830869969 : Int) * 1099511627776 = (989830869969 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G032082P02LogArgument / pow2z q11EdgeS002G032082P02LogK)) = q11EdgeS002G032082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G032082P02LogY_exact : logCoordinate q11EdgeS002G032082P02LogDown = q11EdgeS002G032082P02LogY := by
  have hBridge1 : q11EdgeS002G032082P02LogDown = N3.frac (61864429373) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((61864429373 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-6855047363 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS002G032082P02LogDown - (1 : Rat)) = N3.frac (-6855047363) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((61864429373 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (130583906109 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS002G032082P02LogDown + (1 : Rat)) = N3.frac (130583906109) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (130583906109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (130583906109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-6855047363 : Int) * 68719476736 * (130583906109 : Int) = (-6855047363 : Int) * 68719476736 * (130583906109 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G032082P02LogDown - (1 : Rat)) / (q11EdgeS002G032082P02LogDown + (1 : Rat))) = N3.frac (-6855047363) (130583906109) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G032082P02LogDown = ((q11EdgeS002G032082P02LogDown - (1 : Rat)) / (q11EdgeS002G032082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G032082P02LogDown = N3.frac (-6855047363) (130583906109) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G032082P02LogY = N3.frac (-6855047363) (130583906109) := rfl
  have hInt23 : (130583906109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (130583906109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-6855047363 : Int) * 130583906109 = (-6855047363 : Int) * 130583906109 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G032082P02LogDown = q11EdgeS002G032082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G032082P02LogH0 : Rat := ((555592913304711743181624613416597842537676326299952777497631165321212488627369446385102713106274064655592727533292 : Rat) / 555082177216882576234435970795354055317236537040211432520040351071675533890278187169159527678191148738943934409385)
def q11EdgeS002G032082P02LogH1 : Rat := ((10868650562146362277669776837452595244039326544007914911328385808119855946845191891590295403 : Rat) / 32552022149682011712997956576777338825310183108484990819255549717743705314917026228658359585)
def q11EdgeS002G032082P02LogH2 : Rat := ((382546749001957019431968964834471154884871061067173136612037455406432 : Rat) / 1908968058290522969799733651499787738170387672044844771103202732813785)
def q11EdgeS002G032082P02LogH3 : Rat := ((3205407571815457870520148642007630417332563815 : Rat) / 22389755271219535605015151739764222659869570397)
def q11EdgeS002G032082P02LogH4 : Rat := ((20888516327851795778068 : Rat) / 187573721881525402718691)
def q11EdgeS002G032082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G032082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G032082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G032082P02LogP1 : Rat := ((46991674348973253769 : Rat) / 17052156534684127519881)
def q11EdgeS002G032082P02LogP2 : Rat := ((2208217458119950873446570458122872705361 : Rat) / 290776042483370592272924048568366528050254161)
def q11EdgeS002G032082P02LogP3 : Rat := ((103767835683690215730646241187223922259074008305227819755609 : Rat) / 4958358592962397324155152341557890229013993953363233171696630474841)
def q11EdgeS002G032082P02LogP4 : Rat := ((4876224342345736989708519243748565995994823003295919864938619352398731118140321 : Rat) / 84550706882290939514280406692928152793013462619441534595468960305827806012771496697813921)
def q11EdgeS002G032082P02LogP5 : Rat := ((229141946348047142766118098569840378641162316408728397362745397047525307590442284051733359684119849 : Rat) / 1441771888875019678531002521546374169655159836468081642909195717069287101013709577062752019943353633088166063401)
def q11EdgeS002G032082P02LogP6 : Rat := ((10767763722477332461536518283589709132378724979129200036635639182523891551442501847183650284534430174506535744486960881 : Rat) / 24585319936404044547211226117205964737528136557857795097517046748489151305879884550342236838834313948445379107214758320099197133975281)
theorem q11EdgeS002G032082P02LogH6_exact : hsum (q11EdgeS002G032082P02LogY ^ 2) 6 0 = q11EdgeS002G032082P02LogH6 := by
  have hBridge1 : q11EdgeS002G032082P02LogY = N3.frac (-6855047363) (130583906109) := rfl
  have hInt2 : (130583906109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (130583906109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17052156534684127519881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6855047363 : Int) * (-6855047363 : Int) * (17052156534684127519881 : Int) = (46991674348973253769 : Int) * 130583906109 * 130583906109 := rfl
  have hBridge6 : (q11EdgeS002G032082P02LogY * q11EdgeS002G032082P02LogY) = N3.frac (46991674348973253769) (17052156534684127519881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P02LogY ^ 2) = (q11EdgeS002G032082P02LogY * q11EdgeS002G032082P02LogY) := pow_two q11EdgeS002G032082P02LogY
  have hBridge8 : (q11EdgeS002G032082P02LogY ^ 2) = N3.frac (46991674348973253769) (17052156534684127519881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G032082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G032082P02LogH5_exact : hsum (q11EdgeS002G032082P02LogY ^ 2) 5 1 = q11EdgeS002G032082P02LogH5 := by
  have hBridge1 : q11EdgeS002G032082P02LogY = N3.frac (-6855047363) (130583906109) := rfl
  have hInt2 : (130583906109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (130583906109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17052156534684127519881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6855047363 : Int) * (-6855047363 : Int) * (17052156534684127519881 : Int) = (46991674348973253769 : Int) * 130583906109 * 130583906109 := rfl
  have hBridge6 : (q11EdgeS002G032082P02LogY * q11EdgeS002G032082P02LogY) = N3.frac (46991674348973253769) (17052156534684127519881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P02LogY ^ 2) = (q11EdgeS002G032082P02LogY * q11EdgeS002G032082P02LogY) := pow_two q11EdgeS002G032082P02LogY
  have hBridge8 : (q11EdgeS002G032082P02LogY ^ 2) = N3.frac (46991674348973253769) (17052156534684127519881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (17052156534684127519881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46991674348973253769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 17052156534684127519881 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G032082P02LogY ^ 2) * q11EdgeS002G032082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G032082P02LogY ^ 2) * q11EdgeS002G032082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G032082P02LogY ^ 2) * q11EdgeS002G032082P02LogH6)) = q11EdgeS002G032082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P02LogY ^ 2) 5 0 q11EdgeS002G032082P02LogH6 q11EdgeS002G032082P02LogH5 q11EdgeS002G032082P02LogH6_exact hBridge32
theorem q11EdgeS002G032082P02LogH4_exact : hsum (q11EdgeS002G032082P02LogY ^ 2) 4 2 = q11EdgeS002G032082P02LogH4 := by
  have hBridge1 : q11EdgeS002G032082P02LogY = N3.frac (-6855047363) (130583906109) := rfl
  have hInt2 : (130583906109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (130583906109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17052156534684127519881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6855047363 : Int) * (-6855047363 : Int) * (17052156534684127519881 : Int) = (46991674348973253769 : Int) * 130583906109 * 130583906109 := rfl
  have hBridge6 : (q11EdgeS002G032082P02LogY * q11EdgeS002G032082P02LogY) = N3.frac (46991674348973253769) (17052156534684127519881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P02LogY ^ 2) = (q11EdgeS002G032082P02LogY * q11EdgeS002G032082P02LogY) := pow_two q11EdgeS002G032082P02LogY
  have hBridge8 : (q11EdgeS002G032082P02LogY ^ 2) = N3.frac (46991674348973253769) (17052156534684127519881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P02LogH4 = N3.frac (20888516327851795778068) (187573721881525402718691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (17052156534684127519881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (187573721881525402718691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46991674348973253769 : Int) * (1 : Int) * (187573721881525402718691 : Int) = (46991674348973253769 : Int) * 17052156534684127519881 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G032082P02LogY ^ 2) * q11EdgeS002G032082P02LogH5) = N3.frac (46991674348973253769) (187573721881525402718691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (187573721881525402718691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (187573721881525402718691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 187573721881525402718691 + (46991674348973253769 : Int) * 9) * (187573721881525402718691 : Int) = (20888516327851795778068 : Int) * 9 * 187573721881525402718691 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G032082P02LogY ^ 2) * q11EdgeS002G032082P02LogH5)) = N3.frac (20888516327851795778068) (187573721881525402718691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (187573721881525402718691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (187573721881525402718691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20888516327851795778068 : Int) * 187573721881525402718691 = (20888516327851795778068 : Int) * 187573721881525402718691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G032082P02LogY ^ 2) * q11EdgeS002G032082P02LogH5)) = q11EdgeS002G032082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P02LogY ^ 2) 4 1 q11EdgeS002G032082P02LogH5 q11EdgeS002G032082P02LogH4 q11EdgeS002G032082P02LogH5_exact hBridge32
theorem q11EdgeS002G032082P02LogH3_exact : hsum (q11EdgeS002G032082P02LogY ^ 2) 3 3 = q11EdgeS002G032082P02LogH3 := by
  have hBridge1 : q11EdgeS002G032082P02LogY = N3.frac (-6855047363) (130583906109) := rfl
  have hInt2 : (130583906109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (130583906109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17052156534684127519881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6855047363 : Int) * (-6855047363 : Int) * (17052156534684127519881 : Int) = (46991674348973253769 : Int) * 130583906109 * 130583906109 := rfl
  have hBridge6 : (q11EdgeS002G032082P02LogY * q11EdgeS002G032082P02LogY) = N3.frac (46991674348973253769) (17052156534684127519881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P02LogY ^ 2) = (q11EdgeS002G032082P02LogY * q11EdgeS002G032082P02LogY) := pow_two q11EdgeS002G032082P02LogY
  have hBridge8 : (q11EdgeS002G032082P02LogY ^ 2) = N3.frac (46991674348973253769) (17052156534684127519881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P02LogH3 = N3.frac (3205407571815457870520148642007630417332563815) (22389755271219535605015151739764222659869570397) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P02LogH4 = N3.frac (20888516327851795778068) (187573721881525402718691) := rfl
  have hInt19 : (17052156534684127519881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (187573721881525402718691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3198536467317076515002164534252031808552795771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46991674348973253769 : Int) * (20888516327851795778068 : Int) * (3198536467317076515002164534252031808552795771 : Int) = (981586356911622216854872536514086968538292 : Int) * 17052156534684127519881 * 187573721881525402718691 := rfl
  have hBridge23 : ((q11EdgeS002G032082P02LogY ^ 2) * q11EdgeS002G032082P02LogH4) = N3.frac (981586356911622216854872536514086968538292) (3198536467317076515002164534252031808552795771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3198536467317076515002164534252031808552795771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22389755271219535605015151739764222659869570397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3198536467317076515002164534252031808552795771 + (981586356911622216854872536514086968538292 : Int) * 7) * (22389755271219535605015151739764222659869570397 : Int) = (3205407571815457870520148642007630417332563815 : Int) * 7 * 3198536467317076515002164534252031808552795771 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G032082P02LogY ^ 2) * q11EdgeS002G032082P02LogH4)) = N3.frac (3205407571815457870520148642007630417332563815) (22389755271219535605015151739764222659869570397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22389755271219535605015151739764222659869570397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22389755271219535605015151739764222659869570397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3205407571815457870520148642007630417332563815 : Int) * 22389755271219535605015151739764222659869570397 = (3205407571815457870520148642007630417332563815 : Int) * 22389755271219535605015151739764222659869570397 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G032082P02LogY ^ 2) * q11EdgeS002G032082P02LogH4)) = q11EdgeS002G032082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P02LogY ^ 2) 3 2 q11EdgeS002G032082P02LogH4 q11EdgeS002G032082P02LogH3 q11EdgeS002G032082P02LogH4_exact hBridge32
theorem q11EdgeS002G032082P02LogH2_exact : hsum (q11EdgeS002G032082P02LogY ^ 2) 2 4 = q11EdgeS002G032082P02LogH2 := by
  have hBridge1 : q11EdgeS002G032082P02LogY = N3.frac (-6855047363) (130583906109) := rfl
  have hInt2 : (130583906109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (130583906109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17052156534684127519881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6855047363 : Int) * (-6855047363 : Int) * (17052156534684127519881 : Int) = (46991674348973253769 : Int) * 130583906109 * 130583906109 := rfl
  have hBridge6 : (q11EdgeS002G032082P02LogY * q11EdgeS002G032082P02LogY) = N3.frac (46991674348973253769) (17052156534684127519881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P02LogY ^ 2) = (q11EdgeS002G032082P02LogY * q11EdgeS002G032082P02LogY) := pow_two q11EdgeS002G032082P02LogY
  have hBridge8 : (q11EdgeS002G032082P02LogY ^ 2) = N3.frac (46991674348973253769) (17052156534684127519881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P02LogH2 = N3.frac (382546749001957019431968964834471154884871061067173136612037455406432) (1908968058290522969799733651499787738170387672044844771103202732813785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P02LogH3 = N3.frac (3205407571815457870520148642007630417332563815) (22389755271219535605015151739764222659869570397) := rfl
  have hInt19 : (17052156534684127519881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22389755271219535605015151739764222659869570397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (381793611658104593959946730299957547634077534408968954220640546562757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46991674348973253769 : Int) * (3205407571815457870520148642007630417332563815 : Int) * (381793611658104593959946730299957547634077534408968954220640546562757 : Int) = (150627468770485094404446906902721450158705331640836478279381768735 : Int) * 17052156534684127519881 * 22389755271219535605015151739764222659869570397 := rfl
  have hBridge23 : ((q11EdgeS002G032082P02LogY ^ 2) * q11EdgeS002G032082P02LogH3) = N3.frac (150627468770485094404446906902721450158705331640836478279381768735) (381793611658104593959946730299957547634077534408968954220640546562757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (381793611658104593959946730299957547634077534408968954220640546562757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1908968058290522969799733651499787738170387672044844771103202732813785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 381793611658104593959946730299957547634077534408968954220640546562757 + (150627468770485094404446906902721450158705331640836478279381768735 : Int) * 5) * (1908968058290522969799733651499787738170387672044844771103202732813785 : Int) = (382546749001957019431968964834471154884871061067173136612037455406432 : Int) * 5 * 381793611658104593959946730299957547634077534408968954220640546562757 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G032082P02LogY ^ 2) * q11EdgeS002G032082P02LogH3)) = N3.frac (382546749001957019431968964834471154884871061067173136612037455406432) (1908968058290522969799733651499787738170387672044844771103202732813785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1908968058290522969799733651499787738170387672044844771103202732813785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1908968058290522969799733651499787738170387672044844771103202732813785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (382546749001957019431968964834471154884871061067173136612037455406432 : Int) * 1908968058290522969799733651499787738170387672044844771103202732813785 = (382546749001957019431968964834471154884871061067173136612037455406432 : Int) * 1908968058290522969799733651499787738170387672044844771103202732813785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G032082P02LogY ^ 2) * q11EdgeS002G032082P02LogH3)) = q11EdgeS002G032082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P02LogY ^ 2) 2 3 q11EdgeS002G032082P02LogH3 q11EdgeS002G032082P02LogH2 q11EdgeS002G032082P02LogH3_exact hBridge32
theorem q11EdgeS002G032082P02LogH1_exact : hsum (q11EdgeS002G032082P02LogY ^ 2) 1 5 = q11EdgeS002G032082P02LogH1 := by
  have hBridge1 : q11EdgeS002G032082P02LogY = N3.frac (-6855047363) (130583906109) := rfl
  have hInt2 : (130583906109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (130583906109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17052156534684127519881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6855047363 : Int) * (-6855047363 : Int) * (17052156534684127519881 : Int) = (46991674348973253769 : Int) * 130583906109 * 130583906109 := rfl
  have hBridge6 : (q11EdgeS002G032082P02LogY * q11EdgeS002G032082P02LogY) = N3.frac (46991674348973253769) (17052156534684127519881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P02LogY ^ 2) = (q11EdgeS002G032082P02LogY * q11EdgeS002G032082P02LogY) := pow_two q11EdgeS002G032082P02LogY
  have hBridge8 : (q11EdgeS002G032082P02LogY ^ 2) = N3.frac (46991674348973253769) (17052156534684127519881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P02LogH1 = N3.frac (10868650562146362277669776837452595244039326544007914911328385808119855946845191891590295403) (32552022149682011712997956576777338825310183108484990819255549717743705314917026228658359585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P02LogH2 = N3.frac (382546749001957019431968964834471154884871061067173136612037455406432) (1908968058290522969799733651499787738170387672044844771103202732813785) := rfl
  have hInt19 : (17052156534684127519881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1908968058290522969799733651499787738170387672044844771103202732813785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32552022149682011712997956576777338825310183108484990819255549717743705314917026228658359585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46991674348973253769 : Int) * (382546749001957019431968964834471154884871061067173136612037455406432 : Int) * (32552022149682011712997956576777338825310183108484990819255549717743705314917026228658359585 : Int) = (17976512252358373337124645193482302269265507846251304909869235538620841872849815370842208 : Int) * 17052156534684127519881 * 1908968058290522969799733651499787738170387672044844771103202732813785 := rfl
  have hBridge23 : ((q11EdgeS002G032082P02LogY ^ 2) * q11EdgeS002G032082P02LogH2) = N3.frac (17976512252358373337124645193482302269265507846251304909869235538620841872849815370842208) (32552022149682011712997956576777338825310183108484990819255549717743705314917026228658359585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32552022149682011712997956576777338825310183108484990819255549717743705314917026228658359585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32552022149682011712997956576777338825310183108484990819255549717743705314917026228658359585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 32552022149682011712997956576777338825310183108484990819255549717743705314917026228658359585 + (17976512252358373337124645193482302269265507846251304909869235538620841872849815370842208 : Int) * 3) * (32552022149682011712997956576777338825310183108484990819255549717743705314917026228658359585 : Int) = (10868650562146362277669776837452595244039326544007914911328385808119855946845191891590295403 : Int) * 3 * 32552022149682011712997956576777338825310183108484990819255549717743705314917026228658359585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G032082P02LogY ^ 2) * q11EdgeS002G032082P02LogH2)) = N3.frac (10868650562146362277669776837452595244039326544007914911328385808119855946845191891590295403) (32552022149682011712997956576777338825310183108484990819255549717743705314917026228658359585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32552022149682011712997956576777338825310183108484990819255549717743705314917026228658359585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32552022149682011712997956576777338825310183108484990819255549717743705314917026228658359585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10868650562146362277669776837452595244039326544007914911328385808119855946845191891590295403 : Int) * 32552022149682011712997956576777338825310183108484990819255549717743705314917026228658359585 = (10868650562146362277669776837452595244039326544007914911328385808119855946845191891590295403 : Int) * 32552022149682011712997956576777338825310183108484990819255549717743705314917026228658359585 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G032082P02LogY ^ 2) * q11EdgeS002G032082P02LogH2)) = q11EdgeS002G032082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P02LogY ^ 2) 1 4 q11EdgeS002G032082P02LogH2 q11EdgeS002G032082P02LogH1 q11EdgeS002G032082P02LogH2_exact hBridge32
theorem q11EdgeS002G032082P02LogH0_exact : hsum (q11EdgeS002G032082P02LogY ^ 2) 0 6 = q11EdgeS002G032082P02LogH0 := by
  have hBridge1 : q11EdgeS002G032082P02LogY = N3.frac (-6855047363) (130583906109) := rfl
  have hInt2 : (130583906109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (130583906109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17052156534684127519881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6855047363 : Int) * (-6855047363 : Int) * (17052156534684127519881 : Int) = (46991674348973253769 : Int) * 130583906109 * 130583906109 := rfl
  have hBridge6 : (q11EdgeS002G032082P02LogY * q11EdgeS002G032082P02LogY) = N3.frac (46991674348973253769) (17052156534684127519881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P02LogY ^ 2) = (q11EdgeS002G032082P02LogY * q11EdgeS002G032082P02LogY) := pow_two q11EdgeS002G032082P02LogY
  have hBridge8 : (q11EdgeS002G032082P02LogY ^ 2) = N3.frac (46991674348973253769) (17052156534684127519881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P02LogH0 = N3.frac (555592913304711743181624613416597842537676326299952777497631165321212488627369446385102713106274064655592727533292) (555082177216882576234435970795354055317236537040211432520040351071675533890278187169159527678191148738943934409385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P02LogH1 = N3.frac (10868650562146362277669776837452595244039326544007914911328385808119855946845191891590295403) (32552022149682011712997956576777338825310183108484990819255549717743705314917026228658359585) := rfl
  have hInt19 : (17052156534684127519881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32552022149682011712997956576777338825310183108484990819255549717743705314917026228658359585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (555082177216882576234435970795354055317236537040211432520040351071675533890278187169159527678191148738943934409385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (46991674348973253769 : Int) * (10868650562146362277669776837452595244039326544007914911328385808119855946845191891590295403 : Int) * (555082177216882576234435970795354055317236537040211432520040351071675533890278187169159527678191148738943934409385 : Int) = (510736087829166947188642621243787220439789259741344977590814249536954737091259215943185428082915916648793123907 : Int) * 17052156534684127519881 * 32552022149682011712997956576777338825310183108484990819255549717743705314917026228658359585 := rfl
  have hBridge23 : ((q11EdgeS002G032082P02LogY ^ 2) * q11EdgeS002G032082P02LogH1) = N3.frac (510736087829166947188642621243787220439789259741344977590814249536954737091259215943185428082915916648793123907) (555082177216882576234435970795354055317236537040211432520040351071675533890278187169159527678191148738943934409385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (555082177216882576234435970795354055317236537040211432520040351071675533890278187169159527678191148738943934409385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (555082177216882576234435970795354055317236537040211432520040351071675533890278187169159527678191148738943934409385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 555082177216882576234435970795354055317236537040211432520040351071675533890278187169159527678191148738943934409385 + (510736087829166947188642621243787220439789259741344977590814249536954737091259215943185428082915916648793123907 : Int) * 1) * (555082177216882576234435970795354055317236537040211432520040351071675533890278187169159527678191148738943934409385 : Int) = (555592913304711743181624613416597842537676326299952777497631165321212488627369446385102713106274064655592727533292 : Int) * 1 * 555082177216882576234435970795354055317236537040211432520040351071675533890278187169159527678191148738943934409385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G032082P02LogY ^ 2) * q11EdgeS002G032082P02LogH1)) = N3.frac (555592913304711743181624613416597842537676326299952777497631165321212488627369446385102713106274064655592727533292) (555082177216882576234435970795354055317236537040211432520040351071675533890278187169159527678191148738943934409385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (555082177216882576234435970795354055317236537040211432520040351071675533890278187169159527678191148738943934409385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (555082177216882576234435970795354055317236537040211432520040351071675533890278187169159527678191148738943934409385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (555592913304711743181624613416597842537676326299952777497631165321212488627369446385102713106274064655592727533292 : Int) * 555082177216882576234435970795354055317236537040211432520040351071675533890278187169159527678191148738943934409385 = (555592913304711743181624613416597842537676326299952777497631165321212488627369446385102713106274064655592727533292 : Int) * 555082177216882576234435970795354055317236537040211432520040351071675533890278187169159527678191148738943934409385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G032082P02LogY ^ 2) * q11EdgeS002G032082P02LogH1)) = q11EdgeS002G032082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P02LogY ^ 2) 0 5 q11EdgeS002G032082P02LogH1 q11EdgeS002G032082P02LogH0 q11EdgeS002G032082P02LogH1_exact hBridge32
theorem q11EdgeS002G032082P02LogP0_exact : (q11EdgeS002G032082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G032082P02LogP0 := by
  have hBridge1 : q11EdgeS002G032082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G032082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G032082P02LogP1_exact : (q11EdgeS002G032082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G032082P02LogP1 := by
  have hBridge1 : q11EdgeS002G032082P02LogP1 = N3.frac (46991674348973253769) (17052156534684127519881) := rfl
  have hBridge2 : q11EdgeS002G032082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G032082P02LogY = N3.frac (-6855047363) (130583906109) := rfl
  have hInt4 : (130583906109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (130583906109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17052156534684127519881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6855047363 : Int) * (-6855047363 : Int) * (17052156534684127519881 : Int) = (46991674348973253769 : Int) * 130583906109 * 130583906109 := rfl
  have hBridge8 : (q11EdgeS002G032082P02LogY * q11EdgeS002G032082P02LogY) = N3.frac (46991674348973253769) (17052156534684127519881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P02LogY ^ 2) = (q11EdgeS002G032082P02LogY * q11EdgeS002G032082P02LogY) := pow_two q11EdgeS002G032082P02LogY
  have hBridge10 : (q11EdgeS002G032082P02LogY ^ 2) = N3.frac (46991674348973253769) (17052156534684127519881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17052156534684127519881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17052156534684127519881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (46991674348973253769 : Int) * (17052156534684127519881 : Int) = (46991674348973253769 : Int) * 1 * 17052156534684127519881 := rfl
  have hBridge15 : (q11EdgeS002G032082P02LogP0 * (q11EdgeS002G032082P02LogY ^ 2)) = N3.frac (46991674348973253769) (17052156534684127519881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17052156534684127519881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17052156534684127519881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46991674348973253769 : Int) * 17052156534684127519881 = (46991674348973253769 : Int) * 17052156534684127519881 := rfl
  have hBridge19 : (q11EdgeS002G032082P02LogP0 * (q11EdgeS002G032082P02LogY ^ 2)) = q11EdgeS002G032082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P02LogY ^ 2) 0 q11EdgeS002G032082P02LogP0 q11EdgeS002G032082P02LogP1 q11EdgeS002G032082P02LogP0_exact hBridge19
theorem q11EdgeS002G032082P02LogP2_exact : (q11EdgeS002G032082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G032082P02LogP2 := by
  have hBridge1 : q11EdgeS002G032082P02LogP2 = N3.frac (2208217458119950873446570458122872705361) (290776042483370592272924048568366528050254161) := rfl
  have hBridge2 : q11EdgeS002G032082P02LogP1 = N3.frac (46991674348973253769) (17052156534684127519881) := rfl
  have hBridge3 : q11EdgeS002G032082P02LogY = N3.frac (-6855047363) (130583906109) := rfl
  have hInt4 : (130583906109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (130583906109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17052156534684127519881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6855047363 : Int) * (-6855047363 : Int) * (17052156534684127519881 : Int) = (46991674348973253769 : Int) * 130583906109 * 130583906109 := rfl
  have hBridge8 : (q11EdgeS002G032082P02LogY * q11EdgeS002G032082P02LogY) = N3.frac (46991674348973253769) (17052156534684127519881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P02LogY ^ 2) = (q11EdgeS002G032082P02LogY * q11EdgeS002G032082P02LogY) := pow_two q11EdgeS002G032082P02LogY
  have hBridge10 : (q11EdgeS002G032082P02LogY ^ 2) = N3.frac (46991674348973253769) (17052156534684127519881) := hBridge9.trans hBridge8
  have hInt11 : (17052156534684127519881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17052156534684127519881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (290776042483370592272924048568366528050254161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46991674348973253769 : Int) * (46991674348973253769 : Int) * (290776042483370592272924048568366528050254161 : Int) = (2208217458119950873446570458122872705361 : Int) * 17052156534684127519881 * 17052156534684127519881 := rfl
  have hBridge15 : (q11EdgeS002G032082P02LogP1 * (q11EdgeS002G032082P02LogY ^ 2)) = N3.frac (2208217458119950873446570458122872705361) (290776042483370592272924048568366528050254161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (290776042483370592272924048568366528050254161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (290776042483370592272924048568366528050254161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2208217458119950873446570458122872705361 : Int) * 290776042483370592272924048568366528050254161 = (2208217458119950873446570458122872705361 : Int) * 290776042483370592272924048568366528050254161 := rfl
  have hBridge19 : (q11EdgeS002G032082P02LogP1 * (q11EdgeS002G032082P02LogY ^ 2)) = q11EdgeS002G032082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P02LogY ^ 2) 1 q11EdgeS002G032082P02LogP1 q11EdgeS002G032082P02LogP2 q11EdgeS002G032082P02LogP1_exact hBridge19
theorem q11EdgeS002G032082P02LogP3_exact : (q11EdgeS002G032082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G032082P02LogP3 := by
  have hBridge1 : q11EdgeS002G032082P02LogP3 = N3.frac (103767835683690215730646241187223922259074008305227819755609) (4958358592962397324155152341557890229013993953363233171696630474841) := rfl
  have hBridge2 : q11EdgeS002G032082P02LogP2 = N3.frac (2208217458119950873446570458122872705361) (290776042483370592272924048568366528050254161) := rfl
  have hBridge3 : q11EdgeS002G032082P02LogY = N3.frac (-6855047363) (130583906109) := rfl
  have hInt4 : (130583906109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (130583906109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17052156534684127519881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6855047363 : Int) * (-6855047363 : Int) * (17052156534684127519881 : Int) = (46991674348973253769 : Int) * 130583906109 * 130583906109 := rfl
  have hBridge8 : (q11EdgeS002G032082P02LogY * q11EdgeS002G032082P02LogY) = N3.frac (46991674348973253769) (17052156534684127519881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P02LogY ^ 2) = (q11EdgeS002G032082P02LogY * q11EdgeS002G032082P02LogY) := pow_two q11EdgeS002G032082P02LogY
  have hBridge10 : (q11EdgeS002G032082P02LogY ^ 2) = N3.frac (46991674348973253769) (17052156534684127519881) := hBridge9.trans hBridge8
  have hInt11 : (290776042483370592272924048568366528050254161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17052156534684127519881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4958358592962397324155152341557890229013993953363233171696630474841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2208217458119950873446570458122872705361 : Int) * (46991674348973253769 : Int) * (4958358592962397324155152341557890229013993953363233171696630474841 : Int) = (103767835683690215730646241187223922259074008305227819755609 : Int) * 290776042483370592272924048568366528050254161 * 17052156534684127519881 := rfl
  have hBridge15 : (q11EdgeS002G032082P02LogP2 * (q11EdgeS002G032082P02LogY ^ 2)) = N3.frac (103767835683690215730646241187223922259074008305227819755609) (4958358592962397324155152341557890229013993953363233171696630474841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4958358592962397324155152341557890229013993953363233171696630474841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4958358592962397324155152341557890229013993953363233171696630474841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (103767835683690215730646241187223922259074008305227819755609 : Int) * 4958358592962397324155152341557890229013993953363233171696630474841 = (103767835683690215730646241187223922259074008305227819755609 : Int) * 4958358592962397324155152341557890229013993953363233171696630474841 := rfl
  have hBridge19 : (q11EdgeS002G032082P02LogP2 * (q11EdgeS002G032082P02LogY ^ 2)) = q11EdgeS002G032082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P02LogY ^ 2) 2 q11EdgeS002G032082P02LogP2 q11EdgeS002G032082P02LogP3 q11EdgeS002G032082P02LogP2_exact hBridge19
theorem q11EdgeS002G032082P02LogP4_exact : (q11EdgeS002G032082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G032082P02LogP4 := by
  have hBridge1 : q11EdgeS002G032082P02LogP4 = N3.frac (4876224342345736989708519243748565995994823003295919864938619352398731118140321) (84550706882290939514280406692928152793013462619441534595468960305827806012771496697813921) := rfl
  have hBridge2 : q11EdgeS002G032082P02LogP3 = N3.frac (103767835683690215730646241187223922259074008305227819755609) (4958358592962397324155152341557890229013993953363233171696630474841) := rfl
  have hBridge3 : q11EdgeS002G032082P02LogY = N3.frac (-6855047363) (130583906109) := rfl
  have hInt4 : (130583906109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (130583906109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17052156534684127519881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6855047363 : Int) * (-6855047363 : Int) * (17052156534684127519881 : Int) = (46991674348973253769 : Int) * 130583906109 * 130583906109 := rfl
  have hBridge8 : (q11EdgeS002G032082P02LogY * q11EdgeS002G032082P02LogY) = N3.frac (46991674348973253769) (17052156534684127519881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P02LogY ^ 2) = (q11EdgeS002G032082P02LogY * q11EdgeS002G032082P02LogY) := pow_two q11EdgeS002G032082P02LogY
  have hBridge10 : (q11EdgeS002G032082P02LogY ^ 2) = N3.frac (46991674348973253769) (17052156534684127519881) := hBridge9.trans hBridge8
  have hInt11 : (4958358592962397324155152341557890229013993953363233171696630474841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17052156534684127519881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (84550706882290939514280406692928152793013462619441534595468960305827806012771496697813921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (103767835683690215730646241187223922259074008305227819755609 : Int) * (46991674348973253769 : Int) * (84550706882290939514280406692928152793013462619441534595468960305827806012771496697813921 : Int) = (4876224342345736989708519243748565995994823003295919864938619352398731118140321 : Int) * 4958358592962397324155152341557890229013993953363233171696630474841 * 17052156534684127519881 := rfl
  have hBridge15 : (q11EdgeS002G032082P02LogP3 * (q11EdgeS002G032082P02LogY ^ 2)) = N3.frac (4876224342345736989708519243748565995994823003295919864938619352398731118140321) (84550706882290939514280406692928152793013462619441534595468960305827806012771496697813921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (84550706882290939514280406692928152793013462619441534595468960305827806012771496697813921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (84550706882290939514280406692928152793013462619441534595468960305827806012771496697813921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4876224342345736989708519243748565995994823003295919864938619352398731118140321 : Int) * 84550706882290939514280406692928152793013462619441534595468960305827806012771496697813921 = (4876224342345736989708519243748565995994823003295919864938619352398731118140321 : Int) * 84550706882290939514280406692928152793013462619441534595468960305827806012771496697813921 := rfl
  have hBridge19 : (q11EdgeS002G032082P02LogP3 * (q11EdgeS002G032082P02LogY ^ 2)) = q11EdgeS002G032082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P02LogY ^ 2) 3 q11EdgeS002G032082P02LogP3 q11EdgeS002G032082P02LogP4 q11EdgeS002G032082P02LogP3_exact hBridge19
theorem q11EdgeS002G032082P02LogP5_exact : (q11EdgeS002G032082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G032082P02LogP5 := by
  have hBridge1 : q11EdgeS002G032082P02LogP5 = N3.frac (229141946348047142766118098569840378641162316408728397362745397047525307590442284051733359684119849) (1441771888875019678531002521546374169655159836468081642909195717069287101013709577062752019943353633088166063401) := rfl
  have hBridge2 : q11EdgeS002G032082P02LogP4 = N3.frac (4876224342345736989708519243748565995994823003295919864938619352398731118140321) (84550706882290939514280406692928152793013462619441534595468960305827806012771496697813921) := rfl
  have hBridge3 : q11EdgeS002G032082P02LogY = N3.frac (-6855047363) (130583906109) := rfl
  have hInt4 : (130583906109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (130583906109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17052156534684127519881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6855047363 : Int) * (-6855047363 : Int) * (17052156534684127519881 : Int) = (46991674348973253769 : Int) * 130583906109 * 130583906109 := rfl
  have hBridge8 : (q11EdgeS002G032082P02LogY * q11EdgeS002G032082P02LogY) = N3.frac (46991674348973253769) (17052156534684127519881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P02LogY ^ 2) = (q11EdgeS002G032082P02LogY * q11EdgeS002G032082P02LogY) := pow_two q11EdgeS002G032082P02LogY
  have hBridge10 : (q11EdgeS002G032082P02LogY ^ 2) = N3.frac (46991674348973253769) (17052156534684127519881) := hBridge9.trans hBridge8
  have hInt11 : (84550706882290939514280406692928152793013462619441534595468960305827806012771496697813921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17052156534684127519881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1441771888875019678531002521546374169655159836468081642909195717069287101013709577062752019943353633088166063401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4876224342345736989708519243748565995994823003295919864938619352398731118140321 : Int) * (46991674348973253769 : Int) * (1441771888875019678531002521546374169655159836468081642909195717069287101013709577062752019943353633088166063401 : Int) = (229141946348047142766118098569840378641162316408728397362745397047525307590442284051733359684119849 : Int) * 84550706882290939514280406692928152793013462619441534595468960305827806012771496697813921 * 17052156534684127519881 := rfl
  have hBridge15 : (q11EdgeS002G032082P02LogP4 * (q11EdgeS002G032082P02LogY ^ 2)) = N3.frac (229141946348047142766118098569840378641162316408728397362745397047525307590442284051733359684119849) (1441771888875019678531002521546374169655159836468081642909195717069287101013709577062752019943353633088166063401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1441771888875019678531002521546374169655159836468081642909195717069287101013709577062752019943353633088166063401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1441771888875019678531002521546374169655159836468081642909195717069287101013709577062752019943353633088166063401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (229141946348047142766118098569840378641162316408728397362745397047525307590442284051733359684119849 : Int) * 1441771888875019678531002521546374169655159836468081642909195717069287101013709577062752019943353633088166063401 = (229141946348047142766118098569840378641162316408728397362745397047525307590442284051733359684119849 : Int) * 1441771888875019678531002521546374169655159836468081642909195717069287101013709577062752019943353633088166063401 := rfl
  have hBridge19 : (q11EdgeS002G032082P02LogP4 * (q11EdgeS002G032082P02LogY ^ 2)) = q11EdgeS002G032082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P02LogY ^ 2) 4 q11EdgeS002G032082P02LogP4 q11EdgeS002G032082P02LogP5 q11EdgeS002G032082P02LogP4_exact hBridge19
theorem q11EdgeS002G032082P02LogP6_exact : (q11EdgeS002G032082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G032082P02LogP6 := by
  have hBridge1 : q11EdgeS002G032082P02LogP6 = N3.frac (10767763722477332461536518283589709132378724979129200036635639182523891551442501847183650284534430174506535744486960881) (24585319936404044547211226117205964737528136557857795097517046748489151305879884550342236838834313948445379107214758320099197133975281) := rfl
  have hBridge2 : q11EdgeS002G032082P02LogP5 = N3.frac (229141946348047142766118098569840378641162316408728397362745397047525307590442284051733359684119849) (1441771888875019678531002521546374169655159836468081642909195717069287101013709577062752019943353633088166063401) := rfl
  have hBridge3 : q11EdgeS002G032082P02LogY = N3.frac (-6855047363) (130583906109) := rfl
  have hInt4 : (130583906109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (130583906109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17052156534684127519881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6855047363 : Int) * (-6855047363 : Int) * (17052156534684127519881 : Int) = (46991674348973253769 : Int) * 130583906109 * 130583906109 := rfl
  have hBridge8 : (q11EdgeS002G032082P02LogY * q11EdgeS002G032082P02LogY) = N3.frac (46991674348973253769) (17052156534684127519881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P02LogY ^ 2) = (q11EdgeS002G032082P02LogY * q11EdgeS002G032082P02LogY) := pow_two q11EdgeS002G032082P02LogY
  have hBridge10 : (q11EdgeS002G032082P02LogY ^ 2) = N3.frac (46991674348973253769) (17052156534684127519881) := hBridge9.trans hBridge8
  have hInt11 : (1441771888875019678531002521546374169655159836468081642909195717069287101013709577062752019943353633088166063401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17052156534684127519881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24585319936404044547211226117205964737528136557857795097517046748489151305879884550342236838834313948445379107214758320099197133975281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (229141946348047142766118098569840378641162316408728397362745397047525307590442284051733359684119849 : Int) * (46991674348973253769 : Int) * (24585319936404044547211226117205964737528136557857795097517046748489151305879884550342236838834313948445379107214758320099197133975281 : Int) = (10767763722477332461536518283589709132378724979129200036635639182523891551442501847183650284534430174506535744486960881 : Int) * 1441771888875019678531002521546374169655159836468081642909195717069287101013709577062752019943353633088166063401 * 17052156534684127519881 := rfl
  have hBridge15 : (q11EdgeS002G032082P02LogP5 * (q11EdgeS002G032082P02LogY ^ 2)) = N3.frac (10767763722477332461536518283589709132378724979129200036635639182523891551442501847183650284534430174506535744486960881) (24585319936404044547211226117205964737528136557857795097517046748489151305879884550342236838834313948445379107214758320099197133975281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24585319936404044547211226117205964737528136557857795097517046748489151305879884550342236838834313948445379107214758320099197133975281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24585319936404044547211226117205964737528136557857795097517046748489151305879884550342236838834313948445379107214758320099197133975281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10767763722477332461536518283589709132378724979129200036635639182523891551442501847183650284534430174506535744486960881 : Int) * 24585319936404044547211226117205964737528136557857795097517046748489151305879884550342236838834313948445379107214758320099197133975281 = (10767763722477332461536518283589709132378724979129200036635639182523891551442501847183650284534430174506535744486960881 : Int) * 24585319936404044547211226117205964737528136557857795097517046748489151305879884550342236838834313948445379107214758320099197133975281 := rfl
  have hBridge19 : (q11EdgeS002G032082P02LogP5 * (q11EdgeS002G032082P02LogY ^ 2)) = q11EdgeS002G032082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P02LogY ^ 2) 5 q11EdgeS002G032082P02LogP5 q11EdgeS002G032082P02LogP6 q11EdgeS002G032082P02LogP5_exact hBridge19
def q11EdgeS002G032082P02LogPositive : QI := ⟨((352175516605 : Rat) / 274877906944), ((1408702066423 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G032082P02LogPositive_exact : logPos q11EdgeS002G032082P02LogArgument q11EdgeS002G032082P02LogK = q11EdgeS002G032082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G032082P02LogArgument q11EdgeS002G032082P02LogK q11EdgeS002G032082P02LogDown q11EdgeS002G032082P02LogUp q11EdgeS002G032082P02LogY q11EdgeS002G032082P02LogH0 q11EdgeS002G032082P02LogP6 q11EdgeS002G032082P02LogPositive
    q11EdgeS002G032082P02LogDown_exact q11EdgeS002G032082P02LogUp_exact q11EdgeS002G032082P02LogY_exact q11EdgeS002G032082P02LogH0_exact q11EdgeS002G032082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P02LogDown = N3.frac (61864429373) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G032082P02LogUp = N3.frac (989830869969) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G032082P02LogY = N3.frac (-6855047363) (130583906109) := rfl
  have hBridge7 : q11EdgeS002G032082P02LogH0 = N3.frac (555592913304711743181624613416597842537676326299952777497631165321212488627369446385102713106274064655592727533292) (555082177216882576234435970795354055317236537040211432520040351071675533890278187169159527678191148738943934409385) := rfl
  have hBridge8 : q11EdgeS002G032082P02LogP6 = N3.frac (10767763722477332461536518283589709132378724979129200036635639182523891551442501847183650284534430174506535744486960881) (24585319936404044547211226117205964737528136557857795097517046748489151305879884550342236838834313948445379107214758320099197133975281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (61864429373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61864429372 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G032082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (130583906109 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130583906108 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-6855047363 : Int) * 1 < (0 : Int) * 130583906109 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6855047362 rfl
  have hBridge16 : q11EdgeS002G032082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G032082P02LogY) = N3.frac (6855047363) (130583906109) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-6855047363) (130583906109))
  have hInt18 : (130583906109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (555082177216882576234435970795354055317236537040211432520040351071675533890278187169159527678191148738943934409385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (72484798912468693264675621582912780012958408162203270461705338465235075446840534301188256262771699733881108482730185208432965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-6855047363 : Int) * (555592913304711743181624613416597842537676326299952777497631165321212488627369446385102713106274064655592727533292 : Int) * (72484798912468693264675621582912780012958408162203270461705338465235075446840534301188256262771699733881108482730185208432965 : Int) = (-3808615735250951850572329036257343460919387328750018834409662258581794718127716413068968235963309565672612430079070819308996 : Int) * 130583906109 * 555082177216882576234435970795354055317236537040211432520040351071675533890278187169159527678191148738943934409385 := rfl
  have hBridge22 : (q11EdgeS002G032082P02LogY * q11EdgeS002G032082P02LogH0) = N3.frac (-3808615735250951850572329036257343460919387328750018834409662258581794718127716413068968235963309565672612430079070819308996) (72484798912468693264675621582912780012958408162203270461705338465235075446840534301188256262771699733881108482730185208432965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (72484798912468693264675621582912780012958408162203270461705338465235075446840534301188256262771699733881108482730185208432965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72484798912468693264675621582912780012958408162203270461705338465235075446840534301188256262771699733881108482730185208432965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3808615735250951850572329036257343460919387328750018834409662258581794718127716413068968235963309565672612430079070819308996 : Int) * (72484798912468693264675621582912780012958408162203270461705338465235075446840534301188256262771699733881108482730185208432965 : Int) = (-7617231470501903701144658072514686921838774657500037668819324517163589436255432826137936471926619131345224860158141638617992 : Int) * 1 * 72484798912468693264675621582912780012958408162203270461705338465235075446840534301188256262771699733881108482730185208432965 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G032082P02LogY * q11EdgeS002G032082P02LogH0)) = N3.frac (-7617231470501903701144658072514686921838774657500037668819324517163589436255432826137936471926619131345224860158141638617992) (72484798912468693264675621582912780012958408162203270461705338465235075446840534301188256262771699733881108482730185208432965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (130583906109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (24585319936404044547211226117205964737528136557857795097517046748489151305879884550342236838834313948445379107214758320099197133975281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3210447110235111604240884169079992328700139013017032761187926531631671071732113583753650339179381017651220451851442244970960126109309988030891629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6855047363 : Int) * (10767763722477332461536518283589709132378724979129200036635639182523891551442501847183650284534430174506535744486960881 : Int) * (3210447110235111604240884169079992328700139013017032761187926531631671071732113583753650339179381017651220451851442244970960126109309988030891629 : Int) = (73813530311175301717730208588122921761849796585481852747438641769979878464213901133658910859711945250458657681510582975183206803 : Int) * 130583906109 * 24585319936404044547211226117205964737528136557857795097517046748489151305879884550342236838834313948445379107214758320099197133975281 := rfl
  have hBridge32 : ((-q11EdgeS002G032082P02LogY) * q11EdgeS002G032082P02LogP6) = N3.frac (73813530311175301717730208588122921761849796585481852747438641769979878464213901133658910859711945250458657681510582975183206803) (3210447110235111604240884169079992328700139013017032761187926531631671071732113583753650339179381017651220451851442244970960126109309988030891629) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (130583906109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (130583906109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (17052156534684127519881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-6855047363 : Int) * (-6855047363 : Int) * (17052156534684127519881 : Int) = (46991674348973253769 : Int) * 130583906109 * 130583906109 := rfl
  have hBridge37 : (q11EdgeS002G032082P02LogY * q11EdgeS002G032082P02LogY) = N3.frac (46991674348973253769) (17052156534684127519881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G032082P02LogY ^ 2) = (q11EdgeS002G032082P02LogY * q11EdgeS002G032082P02LogY) := pow_two q11EdgeS002G032082P02LogY
  have hBridge39 : (q11EdgeS002G032082P02LogY ^ 2) = N3.frac (46991674348973253769) (17052156534684127519881) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (17052156534684127519881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (17052156534684127519881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 17052156534684127519881 - (46991674348973253769 : Int) * 1) * (17052156534684127519881 : Int) = (17005164860335154266112 : Int) * 1 * 17052156534684127519881 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G032082P02LogY ^ 2)) = N3.frac (17005164860335154266112) (17052156534684127519881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3210447110235111604240884169079992328700139013017032761187926531631671071732113583753650339179381017651220451851442244970960126109309988030891629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (17052156534684127519881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3201599884090317995164584155994036307653582409522038992649482039251898536990571111841916834771867395621736660362813015539549415930524904254865408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (17005164860335154266112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (73813530311175301717730208588122921761849796585481852747438641769979878464213901133658910859711945250458657681510582975183206803 : Int) * 17052156534684127519881 * (3201599884090317995164584155994036307653582409522038992649482039251898536990571111841916834771867395621736660362813015539549415930524904254865408 : Int) = (73813530311175301717730208588122921761849796585481852747438641769979878464213901133658910859711945250458657681510582975183206803 : Int) * 3210447110235111604240884169079992328700139013017032761187926531631671071732113583753650339179381017651220451851442244970960126109309988030891629 * (17005164860335154266112 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G032082P02LogY) * q11EdgeS002G032082P02LogP6) / ((1 : Rat) - (q11EdgeS002G032082P02LogY ^ 2))) = N3.frac (73813530311175301717730208588122921761849796585481852747438641769979878464213901133658910859711945250458657681510582975183206803) (3201599884090317995164584155994036307653582409522038992649482039251898536990571111841916834771867395621736660362813015539549415930524904254865408) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3201599884090317995164584155994036307653582409522038992649482039251898536990571111841916834771867395621736660362813015539549415930524904254865408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1600799942045158997582292077997018153826791204761019496324741019625949268495285555920958417385933697810868330181406507769774707965262452127432704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (73813530311175301717730208588122921761849796585481852747438641769979878464213901133658910859711945250458657681510582975183206803 : Int) * (1600799942045158997582292077997018153826791204761019496324741019625949268495285555920958417385933697810868330181406507769774707965262452127432704 : Int) = (73813530311175301717730208588122921761849796585481852747438641769979878464213901133658910859711945250458657681510582975183206803 : Int) * 1 * 3201599884090317995164584155994036307653582409522038992649482039251898536990571111841916834771867395621736660362813015539549415930524904254865408 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G032082P02LogY) * q11EdgeS002G032082P02LogP6) / ((1 : Rat) - (q11EdgeS002G032082P02LogY ^ 2)))) = N3.frac (73813530311175301717730208588122921761849796585481852747438641769979878464213901133658910859711945250458657681510582975183206803) (1600799942045158997582292077997018153826791204761019496324741019625949268495285555920958417385933697810868330181406507769774707965262452127432704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G032082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G032082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G032082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G032082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((989830869969 : Int) * 68719476736 - (61864429373 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS002G032082P02LogUp - q11EdgeS002G032082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (989830869968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (61864429373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (989830869968 : Int) = (1 : Int) * 1099511627776 * (61864429373 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G032082P02LogUp - q11EdgeS002G032082P02LogDown) / q11EdgeS002G032082P02LogDown) = N3.frac (1) (989830869968) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (72484798912468693264675621582912780012958408162203270461705338465235075446840534301188256262771699733881108482730185208432965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1600799942045158997582292077997018153826791204761019496324741019625949268495285555920958417385933697810868330181406507769774707965262452127432704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (616307977687386214069182450028851989223314613832992506085025292555990468370684939029568990693584473657184307119841505491363262566626044069061591040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-7617231470501903701144658072514686921838774657500037668819324517163589436255432826137936471926619131345224860158141638617992 : Int) * 1600799942045158997582292077997018153826791204761019496324741019625949268495285555920958417385933697810868330181406507769774707965262452127432704 - (73813530311175301717730208588122921761849796585481852747438641769979878464213901133658910859711945250458657681510582975183206803 : Int) * 72484798912468693264675621582912780012958408162203270461705338465235075446840534301188256262771699733881108482730185208432965) * (616307977687386214069182450028851989223314613832992506085025292555990468370684939029568990693584473657184307119841505491363262566626044069061591040 : Int) = (-64766138467609051920764358473840221490028873309729125732372917535369424747352895364496804822119983628923774412320417431208915537231386558874162707 : Int) * 72484798912468693264675621582912780012958408162203270461705338465235075446840534301188256262771699733881108482730185208432965 * 1600799942045158997582292077997018153826791204761019496324741019625949268495285555920958417385933697810868330181406507769774707965262452127432704 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G032082P02LogY * q11EdgeS002G032082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G032082P02LogY) * q11EdgeS002G032082P02LogP6) / ((1 : Rat) - (q11EdgeS002G032082P02LogY ^ 2))))) = N3.frac (-64766138467609051920764358473840221490028873309729125732372917535369424747352895364496804822119983628923774412320417431208915537231386558874162707) (616307977687386214069182450028851989223314613832992506085025292555990468370684939029568990693584473657184307119841505491363262566626044069061591040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G032082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (616307977687386214069182450028851989223314613832992506085025292555990468370684939029568990693584473657184307119841505491363262566626044069061591040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (58775708931673642546575779917607497141200505622195482834341553931807562672680372145611666745527694097250395500167990254532171494162182242304000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-64766138467609051920764358473840221490028873309729125732372917535369424747352895364496804822119983628923774412320417431208915537231386558874162707 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 616307977687386214069182450028851989223314613832992506085025292555990468370684939029568990693584473657184307119841505491363262566626044069061591040) * (58775708931673642546575779917607497141200505622195482834341553931807562672680372145611666745527694097250395500167990254532171494162182242304000000000000000000000 : Int) = (75303853579866201621032136276439310044889096423951727798621086154746401907897575775774995830684302978299570761301232394772512422065967170830673131212356092781661 : Int) * 616307977687386214069182450028851989223314613832992506085025292555990468370684939029568990693584473657184307119841505491363262566626044069061591040 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G032082P02LogY * q11EdgeS002G032082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G032082P02LogY) * q11EdgeS002G032082P02LogP6) / ((1 : Rat) - (q11EdgeS002G032082P02LogY ^ 2))))) + ((q11EdgeS002G032082P02LogK : Rat) * L2.lo)) = N3.frac (75303853579866201621032136276439310044889096423951727798621086154746401907897575775774995830684302978299570761301232394772512422065967170830673131212356092781661) (58775708931673642546575779917607497141200505622195482834341553931807562672680372145611666745527694097250395500167990254532171494162182242304000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (72484798912468693264675621582912780012958408162203270461705338465235075446840534301188256262771699733881108482730185208432965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1600799942045158997582292077997018153826791204761019496324741019625949268495285555920958417385933697810868330181406507769774707965262452127432704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (205435992562462071356394150009617329741104871277664168695008430851996822790228313009856330231194824552394769039947168497121087522208681356353863680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-7617231470501903701144658072514686921838774657500037668819324517163589436255432826137936471926619131345224860158141638617992 : Int) * 1600799942045158997582292077997018153826791204761019496324741019625949268495285555920958417385933697810868330181406507769774707965262452127432704 + (73813530311175301717730208588122921761849796585481852747438641769979878464213901133658910859711945250458657681510582975183206803 : Int) * 72484798912468693264675621582912780012958408162203270461705338465235075446840534301188256262771699733881108482730185208432965) * (205435992562462071356394150009617329741104871277664168695008430851996822790228313009856330231194824552394769039947168497121087522208681356353863680 : Int) = (-21588712822536331694782006289619299612589420151693123036009848904780936406532910826663462459138703570520804144707524859347500258027498555934974799 : Int) * 72484798912468693264675621582912780012958408162203270461705338465235075446840534301188256262771699733881108482730185208432965 * 1600799942045158997582292077997018153826791204761019496324741019625949268495285555920958417385933697810868330181406507769774707965262452127432704 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G032082P02LogY * q11EdgeS002G032082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082P02LogY) * q11EdgeS002G032082P02LogP6) / ((1 : Rat) - (q11EdgeS002G032082P02LogY ^ 2))))) = N3.frac (-21588712822536331694782006289619299612589420151693123036009848904780936406532910826663462459138703570520804144707524859347500258027498555934974799) (205435992562462071356394150009617329741104871277664168695008430851996822790228313009856330231194824552394769039947168497121087522208681356353863680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (205435992562462071356394150009617329741104871277664168695008430851996822790228313009856330231194824552394769039947168497121087522208681356353863680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (989830869968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (205435992562462071356394150009617329741104871277664168695008430851996822790228313009856330231194824552394769039947168497121087522208681356353863680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-21588712822536331694782006289619299612589420151693123036009848904780936406532910826663462459138703570520804144707524859347500258027498555934974799 : Int) * 989830869968 + (1 : Int) * 205435992562462071356394150009617329741104871277664168695008430851996822790228313009856330231194824552394769039947168497121087522208681356353863680) * (205435992562462071356394150009617329741104871277664168695008430851996822790228313009856330231194824552394769039947168497121087522208681356353863680 : Int) = (-21588712822328785134257880020155541434758032056642390489833260564822758240468380505332614004904857054128889722926624016623797373852670203879433039 : Int) * 205435992562462071356394150009617329741104871277664168695008430851996822790228313009856330231194824552394769039947168497121087522208681356353863680 * 989830869968 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G032082P02LogY * q11EdgeS002G032082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082P02LogY) * q11EdgeS002G032082P02LogP6) / ((1 : Rat) - (q11EdgeS002G032082P02LogY ^ 2))))) + ((q11EdgeS002G032082P02LogUp - q11EdgeS002G032082P02LogDown) / q11EdgeS002G032082P02LogDown)) = N3.frac (-21588712822328785134257880020155541434758032056642390489833260564822758240468380505332614004904857054128889722926624016623797373852670203879433039) (205435992562462071356394150009617329741104871277664168695008430851996822790228313009856330231194824552394769039947168497121087522208681356353863680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G032082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (205435992562462071356394150009617329741104871277664168695008430851996822790228313009856330231194824552394769039947168497121087522208681356353863680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (19591902977224547515525259972535832380400168540731827611447184643935854224226790715203888915175898032416798500055996751510723831387394080768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-21588712822328785134257880020155541434758032056642390489833260564822758240468380505332614004904857054128889722926624016623797373852670203879433039 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 205435992562462071356394150009617329741104871277664168695008430851996822790228313009856330231194824552394769039947168497121087522208681356353863680) * (19591902977224547515525259972535832380400168540731827611447184643935854224226790715203888915175898032416798500055996751510723831387394080768000000000000000000000 : Int) = (25101284526641862196254007582689432440127990524237179041639607919901554308187926247921033351443704577837967883140237328989083350013589696230189934014464286536673 : Int) * 205435992562462071356394150009617329741104871277664168695008430851996822790228313009856330231194824552394769039947168497121087522208681356353863680 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G032082P02LogY * q11EdgeS002G032082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082P02LogY) * q11EdgeS002G032082P02LogP6) / ((1 : Rat) - (q11EdgeS002G032082P02LogY ^ 2))))) + ((q11EdgeS002G032082P02LogUp - q11EdgeS002G032082P02LogDown) / q11EdgeS002G032082P02LogDown)) + ((q11EdgeS002G032082P02LogK : Rat) * L2.hi)) = N3.frac (25101284526641862196254007582689432440127990524237179041639607919901554308187926247921033351443704577837967883140237328989083350013589696230189934014464286536673) (19591902977224547515525259972535832380400168540731827611447184643935854224226790715203888915175898032416798500055996751510723831387394080768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (58775708931673642546575779917607497141200505622195482834341553931807562672680372145611666745527694097250395500167990254532171494162182242304000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1408702066420 : Int) * 58775708931673642546575779917607497141200505622195482834341553931807562672680372145611666745527694097250395500167990254532171494162182242304000000000000000000000 ≤ (75303853579866201621032136276439310044889096423951727798621086154746401907897575775774995830684302978299570761301232394772512422065967170830673131212356092781661 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55141320217521769457626739436963248957380340382954002431163687443077249408907574430052287507857271071496249553296012210846813501536938737404479898515369871015936 rfl
  have hInt115 : (75303853579866201621032136276439310044889096423951727798621086154746401907897575775774995830684302978299570761301232394772512422065967170830673131212356092781661 : Int) * 1099511627776 < ((1408702066420 : Int)+1) * 58775708931673642546575779917607497141200505622195482834341553931807562672680372145611666745527694097250395500167990254532171494162182242304000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3634388714151873088949040480644248183820165239241480403177866488730313263772797715559379237670423025754145946871978043685357992625243504899520101484630128984063 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G032082P02LogY * q11EdgeS002G032082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G032082P02LogY) * q11EdgeS002G032082P02LogP6) / ((1 : Rat) - (q11EdgeS002G032082P02LogY ^ 2))))) + ((q11EdgeS002G032082P02LogK : Rat) * L2.lo))) = N3.frac (1408702066420) 1099511627776 := root129_rdn_cert (1408702066420 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (19591902977224547515525259972535832380400168540731827611447184643935854224226790715203888915175898032416798500055996751510723831387394080768000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1408702066423 : Int)-1) * 19591902977224547515525259972535832380400168540731827611447184643935854224226790715203888915175898032416798500055996751510723831387394080768000000000000000000000 < (25101284526641862196254007582689432440127990524237179041639607919901554308187926247921033351443704577837967883140237328989083350013589696230189934014464286536673 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 961454962762396756314740409169928477922476381191478138755266184134538080449908295024866131178972153058585513669555139198013843504736369797658018555811749429247 rfl
  have hInt119 : (25101284526641862196254007582689432440127990524237179041639607919901554308187926247921033351443704577837967883140237328989083350013589696230189934014464286536673 : Int) * 1099511627776 ≤ (1408702066423 : Int) * 19591902977224547515525259972535832380400168540731827611447184643935854224226790715203888915175898032416798500055996751510723831387394080768000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18630448014462150759210519563365903902477692159540349472691918459801316143776882420179022783996925879358212986386441612312709987882657710970341981444188250570752 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G032082P02LogY * q11EdgeS002G032082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082P02LogY) * q11EdgeS002G032082P02LogP6) / ((1 : Rat) - (q11EdgeS002G032082P02LogY ^ 2))))) + ((q11EdgeS002G032082P02LogUp - q11EdgeS002G032082P02LogDown) / q11EdgeS002G032082P02LogDown)) + ((q11EdgeS002G032082P02LogK : Rat) * L2.hi))) = N3.frac (1408702066423) 1099511627776 := root129_rup_cert (1408702066423 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G032082P02LogPositive.lo = N3.frac (352175516605) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G032082P02LogPositive.hi = N3.frac (1408702066423) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1408702066420 : Int) * 274877906944 = (352175516605 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G032082P02LogY * q11EdgeS002G032082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G032082P02LogY) * q11EdgeS002G032082P02LogP6) / ((1 : Rat) - (q11EdgeS002G032082P02LogY ^ 2))))) + ((q11EdgeS002G032082P02LogK : Rat) * L2.lo))) = q11EdgeS002G032082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1408702066423 : Int) * 1099511627776 = (1408702066423 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G032082P02LogY * q11EdgeS002G032082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082P02LogY) * q11EdgeS002G032082P02LogP6) / ((1 : Rat) - (q11EdgeS002G032082P02LogY ^ 2))))) + ((q11EdgeS002G032082P02LogUp - q11EdgeS002G032082P02LogDown) / q11EdgeS002G032082P02LogDown)) + ((q11EdgeS002G032082P02LogK : Rat) * L2.hi))) = q11EdgeS002G032082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G032082P02LogValue : QI := ⟨((352175516605 : Rat) / 274877906944), ((1408702066423 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G032082P02LogValue_exact : logI q11EdgeS002G032082P02LogArgument = q11EdgeS002G032082P02LogValue := by
  refine q11LogI082_exact q11EdgeS002G032082P02LogArgument q11EdgeS002G032082P02LogK q11EdgeS002G032082P02LogPositive q11EdgeS002G032082P02LogValue q11EdgeS002G032082P02LogK_exact q11EdgeS002G032082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P02LogArgument = N3.frac (91376843908484032776618647869480572194378681) (25375522585510466609490674353897242025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25375522585510466609490674353897242025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25375522585510466609490674353897242024999999 rfl
  have hInt7 : (0 : Int) * 25375522585510466609490674353897242025000000 < (91376843908484032776618647869480572194378681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91376843908484032776618647869480572194378680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G032082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G032082P02LogPositive.lo = N3.frac (352175516605) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G032082P02LogPositive.hi = N3.frac (1408702066423) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G032082P02LogValue.lo = N3.frac (352175516605) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G032082P02LogValue.hi = N3.frac (1408702066423) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (352175516605 : Int) * 274877906944 = (352175516605 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G032082P02LogPositive.lo = q11EdgeS002G032082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1408702066423 : Int) * 1099511627776 = (1408702066423 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G032082P02LogPositive.hi = q11EdgeS002G032082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G032082P02AtanMagnitude : Rat := ((9507674528650426123541 : Rat) / 990438774350000000000)
def q11EdgeS002G032082P02AtanReduced : Rat := ((990438774350000000000 : Rat) / 9507674528650426123541)
def q11EdgeS002G032082P02AtanRatio : Rat := ((990438774350000000000 : Rat) / 9507674528650426123541)
def q11EdgeS002G032082P02AtanDown : Rat := ((3579341831 : Rat) / 34359738368)
def q11EdgeS002G032082P02AtanUp : Rat := ((114538938593 : Rat) / 1099511627776)
def q11EdgeS002G032082P02AtanIndex : Nat := 0
theorem q11EdgeS002G032082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G032082P02AtanArgument = q11EdgeS002G032082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G032082P02AtanArgument = N3.frac (9507674528650426123541) (990438774350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt5 : (0 : Int) * 990438774350000000000 ≤ (9507674528650426123541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9507674528650426123541 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G032082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G032082P02AtanMagnitude = N3.frac (9507674528650426123541) (990438774350000000000) := rfl
  have hInt8 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9507674528650426123541 : Int) * 990438774350000000000 = (9507674528650426123541 : Int) * 990438774350000000000 := rfl
  have hBridge11 : q11EdgeS002G032082P02AtanArgument = q11EdgeS002G032082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G032082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G032082P02AtanMagnitude = q11EdgeS002G032082P02AtanReduced := by
  have hBridge1 : q11EdgeS002G032082P02AtanMagnitude = N3.frac (9507674528650426123541) (990438774350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt5 : (1 : Int) * 990438774350000000000 < (9507674528650426123541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8517235754300426123540 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G032082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9507674528650426123541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9507674528650426123541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 990438774350000000000 * (9507674528650426123541 : Int) = (990438774350000000000 : Int) * 1 * (9507674528650426123541 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G032082P02AtanMagnitude) = N3.frac (990438774350000000000) (9507674528650426123541) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G032082P02AtanReduced = N3.frac (990438774350000000000) (9507674528650426123541) := rfl
  have hInt14 : (9507674528650426123541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9507674528650426123541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (990438774350000000000 : Int) * 9507674528650426123541 = (990438774350000000000 : Int) * 9507674528650426123541 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G032082P02AtanMagnitude) = q11EdgeS002G032082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G032082P02AtanIndex_exact : atIdx q11EdgeS002G032082P02AtanReduced = q11EdgeS002G032082P02AtanIndex := by
  have hBridge1 : q11EdgeS002G032082P02AtanReduced = N3.frac (990438774350000000000) (9507674528650426123541) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9507674528650426123541 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9507674528650426123540 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (990438774350000000000 : Int) * 8 < (1 : Int) * 9507674528650426123541 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1584164333850426123540 rfl
  have hBridge13 : q11EdgeS002G032082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G032082P02AtanIndex]
theorem q11EdgeS002G032082P02AtanRatio_exact : (q11EdgeS002G032082P02AtanReduced - (q11EdgeS002G032082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G032082P02AtanReduced * ((q11EdgeS002G032082P02AtanIndex : Rat) / 4)) = q11EdgeS002G032082P02AtanRatio := by
  have hBridge1 : q11EdgeS002G032082P02AtanReduced = N3.frac (990438774350000000000) (9507674528650426123541) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G032082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G032082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G032082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G032082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9507674528650426123541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9507674528650426123541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((990438774350000000000 : Int) * 1 - (0 : Int) * 9507674528650426123541) * (9507674528650426123541 : Int) = (990438774350000000000 : Int) * 9507674528650426123541 * 1 := rfl
  have hBridge16 : (q11EdgeS002G032082P02AtanReduced - ((q11EdgeS002G032082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (990438774350000000000) (9507674528650426123541) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9507674528650426123541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (990438774350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9507674528650426123541 * 1 := rfl
  have hBridge22 : (q11EdgeS002G032082P02AtanReduced * ((q11EdgeS002G032082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G032082P02AtanReduced * ((q11EdgeS002G032082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9507674528650426123541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9507674528650426123541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (990438774350000000000 : Int) * 1 * (9507674528650426123541 : Int) = (990438774350000000000 : Int) * 9507674528650426123541 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G032082P02AtanReduced - ((q11EdgeS002G032082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G032082P02AtanReduced * ((q11EdgeS002G032082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (990438774350000000000) (9507674528650426123541) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G032082P02AtanRatio = N3.frac (990438774350000000000) (9507674528650426123541) := rfl
  have hInt35 : (9507674528650426123541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9507674528650426123541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (990438774350000000000 : Int) * 9507674528650426123541 = (990438774350000000000 : Int) * 9507674528650426123541 := rfl
  have hBridge38 : ((q11EdgeS002G032082P02AtanReduced - ((q11EdgeS002G032082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G032082P02AtanReduced * ((q11EdgeS002G032082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G032082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G032082P02AtanDown_exact : rdn q11EdgeS002G032082P02AtanRatio = q11EdgeS002G032082P02AtanDown := by
  have hBridge1 : q11EdgeS002G032082P02AtanRatio = N3.frac (990438774350000000000) (9507674528650426123541) := rfl
  have hInt2 : 0 < (9507674528650426123541 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (114538938592 : Int) * 9507674528650426123541 ≤ (990438774350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8221153946704795405728 rfl
  have hInt4 : (990438774350000000000 : Int) * 1099511627776 < ((114538938592 : Int)+1) * 9507674528650426123541 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1286520581945630717812 rfl
  have hBridge5 : (rdn q11EdgeS002G032082P02AtanRatio) = N3.frac (114538938592) 1099511627776 := root129_rdn_cert (114538938592 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G032082P02AtanDown = N3.frac (3579341831) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (114538938592 : Int) * 34359738368 = (3579341831 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G032082P02AtanRatio) = q11EdgeS002G032082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G032082P02AtanUp_exact : rup q11EdgeS002G032082P02AtanRatio = q11EdgeS002G032082P02AtanUp := by
  have hBridge1 : q11EdgeS002G032082P02AtanRatio = N3.frac (990438774350000000000) (9507674528650426123541) := rfl
  have hInt2 : 0 < (9507674528650426123541 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((114538938593 : Int)-1) * 9507674528650426123541 < (990438774350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8221153946704795405727 rfl
  have hInt4 : (990438774350000000000 : Int) * 1099511627776 ≤ (114538938593 : Int) * 9507674528650426123541 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1286520581945630717813 rfl
  have hBridge5 : (rup q11EdgeS002G032082P02AtanRatio) = N3.frac (114538938593) 1099511627776 := root129_rup_cert (114538938593 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G032082P02AtanUp = N3.frac (114538938593) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (114538938593 : Int) * 1099511627776 = (114538938593 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G032082P02AtanRatio) = q11EdgeS002G032082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G032082P02AtanH0 : Rat := ((7918411797370311236340687514990115036708300140384765250646318981663241414011113684380593784818539526199517557 : Rat) / (3465 * 2 ^ 350))
def q11EdgeS002G032082P02AtanH1 : Rat := ((2229285255934219677362687930458235719478666178388661712587328839258908504106728247033723 : Rat) / (3465 * 2 ^ 280))
def q11EdgeS002G032082P02AtanH2 : Rat := ((1131569442748774335943839965982949703110848280610414121284866546837 : Rat) / (3465 * 2 ^ 210))
def q11EdgeS002G032082P02AtanH3 : Rat := ((136831548094494019935844770249135045064490719 : Rat) / (693 * 2 ^ 140))
def q11EdgeS002G032082P02AtanH4 : Rat := ((12871202636403206444615 : Rat) / (99 * 2 ^ 70))
def q11EdgeS002G032082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G032082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G032082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G032082P02AtanP1 : Rat := ((12811687943146432561 : Rat) / (1 * 2 ^ 70))
def q11EdgeS002G032082P02AtanP2 : Rat := ((164139347952563667801474066540921018721 : Rat) / (1 * 2 ^ 140))
def q11EdgeS002G032082P02AtanP3 : Rat := ((2102902105159777023793566620321220618801784456973044974481 : Rat) / (1 * 2 ^ 210))
def q11EdgeS002G032082P02AtanP4 : Rat := ((26941725546292766725095299054319690884483572012143512624959527666164432475841 : Rat) / (1 * 2 ^ 280))
def q11EdgeS002G032082P02AtanP5 : Rat := ((345168980348999273669517812307538173381810095778494574895028359116782444763676589379611968258801 : Rat) / (1 * 2 ^ 350))
def q11EdgeS002G032082P02AtanP6 : Rat := ((4422197263885421904357781359994791184819290073934574627014045568466041085325956995972722706518381457034729941219361 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS002G032082P02AtanH6_exact : hsum (-q11EdgeS002G032082P02AtanDown ^ 2) 6 0 = q11EdgeS002G032082P02AtanH6 := by
  have hBridge1 : q11EdgeS002G032082P02AtanDown = N3.frac (3579341831) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3579341831 : Int) * (3579341831 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (12811687943146432561 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G032082P02AtanDown * q11EdgeS002G032082P02AtanDown) = N3.frac (12811687943146432561) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P02AtanDown ^ 2) = (q11EdgeS002G032082P02AtanDown * q11EdgeS002G032082P02AtanDown) := pow_two q11EdgeS002G032082P02AtanDown
  have hBridge8 : (q11EdgeS002G032082P02AtanDown ^ 2) = N3.frac (12811687943146432561) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P02AtanDown ^ 2)) = N3.frac (-12811687943146432561) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12811687943146432561) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G032082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G032082P02AtanH5_exact : hsum (-q11EdgeS002G032082P02AtanDown ^ 2) 5 1 = q11EdgeS002G032082P02AtanH5 := by
  have hBridge1 : q11EdgeS002G032082P02AtanDown = N3.frac (3579341831) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3579341831 : Int) * (3579341831 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (12811687943146432561 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G032082P02AtanDown * q11EdgeS002G032082P02AtanDown) = N3.frac (12811687943146432561) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P02AtanDown ^ 2) = (q11EdgeS002G032082P02AtanDown * q11EdgeS002G032082P02AtanDown) := pow_two q11EdgeS002G032082P02AtanDown
  have hBridge8 : (q11EdgeS002G032082P02AtanDown ^ 2) = N3.frac (12811687943146432561) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P02AtanDown ^ 2)) = N3.frac (-12811687943146432561) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12811687943146432561) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12811687943146432561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P02AtanDown ^ 2)) * q11EdgeS002G032082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G032082P02AtanDown ^ 2)) * q11EdgeS002G032082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G032082P02AtanDown ^ 2)) * q11EdgeS002G032082P02AtanH6)) = q11EdgeS002G032082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P02AtanDown ^ 2) 5 0 q11EdgeS002G032082P02AtanH6 q11EdgeS002G032082P02AtanH5 q11EdgeS002G032082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_90bc554dbb4908d4 : q11EdgeS002G032082P02AtanH4 = N3.frac (12871202636403206444615) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS002G032082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P02AtanH4_exact : hsum (-q11EdgeS002G032082P02AtanDown ^ 2) 4 2 = q11EdgeS002G032082P02AtanH4 := by
  have hBridge1 : q11EdgeS002G032082P02AtanDown = N3.frac (3579341831) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3579341831 : Int) * (3579341831 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (12811687943146432561 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G032082P02AtanDown * q11EdgeS002G032082P02AtanDown) = N3.frac (12811687943146432561) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P02AtanDown ^ 2) = (q11EdgeS002G032082P02AtanDown * q11EdgeS002G032082P02AtanDown) := pow_two q11EdgeS002G032082P02AtanDown
  have hBridge8 : (q11EdgeS002G032082P02AtanDown ^ 2) = N3.frac (12811687943146432561) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P02AtanDown ^ 2)) = N3.frac (-12811687943146432561) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12811687943146432561) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P02AtanH4 = N3.frac (12871202636403206444615) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_90bc554dbb4908d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12811687943146432561 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-12811687943146432561 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P02AtanDown ^ 2)) * q11EdgeS002G032082P02AtanH5) = N3.frac (-12811687943146432561) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-12811687943146432561 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12871202636403206444615 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G032082P02AtanDown ^ 2)) * q11EdgeS002G032082P02AtanH5)) = N3.frac (12871202636403206444615) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12871202636403206444615 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12871202636403206444615 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G032082P02AtanDown ^ 2)) * q11EdgeS002G032082P02AtanH5)) = q11EdgeS002G032082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P02AtanDown ^ 2) 4 1 q11EdgeS002G032082P02AtanH5 q11EdgeS002G032082P02AtanH4 q11EdgeS002G032082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6ae50349318b6786 : q11EdgeS002G032082P02AtanH3 = N3.frac (136831548094494019935844770249135045064490719) (((693 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS002G032082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P02AtanH3_exact : hsum (-q11EdgeS002G032082P02AtanDown ^ 2) 3 3 = q11EdgeS002G032082P02AtanH3 := by
  have hBridge1 : q11EdgeS002G032082P02AtanDown = N3.frac (3579341831) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3579341831 : Int) * (3579341831 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (12811687943146432561 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G032082P02AtanDown * q11EdgeS002G032082P02AtanDown) = N3.frac (12811687943146432561) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P02AtanDown ^ 2) = (q11EdgeS002G032082P02AtanDown * q11EdgeS002G032082P02AtanDown) := pow_two q11EdgeS002G032082P02AtanDown
  have hBridge8 : (q11EdgeS002G032082P02AtanDown ^ 2) = N3.frac (12811687943146432561) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P02AtanDown ^ 2)) = N3.frac (-12811687943146432561) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12811687943146432561) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P02AtanH3 = N3.frac (136831548094494019935844770249135045064490719) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_6ae50349318b6786
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P02AtanH4 = N3.frac (12871202636403206444615) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_90bc554dbb4908d4
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12811687943146432561 : Int) * (12871202636403206444615 : Int) * (((99 * 2 ^ 140 : Nat) : Int) : Int) = (-164901831630601536058212366125241679109015 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P02AtanDown ^ 2)) * q11EdgeS002G032082P02AtanH4) = N3.frac (-164901831630601536058212366125241679109015) (((99 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 140 : Nat) : Int) + (-164901831630601536058212366125241679109015 : Int) * 7) * (((693 * 2 ^ 140 : Nat) : Int) : Int) = (136831548094494019935844770249135045064490719 : Int) * 7 * ((99 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G032082P02AtanDown ^ 2)) * q11EdgeS002G032082P02AtanH4)) = N3.frac (136831548094494019935844770249135045064490719) (((693 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (136831548094494019935844770249135045064490719 : Int) * ((693 * 2 ^ 140 : Nat) : Int) = (136831548094494019935844770249135045064490719 : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G032082P02AtanDown ^ 2)) * q11EdgeS002G032082P02AtanH4)) = q11EdgeS002G032082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P02AtanDown ^ 2) 3 2 q11EdgeS002G032082P02AtanH4 q11EdgeS002G032082P02AtanH3 q11EdgeS002G032082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3a8dd99541aea734 : q11EdgeS002G032082P02AtanH2 = N3.frac (1131569442748774335943839965982949703110848280610414121284866546837) (((3465 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS002G032082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P02AtanH2_exact : hsum (-q11EdgeS002G032082P02AtanDown ^ 2) 2 4 = q11EdgeS002G032082P02AtanH2 := by
  have hBridge1 : q11EdgeS002G032082P02AtanDown = N3.frac (3579341831) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3579341831 : Int) * (3579341831 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (12811687943146432561 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G032082P02AtanDown * q11EdgeS002G032082P02AtanDown) = N3.frac (12811687943146432561) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P02AtanDown ^ 2) = (q11EdgeS002G032082P02AtanDown * q11EdgeS002G032082P02AtanDown) := pow_two q11EdgeS002G032082P02AtanDown
  have hBridge8 : (q11EdgeS002G032082P02AtanDown ^ 2) = N3.frac (12811687943146432561) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P02AtanDown ^ 2)) = N3.frac (-12811687943146432561) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12811687943146432561) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P02AtanH2 = N3.frac (1131569442748774335943839965982949703110848280610414121284866546837) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_3a8dd99541aea734
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P02AtanH3 = N3.frac (136831548094494019935844770249135045064490719) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_6ae50349318b6786
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12811687943146432561 : Int) * (136831548094494019935844770249135045064490719 : Int) * (((693 * 2 ^ 210 : Nat) : Int) : Int) = (-1753043094964290253910735505858839368437534854731344803143901359 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P02AtanDown ^ 2)) * q11EdgeS002G032082P02AtanH3) = N3.frac (-1753043094964290253910735505858839368437534854731344803143901359) (((693 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 210 : Nat) : Int) + (-1753043094964290253910735505858839368437534854731344803143901359 : Int) * 5) * (((3465 * 2 ^ 210 : Nat) : Int) : Int) = (1131569442748774335943839965982949703110848280610414121284866546837 : Int) * 5 * ((693 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G032082P02AtanDown ^ 2)) * q11EdgeS002G032082P02AtanH3)) = N3.frac (1131569442748774335943839965982949703110848280610414121284866546837) (((3465 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1131569442748774335943839965982949703110848280610414121284866546837 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) = (1131569442748774335943839965982949703110848280610414121284866546837 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G032082P02AtanDown ^ 2)) * q11EdgeS002G032082P02AtanH3)) = q11EdgeS002G032082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P02AtanDown ^ 2) 2 3 q11EdgeS002G032082P02AtanH3 q11EdgeS002G032082P02AtanH2 q11EdgeS002G032082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_25b02c29828eba8c : q11EdgeS002G032082P02AtanH1 = N3.frac (2229285255934219677362687930458235719478666178388661712587328839258908504106728247033723) (((3465 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS002G032082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P02AtanH1_exact : hsum (-q11EdgeS002G032082P02AtanDown ^ 2) 1 5 = q11EdgeS002G032082P02AtanH1 := by
  have hBridge1 : q11EdgeS002G032082P02AtanDown = N3.frac (3579341831) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3579341831 : Int) * (3579341831 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (12811687943146432561 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G032082P02AtanDown * q11EdgeS002G032082P02AtanDown) = N3.frac (12811687943146432561) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P02AtanDown ^ 2) = (q11EdgeS002G032082P02AtanDown * q11EdgeS002G032082P02AtanDown) := pow_two q11EdgeS002G032082P02AtanDown
  have hBridge8 : (q11EdgeS002G032082P02AtanDown ^ 2) = N3.frac (12811687943146432561) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P02AtanDown ^ 2)) = N3.frac (-12811687943146432561) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12811687943146432561) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P02AtanH1 = N3.frac (2229285255934219677362687930458235719478666178388661712587328839258908504106728247033723) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_25b02c29828eba8c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P02AtanH2 = N3.frac (1131569442748774335943839965982949703110848280610414121284866546837) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_3a8dd99541aea734
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12811687943146432561 : Int) * (1131569442748774335943839965982949703110848280610414121284866546837 : Int) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (-14497314586497399549290571922928617693313720716559434458514493989525945305287568359557 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P02AtanDown ^ 2)) * q11EdgeS002G032082P02AtanH2) = N3.frac (-14497314586497399549290571922928617693313720716559434458514493989525945305287568359557) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) + (-14497314586497399549290571922928617693313720716559434458514493989525945305287568359557 : Int) * 3) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (2229285255934219677362687930458235719478666178388661712587328839258908504106728247033723 : Int) * 3 * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G032082P02AtanDown ^ 2)) * q11EdgeS002G032082P02AtanH2)) = N3.frac (2229285255934219677362687930458235719478666178388661712587328839258908504106728247033723) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2229285255934219677362687930458235719478666178388661712587328839258908504106728247033723 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) = (2229285255934219677362687930458235719478666178388661712587328839258908504106728247033723 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G032082P02AtanDown ^ 2)) * q11EdgeS002G032082P02AtanH2)) = q11EdgeS002G032082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P02AtanDown ^ 2) 1 4 q11EdgeS002G032082P02AtanH2 q11EdgeS002G032082P02AtanH1 q11EdgeS002G032082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_974f1b2870c0673d : q11EdgeS002G032082P02AtanH0 = N3.frac (7918411797370311236340687514990115036708300140384765250646318981663241414011113684380593784818539526199517557) (((3465 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS002G032082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P02AtanH0_exact : hsum (-q11EdgeS002G032082P02AtanDown ^ 2) 0 6 = q11EdgeS002G032082P02AtanH0 := by
  have hBridge1 : q11EdgeS002G032082P02AtanDown = N3.frac (3579341831) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3579341831 : Int) * (3579341831 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (12811687943146432561 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G032082P02AtanDown * q11EdgeS002G032082P02AtanDown) = N3.frac (12811687943146432561) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P02AtanDown ^ 2) = (q11EdgeS002G032082P02AtanDown * q11EdgeS002G032082P02AtanDown) := pow_two q11EdgeS002G032082P02AtanDown
  have hBridge8 : (q11EdgeS002G032082P02AtanDown ^ 2) = N3.frac (12811687943146432561) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P02AtanDown ^ 2)) = N3.frac (-12811687943146432561) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12811687943146432561) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P02AtanH0 = N3.frac (7918411797370311236340687514990115036708300140384765250646318981663241414011113684380593784818539526199517557) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_974f1b2870c0673d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P02AtanH1 = N3.frac (2229285255934219677362687930458235719478666178388661712587328839258908504106728247033723) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_25b02c29828eba8c
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12811687943146432561 : Int) * (2229285255934219677362687930458235719478666178388661712587328839258908504106728247033723 : Int) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (-28560907035286551390806887231616213151797547083328843104426346812446351635486175582020501708045977712254603 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P02AtanDown ^ 2)) * q11EdgeS002G032082P02AtanH1) = N3.frac (-28560907035286551390806887231616213151797547083328843104426346812446351635486175582020501708045977712254603) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) + (-28560907035286551390806887231616213151797547083328843104426346812446351635486175582020501708045977712254603 : Int) * 1) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (7918411797370311236340687514990115036708300140384765250646318981663241414011113684380593784818539526199517557 : Int) * 1 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G032082P02AtanDown ^ 2)) * q11EdgeS002G032082P02AtanH1)) = N3.frac (7918411797370311236340687514990115036708300140384765250646318981663241414011113684380593784818539526199517557) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7918411797370311236340687514990115036708300140384765250646318981663241414011113684380593784818539526199517557 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) = (7918411797370311236340687514990115036708300140384765250646318981663241414011113684380593784818539526199517557 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G032082P02AtanDown ^ 2)) * q11EdgeS002G032082P02AtanH1)) = q11EdgeS002G032082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P02AtanDown ^ 2) 0 5 q11EdgeS002G032082P02AtanH1 q11EdgeS002G032082P02AtanH0 q11EdgeS002G032082P02AtanH1_exact hBridge33
theorem q11EdgeS002G032082P02AtanP0_exact : (q11EdgeS002G032082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G032082P02AtanP0 := by
  have hBridge1 : q11EdgeS002G032082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G032082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6ec436fd59aeb572 : q11EdgeS002G032082P02AtanP1 = N3.frac (12811687943146432561) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS002G032082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P02AtanP1_exact : (q11EdgeS002G032082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G032082P02AtanP1 := by
  have hBridge1 : q11EdgeS002G032082P02AtanP1 = N3.frac (12811687943146432561) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_6ec436fd59aeb572
  have hBridge2 : q11EdgeS002G032082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G032082P02AtanDown = N3.frac (3579341831) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3579341831 : Int) * (3579341831 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (12811687943146432561 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G032082P02AtanDown * q11EdgeS002G032082P02AtanDown) = N3.frac (12811687943146432561) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P02AtanDown ^ 2) = (q11EdgeS002G032082P02AtanDown * q11EdgeS002G032082P02AtanDown) := pow_two q11EdgeS002G032082P02AtanDown
  have hBridge10 : (q11EdgeS002G032082P02AtanDown ^ 2) = N3.frac (12811687943146432561) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12811687943146432561 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (12811687943146432561 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P02AtanP0 * (q11EdgeS002G032082P02AtanDown ^ 2)) = N3.frac (12811687943146432561) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12811687943146432561 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (12811687943146432561 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P02AtanP0 * (q11EdgeS002G032082P02AtanDown ^ 2)) = q11EdgeS002G032082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P02AtanDown ^ 2) 0 q11EdgeS002G032082P02AtanP0 q11EdgeS002G032082P02AtanP1 q11EdgeS002G032082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1ec380bce11f371a : q11EdgeS002G032082P02AtanP2 = N3.frac (164139347952563667801474066540921018721) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS002G032082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P02AtanP2_exact : (q11EdgeS002G032082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G032082P02AtanP2 := by
  have hBridge1 : q11EdgeS002G032082P02AtanP2 = N3.frac (164139347952563667801474066540921018721) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_1ec380bce11f371a
  have hBridge2 : q11EdgeS002G032082P02AtanP1 = N3.frac (12811687943146432561) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_6ec436fd59aeb572
  have hBridge3 : q11EdgeS002G032082P02AtanDown = N3.frac (3579341831) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3579341831 : Int) * (3579341831 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (12811687943146432561 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G032082P02AtanDown * q11EdgeS002G032082P02AtanDown) = N3.frac (12811687943146432561) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P02AtanDown ^ 2) = (q11EdgeS002G032082P02AtanDown * q11EdgeS002G032082P02AtanDown) := pow_two q11EdgeS002G032082P02AtanDown
  have hBridge10 : (q11EdgeS002G032082P02AtanDown ^ 2) = N3.frac (12811687943146432561) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12811687943146432561 : Int) * (12811687943146432561 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (164139347952563667801474066540921018721 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P02AtanP1 * (q11EdgeS002G032082P02AtanDown ^ 2)) = N3.frac (164139347952563667801474066540921018721) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (164139347952563667801474066540921018721 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (164139347952563667801474066540921018721 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P02AtanP1 * (q11EdgeS002G032082P02AtanDown ^ 2)) = q11EdgeS002G032082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P02AtanDown ^ 2) 1 q11EdgeS002G032082P02AtanP1 q11EdgeS002G032082P02AtanP2 q11EdgeS002G032082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9e88a76182c0703c : q11EdgeS002G032082P02AtanP3 = N3.frac (2102902105159777023793566620321220618801784456973044974481) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS002G032082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P02AtanP3_exact : (q11EdgeS002G032082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G032082P02AtanP3 := by
  have hBridge1 : q11EdgeS002G032082P02AtanP3 = N3.frac (2102902105159777023793566620321220618801784456973044974481) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_9e88a76182c0703c
  have hBridge2 : q11EdgeS002G032082P02AtanP2 = N3.frac (164139347952563667801474066540921018721) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_1ec380bce11f371a
  have hBridge3 : q11EdgeS002G032082P02AtanDown = N3.frac (3579341831) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3579341831 : Int) * (3579341831 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (12811687943146432561 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G032082P02AtanDown * q11EdgeS002G032082P02AtanDown) = N3.frac (12811687943146432561) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P02AtanDown ^ 2) = (q11EdgeS002G032082P02AtanDown * q11EdgeS002G032082P02AtanDown) := pow_two q11EdgeS002G032082P02AtanDown
  have hBridge10 : (q11EdgeS002G032082P02AtanDown ^ 2) = N3.frac (12811687943146432561) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (164139347952563667801474066540921018721 : Int) * (12811687943146432561 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (2102902105159777023793566620321220618801784456973044974481 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P02AtanP2 * (q11EdgeS002G032082P02AtanDown ^ 2)) = N3.frac (2102902105159777023793566620321220618801784456973044974481) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2102902105159777023793566620321220618801784456973044974481 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (2102902105159777023793566620321220618801784456973044974481 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P02AtanP2 * (q11EdgeS002G032082P02AtanDown ^ 2)) = q11EdgeS002G032082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P02AtanDown ^ 2) 2 q11EdgeS002G032082P02AtanP2 q11EdgeS002G032082P02AtanP3 q11EdgeS002G032082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7f0c8c4dcaae1eae : q11EdgeS002G032082P02AtanP4 = N3.frac (26941725546292766725095299054319690884483572012143512624959527666164432475841) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS002G032082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P02AtanP4_exact : (q11EdgeS002G032082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G032082P02AtanP4 := by
  have hBridge1 : q11EdgeS002G032082P02AtanP4 = N3.frac (26941725546292766725095299054319690884483572012143512624959527666164432475841) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_7f0c8c4dcaae1eae
  have hBridge2 : q11EdgeS002G032082P02AtanP3 = N3.frac (2102902105159777023793566620321220618801784456973044974481) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_9e88a76182c0703c
  have hBridge3 : q11EdgeS002G032082P02AtanDown = N3.frac (3579341831) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3579341831 : Int) * (3579341831 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (12811687943146432561 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G032082P02AtanDown * q11EdgeS002G032082P02AtanDown) = N3.frac (12811687943146432561) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P02AtanDown ^ 2) = (q11EdgeS002G032082P02AtanDown * q11EdgeS002G032082P02AtanDown) := pow_two q11EdgeS002G032082P02AtanDown
  have hBridge10 : (q11EdgeS002G032082P02AtanDown ^ 2) = N3.frac (12811687943146432561) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2102902105159777023793566620321220618801784456973044974481 : Int) * (12811687943146432561 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (26941725546292766725095299054319690884483572012143512624959527666164432475841 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P02AtanP3 * (q11EdgeS002G032082P02AtanDown ^ 2)) = N3.frac (26941725546292766725095299054319690884483572012143512624959527666164432475841) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26941725546292766725095299054319690884483572012143512624959527666164432475841 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (26941725546292766725095299054319690884483572012143512624959527666164432475841 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P02AtanP3 * (q11EdgeS002G032082P02AtanDown ^ 2)) = q11EdgeS002G032082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P02AtanDown ^ 2) 3 q11EdgeS002G032082P02AtanP3 q11EdgeS002G032082P02AtanP4 q11EdgeS002G032082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a2538dc2a7178c7d : q11EdgeS002G032082P02AtanP5 = N3.frac (345168980348999273669517812307538173381810095778494574895028359116782444763676589379611968258801) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS002G032082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P02AtanP5_exact : (q11EdgeS002G032082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G032082P02AtanP5 := by
  have hBridge1 : q11EdgeS002G032082P02AtanP5 = N3.frac (345168980348999273669517812307538173381810095778494574895028359116782444763676589379611968258801) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_a2538dc2a7178c7d
  have hBridge2 : q11EdgeS002G032082P02AtanP4 = N3.frac (26941725546292766725095299054319690884483572012143512624959527666164432475841) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_7f0c8c4dcaae1eae
  have hBridge3 : q11EdgeS002G032082P02AtanDown = N3.frac (3579341831) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3579341831 : Int) * (3579341831 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (12811687943146432561 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G032082P02AtanDown * q11EdgeS002G032082P02AtanDown) = N3.frac (12811687943146432561) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P02AtanDown ^ 2) = (q11EdgeS002G032082P02AtanDown * q11EdgeS002G032082P02AtanDown) := pow_two q11EdgeS002G032082P02AtanDown
  have hBridge10 : (q11EdgeS002G032082P02AtanDown ^ 2) = N3.frac (12811687943146432561) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26941725546292766725095299054319690884483572012143512624959527666164432475841 : Int) * (12811687943146432561 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (345168980348999273669517812307538173381810095778494574895028359116782444763676589379611968258801 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P02AtanP4 * (q11EdgeS002G032082P02AtanDown ^ 2)) = N3.frac (345168980348999273669517812307538173381810095778494574895028359116782444763676589379611968258801) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (345168980348999273669517812307538173381810095778494574895028359116782444763676589379611968258801 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (345168980348999273669517812307538173381810095778494574895028359116782444763676589379611968258801 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P02AtanP4 * (q11EdgeS002G032082P02AtanDown ^ 2)) = q11EdgeS002G032082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P02AtanDown ^ 2) 4 q11EdgeS002G032082P02AtanP4 q11EdgeS002G032082P02AtanP5 q11EdgeS002G032082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e491e404df1e2d42 : q11EdgeS002G032082P02AtanP6 = N3.frac (4422197263885421904357781359994791184819290073934574627014045568466041085325956995972722706518381457034729941219361) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS002G032082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P02AtanP6_exact : (q11EdgeS002G032082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G032082P02AtanP6 := by
  have hBridge1 : q11EdgeS002G032082P02AtanP6 = N3.frac (4422197263885421904357781359994791184819290073934574627014045568466041085325956995972722706518381457034729941219361) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_e491e404df1e2d42
  have hBridge2 : q11EdgeS002G032082P02AtanP5 = N3.frac (345168980348999273669517812307538173381810095778494574895028359116782444763676589379611968258801) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_a2538dc2a7178c7d
  have hBridge3 : q11EdgeS002G032082P02AtanDown = N3.frac (3579341831) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3579341831 : Int) * (3579341831 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (12811687943146432561 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G032082P02AtanDown * q11EdgeS002G032082P02AtanDown) = N3.frac (12811687943146432561) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P02AtanDown ^ 2) = (q11EdgeS002G032082P02AtanDown * q11EdgeS002G032082P02AtanDown) := pow_two q11EdgeS002G032082P02AtanDown
  have hBridge10 : (q11EdgeS002G032082P02AtanDown ^ 2) = N3.frac (12811687943146432561) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (345168980348999273669517812307538173381810095778494574895028359116782444763676589379611968258801 : Int) * (12811687943146432561 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (4422197263885421904357781359994791184819290073934574627014045568466041085325956995972722706518381457034729941219361 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P02AtanP5 * (q11EdgeS002G032082P02AtanDown ^ 2)) = N3.frac (4422197263885421904357781359994791184819290073934574627014045568466041085325956995972722706518381457034729941219361) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4422197263885421904357781359994791184819290073934574627014045568466041085325956995972722706518381457034729941219361 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (4422197263885421904357781359994791184819290073934574627014045568466041085325956995972722706518381457034729941219361 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P02AtanP5 * (q11EdgeS002G032082P02AtanDown ^ 2)) = q11EdgeS002G032082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P02AtanDown ^ 2) 5 q11EdgeS002G032082P02AtanP5 q11EdgeS002G032082P02AtanP6 q11EdgeS002G032082P02AtanP5_exact hBridge19
def q11EdgeS002G032082P02AtanSeries : QI := ⟨((33461157176095882875896887373903398133457919640723259719502359877525405726661992340892364997037893828470814269883776962042129845733697298853 : Rat) / (3465 * 2 ^ 455)), ((33461157176397512256918223258276592057947723274030064595133899787182322528786659272824765023472923315999232571426971649247304727587456507483 : Rat) / (3465 * 2 ^ 455))⟩
def q11EdgeS002G032082P02AtanShifted : QI := ⟨((33461157176095882875896887373903398133457919640723259719502359877525405726661992340892364997037893828470814269883776962042129845733697298853 : Rat) / (3465 * 2 ^ 455)), ((33461157176397512256918223258276592057947723274030064595133899787182322528786659272824765023472923315999232571426971649247304727587456507483 : Rat) / (3465 * 2 ^ 455))⟩
def q11EdgeS002G032082P02AtanPositive : QI := ⟨((9020090961070405423496254056870827084091615426177156893318683097326801694484157505460188332595275307048768525798325267067836530913490320047111934465341777 : Rat) / (66089630126953125 * 2 ^ 455)), ((9020090961076158547402068674778754249408616465866778699101271579060450248954313213728075175547151007470990273685098124165323443636417701272991724439013039 : Rat) / (66089630126953125 * 2 ^ 455))⟩
def q11EdgeS002G032082P02AtanValue : QI := ⟨((1612981533139 : Rat) / 1099511627776), ((1612981533141 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_80405bcb36e2e7b6 : q11EdgeS002G032082P02AtanSeries.lo = N3.frac (33461157176095882875896887373903398133457919640723259719502359877525405726661992340892364997037893828470814269883776962042129845733697298853) (((3465 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G032082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_26b988d3de91356e : q11EdgeS002G032082P02AtanSeries.hi = N3.frac (33461157176397512256918223258276592057947723274030064595133899787182322528786659272824765023472923315999232571426971649247304727587456507483) (((3465 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G032082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P02AtanSeries_exact : atser q11EdgeS002G032082P02AtanRatio = q11EdgeS002G032082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G032082P02AtanRatio q11EdgeS002G032082P02AtanDown q11EdgeS002G032082P02AtanUp q11EdgeS002G032082P02AtanH0 q11EdgeS002G032082P02AtanP6 q11EdgeS002G032082P02AtanSeries
    q11EdgeS002G032082P02AtanDown_exact q11EdgeS002G032082P02AtanUp_exact q11EdgeS002G032082P02AtanH0_exact q11EdgeS002G032082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P02AtanDown = N3.frac (3579341831) (34359738368) := rfl
  have hBridge5 : q11EdgeS002G032082P02AtanUp = N3.frac (114538938593) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G032082P02AtanH0 = N3.frac (7918411797370311236340687514990115036708300140384765250646318981663241414011113684380593784818539526199517557) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_974f1b2870c0673d
  have hBridge7 : q11EdgeS002G032082P02AtanP6 = N3.frac (4422197263885421904357781359994791184819290073934574627014045568466041085325956995972722706518381457034729941219361) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_e491e404df1e2d42
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt10 : (0 : Int) * 34359738368 ≤ (3579341831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3579341831 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G032082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (3579341831 : Int) * (7918411797370311236340687514990115036708300140384765250646318981663241414011113684380593784818539526199517557 : Int) * (((3465 * 2 ^ 385 : Nat) : Int) : Int) = (28342702581411450805723550189703558302392119237382362696753569317236561948221568709399990658619611270452853643789026867 : Int) * 34359738368 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G032082P02AtanDown * q11EdgeS002G032082P02AtanH0) = N3.frac (28342702581411450805723550189703558302392119237382362696753569317236561948221568709399990658619611270452853643789026867) (((3465 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3579341831 : Int) * (4422197263885421904357781359994791184819290073934574627014045568466041085325956995972722706518381457034729941219361 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (15828555651558836213351488012181426029933737137357105719662595927750675359671838145792264918404779119579138098394629974389991 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G032082P02AtanDown * q11EdgeS002G032082P02AtanP6) = N3.frac (15828555651558836213351488012181426029933737137357105719662595927750675359671838145792264918404779119579138098394629974389991) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (15828555651558836213351488012181426029933737137357105719662595927750675359671838145792264918404779119579138098394629974389991 : Int) * 1 * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (1217581203966064324103960616321648156148749010565931209204815071365436566128602934291712686031136855352241392184202305722307 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G032082P02AtanDown * q11EdgeS002G032082P02AtanP6) / (13 : Rat)) = N3.frac (1217581203966064324103960616321648156148749010565931209204815071365436566128602934291712686031136855352241392184202305722307) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((28342702581411450805723550189703558302392119237382362696753569317236561948221568709399990658619611270452853643789026867 : Int) * ((1 * 2 ^ 455 : Nat) : Int) - (1217581203966064324103960616321648156148749010565931209204815071365436566128602934291712686031136855352241392184202305722307 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((3465 * 2 ^ 455 : Nat) : Int) : Int) = (33461157176095882875896887373903398133457919640723259719502359877525405726661992340892364997037893828470814269883776962042129845733697298853 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((1 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G032082P02AtanDown * q11EdgeS002G032082P02AtanH0) - ((q11EdgeS002G032082P02AtanDown * q11EdgeS002G032082P02AtanP6) / (13 : Rat))) = N3.frac (33461157176095882875896887373903398133457919640723259719502359877525405726661992340892364997037893828470814269883776962042129845733697298853) (((3465 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((28342702581411450805723550189703558302392119237382362696753569317236561948221568709399990658619611270452853643789026867 : Int) * ((1 * 2 ^ 455 : Nat) : Int) + (1217581203966064324103960616321648156148749010565931209204815071365436566128602934291712686031136855352241392184202305722307 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((3465 * 2 ^ 455 : Nat) : Int) : Int) = (33461157176104320713640372199669438580529028662445370550145581780805195095106554816295636215372535397385010048291367994889966367712352886363 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((1 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G032082P02AtanDown * q11EdgeS002G032082P02AtanH0) + ((q11EdgeS002G032082P02AtanDown * q11EdgeS002G032082P02AtanP6) / (13 : Rat))) = N3.frac (33461157176104320713640372199669438580529028662445370550145581780805195095106554816295636215372535397385010048291367994889966367712352886363) (((3465 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((114538938593 : Int) * 34359738368 - (3579341831 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge43 : (q11EdgeS002G032082P02AtanUp - q11EdgeS002G032082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((33461157176104320713640372199669438580529028662445370550145581780805195095106554816295636215372535397385010048291367994889966367712352886363 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 455 : Nat) : Int)) * (((3465 * 2 ^ 455 : Nat) : Int) : Int) = (33461157176397512256918223258276592057947723274030064595133899787182322528786659272824765023472923315999232571426971649247304727587456507483 : Int) * ((3465 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G032082P02AtanDown * q11EdgeS002G032082P02AtanH0) + ((q11EdgeS002G032082P02AtanDown * q11EdgeS002G032082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G032082P02AtanUp - q11EdgeS002G032082P02AtanDown)) = N3.frac (33461157176397512256918223258276592057947723274030064595133899787182322528786659272824765023472923315999232571426971649247304727587456507483) (((3465 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G032082P02AtanSeries.lo = N3.frac (33461157176095882875896887373903398133457919640723259719502359877525405726661992340892364997037893828470814269883776962042129845733697298853) (((3465 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_80405bcb36e2e7b6
  have hBridge52 : q11EdgeS002G032082P02AtanSeries.hi = N3.frac (33461157176397512256918223258276592057947723274030064595133899787182322528786659272824765023472923315999232571426971649247304727587456507483) (((3465 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_26b988d3de91356e
  have hInt53 : (((3465 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (33461157176095882875896887373903398133457919640723259719502359877525405726661992340892364997037893828470814269883776962042129845733697298853 : Int) * ((3465 * 2 ^ 455 : Nat) : Int) = (33461157176095882875896887373903398133457919640723259719502359877525405726661992340892364997037893828470814269883776962042129845733697298853 : Int) * ((3465 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G032082P02AtanDown * q11EdgeS002G032082P02AtanH0) - ((q11EdgeS002G032082P02AtanDown * q11EdgeS002G032082P02AtanP6) / (13 : Rat))) = q11EdgeS002G032082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (33461157176397512256918223258276592057947723274030064595133899787182322528786659272824765023472923315999232571426971649247304727587456507483 : Int) * ((3465 * 2 ^ 455 : Nat) : Int) = (33461157176397512256918223258276592057947723274030064595133899787182322528786659272824765023472923315999232571426971649247304727587456507483 : Int) * ((3465 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G032082P02AtanDown * q11EdgeS002G032082P02AtanH0) + ((q11EdgeS002G032082P02AtanDown * q11EdgeS002G032082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G032082P02AtanUp - q11EdgeS002G032082P02AtanDown)) = q11EdgeS002G032082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9ef1b40ba0f633a2 : q11EdgeS002G032082P02AtanShifted.lo = N3.frac (33461157176095882875896887373903398133457919640723259719502359877525405726661992340892364997037893828470814269883776962042129845733697298853) (((3465 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G032082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_61509a45a254c568 : q11EdgeS002G032082P02AtanShifted.hi = N3.frac (33461157176397512256918223258276592057947723274030064595133899787182322528786659272824765023472923315999232571426971649247304727587456507483) (((3465 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G032082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P02AtanShifted_exact : atanS q11EdgeS002G032082P02AtanReduced = q11EdgeS002G032082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G032082P02AtanReduced q11EdgeS002G032082P02AtanRatio q11EdgeS002G032082P02AtanIndex q11EdgeS002G032082P02AtanSeries q11EdgeS002G032082P02AtanShifted
    q11EdgeS002G032082P02AtanIndex_exact q11EdgeS002G032082P02AtanRatio_exact q11EdgeS002G032082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P02AtanSeries.lo = N3.frac (33461157176095882875896887373903398133457919640723259719502359877525405726661992340892364997037893828470814269883776962042129845733697298853) (((3465 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_80405bcb36e2e7b6
  have hBridge5 : q11EdgeS002G032082P02AtanSeries.hi = N3.frac (33461157176397512256918223258276592057947723274030064595133899787182322528786659272824765023472923315999232571426971649247304727587456507483) (((3465 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_26b988d3de91356e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 455 : Nat) : Int) + (33461157176095882875896887373903398133457919640723259719502359877525405726661992340892364997037893828470814269883776962042129845733697298853 : Int) * 1) * (((3465 * 2 ^ 455 : Nat) : Int) : Int) = (33461157176095882875896887373903398133457919640723259719502359877525405726661992340892364997037893828470814269883776962042129845733697298853 : Int) * 1 * ((3465 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G032082P02AtanSeries.lo) = N3.frac (33461157176095882875896887373903398133457919640723259719502359877525405726661992340892364997037893828470814269883776962042129845733697298853) (((3465 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 455 : Nat) : Int) + (33461157176397512256918223258276592057947723274030064595133899787182322528786659272824765023472923315999232571426971649247304727587456507483 : Int) * 1) * (((3465 * 2 ^ 455 : Nat) : Int) : Int) = (33461157176397512256918223258276592057947723274030064595133899787182322528786659272824765023472923315999232571426971649247304727587456507483 : Int) * 1 * ((3465 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G032082P02AtanSeries.hi) = N3.frac (33461157176397512256918223258276592057947723274030064595133899787182322528786659272824765023472923315999232571426971649247304727587456507483) (((3465 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G032082P02AtanShifted.lo = N3.frac (33461157176095882875896887373903398133457919640723259719502359877525405726661992340892364997037893828470814269883776962042129845733697298853) (((3465 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_9ef1b40ba0f633a2
  have hBridge17 : q11EdgeS002G032082P02AtanShifted.hi = N3.frac (33461157176397512256918223258276592057947723274030064595133899787182322528786659272824765023472923315999232571426971649247304727587456507483) (((3465 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_61509a45a254c568
  have hInt18 : (((3465 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (33461157176095882875896887373903398133457919640723259719502359877525405726661992340892364997037893828470814269883776962042129845733697298853 : Int) * ((3465 * 2 ^ 455 : Nat) : Int) = (33461157176095882875896887373903398133457919640723259719502359877525405726661992340892364997037893828470814269883776962042129845733697298853 : Int) * ((3465 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G032082P02AtanSeries.lo) = q11EdgeS002G032082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (33461157176397512256918223258276592057947723274030064595133899787182322528786659272824765023472923315999232571426971649247304727587456507483 : Int) * ((3465 * 2 ^ 455 : Nat) : Int) = (33461157176397512256918223258276592057947723274030064595133899787182322528786659272824765023472923315999232571426971649247304727587456507483 : Int) * ((3465 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G032082P02AtanSeries.hi) = q11EdgeS002G032082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G032082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_220d20394e5f39e7 : q11EdgeS002G032082P02AtanPositive.lo = N3.frac (9020090961070405423496254056870827084091615426177156893318683097326801694484157505460188332595275307048768525798325267067836530913490320047111934465341777) (((66089630126953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G032082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c2c2f87169601f78 : q11EdgeS002G032082P02AtanPositive.hi = N3.frac (9020090961076158547402068674778754249408616465866778699101271579060450248954313213728075175547151007470990273685098124165323443636417701272991724439013039) (((66089630126953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G032082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P02AtanPositive_exact : atanP q11EdgeS002G032082P02AtanMagnitude = q11EdgeS002G032082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G032082P02AtanMagnitude q11EdgeS002G032082P02AtanReduced q11EdgeS002G032082P02AtanShifted q11EdgeS002G032082P02AtanPositive
    q11EdgeS002G032082P02AtanReduced_exact q11EdgeS002G032082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P02AtanMagnitude = N3.frac (9507674528650426123541) (990438774350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt7 : (1 : Int) * 990438774350000000000 < (9507674528650426123541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8517235754300426123540 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G032082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G032082P02AtanShifted.lo = N3.frac (33461157176095882875896887373903398133457919640723259719502359877525405726661992340892364997037893828470814269883776962042129845733697298853) (((3465 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_9ef1b40ba0f633a2
  have hBridge24 : q11EdgeS002G032082P02AtanShifted.hi = N3.frac (33461157176397512256918223258276592057947723274030064595133899787182322528786659272824765023472923315999232571426971649247304727587456507483) (((3465 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_61509a45a254c568
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 455 : Nat) : Int) - (33461157176397512256918223258276592057947723274030064595133899787182322528786659272824765023472923315999232571426971649247304727587456507483 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 455 : Nat) : Int) : Int) = (9020090961070405423496254056870827084091615426177156893318683097326801694484157505460188332595275307048768525798325267067836530913490320047111934465341777 : Int) * 100000000000000000000 * ((3465 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G032082P02AtanShifted.hi) = N3.frac (9020090961070405423496254056870827084091615426177156893318683097326801694484157505460188332595275307048768525798325267067836530913490320047111934465341777) (((66089630126953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 455 : Nat) : Int) - (33461157176095882875896887373903398133457919640723259719502359877525405726661992340892364997037893828470814269883776962042129845733697298853 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 455 : Nat) : Int) : Int) = (9020090961076158547402068674778754249408616465866778699101271579060450248954313213728075175547151007470990273685098124165323443636417701272991724439013039 : Int) * 200000000000000000000 * ((3465 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G032082P02AtanShifted.lo) = N3.frac (9020090961076158547402068674778754249408616465866778699101271579060450248954313213728075175547151007470990273685098124165323443636417701272991724439013039) (((66089630126953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G032082P02AtanPositive.lo = N3.frac (9020090961070405423496254056870827084091615426177156893318683097326801694484157505460188332595275307048768525798325267067836530913490320047111934465341777) (((66089630126953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_220d20394e5f39e7
  have hBridge46 : q11EdgeS002G032082P02AtanPositive.hi = N3.frac (9020090961076158547402068674778754249408616465866778699101271579060450248954313213728075175547151007470990273685098124165323443636417701272991724439013039) (((66089630126953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_c2c2f87169601f78
  have hInt47 : (((66089630126953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (9020090961070405423496254056870827084091615426177156893318683097326801694484157505460188332595275307048768525798325267067836530913490320047111934465341777 : Int) * ((66089630126953125 * 2 ^ 455 : Nat) : Int) = (9020090961070405423496254056870827084091615426177156893318683097326801694484157505460188332595275307048768525798325267067836530913490320047111934465341777 : Int) * ((66089630126953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G032082P02AtanShifted.hi) = q11EdgeS002G032082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (9020090961076158547402068674778754249408616465866778699101271579060450248954313213728075175547151007470990273685098124165323443636417701272991724439013039 : Int) * ((66089630126953125 * 2 ^ 455 : Nat) : Int) = (9020090961076158547402068674778754249408616465866778699101271579060450248954313213728075175547151007470990273685098124165323443636417701272991724439013039 : Int) * ((66089630126953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G032082P02AtanShifted.lo) = q11EdgeS002G032082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G032082P02AtanValue_exact : atanI q11EdgeS002G032082P02AtanArgument = q11EdgeS002G032082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G032082P02AtanArgument q11EdgeS002G032082P02AtanMagnitude q11EdgeS002G032082P02AtanPositive q11EdgeS002G032082P02AtanValue
    q11EdgeS002G032082P02AtanMagnitude_exact q11EdgeS002G032082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P02AtanArgument = N3.frac (9507674528650426123541) (990438774350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt7 : (0 : Int) * 990438774350000000000 ≤ (9507674528650426123541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9507674528650426123541 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G032082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G032082P02AtanPositive.lo = N3.frac (9020090961070405423496254056870827084091615426177156893318683097326801694484157505460188332595275307048768525798325267067836530913490320047111934465341777) (((66089630126953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_220d20394e5f39e7
  have hBridge10 : q11EdgeS002G032082P02AtanPositive.hi = N3.frac (9020090961076158547402068674778754249408616465866778699101271579060450248954313213728075175547151007470990273685098124165323443636417701272991724439013039) (((66089630126953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_c2c2f87169601f78
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1612981533139 : Int) * ((66089630126953125 * 2 ^ 455 : Nat) : Int) ≤ (9020090961070405423496254056870827084091615426177156893318683097326801694484157505460188332595275307048768525798325267067836530913490320047111934465341777 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1476434726797375488927323127903961994101911608205464001912284239635331583745874774602407958074523046632652439831520190482790398160214471664173485446397952 rfl
  have hInt13 : (9020090961070405423496254056870827084091615426177156893318683097326801694484157505460188332595275307048768525798325267067836530913490320047111934465341777 : Int) * 1099511627776 < ((1612981533139 : Int)+1) * ((66089630126953125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4672237586884943543673768166851740426638731250147946835185771278335652628443880607051039284902016881756122309596488370405142694230287928335826514553602047 rfl
  have hBridge14 : (rdn q11EdgeS002G032082P02AtanPositive.lo) = N3.frac (1612981533139) 1099511627776 := root129_rdn_cert (1612981533139 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1612981533141 : Int)-1) * ((66089630126953125 * 2 ^ 455 : Nat) : Int) < (9020090961076158547402068674778754249408616465866778699101271579060450248954313213728075175547151007470990273685098124165323443636417701272991724439013039 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1653389043594305903566709064893523769181722239690444274526593318654651381358563554739484918755147619657389937235581756437586713277702283316466949778571263 rfl
  have hInt17 : (9020090961076158547402068674778754249408616465866778699101271579060450248954313213728075175547151007470990273685098124165323443636417701272991724439013039 : Int) * 1099511627776 ≤ (1612981533141 : Int) * ((66089630126953125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4495283270088013129034382229862178651558920618662966562571462199316332830831191826913962324221392308731384812192426804450346379112800116683533050221428736 rfl
  have hBridge18 : (rup q11EdgeS002G032082P02AtanPositive.hi) = N3.frac (1612981533141) 1099511627776 := root129_rup_cert (1612981533141 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G032082P02AtanValue.lo = N3.frac (1612981533139) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G032082P02AtanValue.hi = N3.frac (1612981533141) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1612981533139 : Int) * 1099511627776 = (1612981533139 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G032082P02AtanPositive.lo) = q11EdgeS002G032082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1612981533141 : Int) * 1099511627776 = (1612981533141 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G032082P02AtanPositive.hi) = q11EdgeS002G032082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G032082P02 : EV := ⟨⟨((-214346051343 : Rat) / 549755813888), ((-428692102681 : Rat) / 1099511627776)⟩, ⟨((352175516605 : Rat) / 549755813888), ((1408702066423 : Rat) / 2199023255552)⟩, ⟨((1612981533139 : Rat) / 1099511627776), ((1612981533141 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G032082P02AtU_exact : edge q11EdgeS002G032082P02U q11EdgeS002G032082Y = q11EdgeS002G032082P02 := by
  refine q11Edge082_exact q11EdgeS002G032082P02U q11EdgeS002G032082Y q11EdgeS002G032082P02LogArgument q11EdgeS002G032082P02AtanArgument q11EdgeS002G032082P02LogValue q11EdgeS002G032082P02AtanValue q11EdgeS002G032082P02
    q11EdgeS002G032082P02LogArgument_exact q11EdgeS002G032082P02AtanArgument_exact q11EdgeS002G032082P02LogValue_exact q11EdgeS002G032082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P02U = N3.frac (9507674528650426123541) (5037412290602236045000) := rfl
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
  have hInt18 : (0 : Int) * 5037412290602236045000 ≤ (9507674528650426123541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9507674528650426123541 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G032082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1007482458120447209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1007482458120447208 rfl
  have hInt22 : (0 : Int) * 1007482458120447209 ≤ (198087754870000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198087754870000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G032082P02LogValue.lo = N3.frac (352175516605) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G032082P02LogValue.hi = N3.frac (1408702066423) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (352175516605 : Int) * (549755813888 : Int) = (352175516605 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P02LogValue.lo) = N3.frac (352175516605) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1408702066423 : Int) * (2199023255552 : Int) = (1408702066423 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P02LogValue.hi) = N3.frac (1408702066423) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G032082P02AtanValue.lo = N3.frac (1612981533139) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G032082P02AtanValue.hi = N3.frac (1612981533141) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((352175516605 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-197580297283 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P02LogValue.lo) - (1 : Rat)) = N3.frac (-197580297283) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2769346693709446650591665192960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9507674528650426123541 : Int) * (-197580297283 : Int) * (2769346693709446650591665192960000 : Int) = (-1878529159840758094273860064639103 : Int) * 5037412290602236045000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P02LogValue.lo) - (1 : Rat))) = N3.frac (-1878529159840758094273860064639103) (2769346693709446650591665192960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8654208417842020783098953728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (198087754870000000 : Int) * (1612981533139 : Int) * (8654208417842020783098953728 : Int) = (2496186644892773544038515625 : Int) * 1007482458120447209 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G032082Y * q11EdgeS002G032082P02AtanValue.lo) = N3.frac (2496186644892773544038515625) (8654208417842020783098953728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2769346693709446650591665192960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8654208417842020783098953728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2769346693709446650591665192960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1878529159840758094273860064639103 : Int) * 8654208417842020783098953728 + (2496186644892773544038515625 : Int) * 2769346693709446650591665192960000) * (2769346693709446650591665192960000 : Int) = (-1079749433475070560181535064639103 : Int) * 2769346693709446650591665192960000 * 8654208417842020783098953728 := rfl
  have hBridge57 : ((q11EdgeS002G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P02AtanValue.lo)) = N3.frac (-1079749433475070560181535064639103) (2769346693709446650591665192960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1408702066423 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-790321189129 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P02LogValue.hi) - (1 : Rat)) = N3.frac (-790321189129) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11077386774837786602366660771840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9507674528650426123541 : Int) * (-790321189129 : Int) * (11077386774837786602366660771840000 : Int) = (-7514116639334509353509488980185789 : Int) * 5037412290602236045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P02LogValue.hi) - (1 : Rat))) = N3.frac (-7514116639334509353509488980185789) (11077386774837786602366660771840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8654208417842020783098953728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (198087754870000000 : Int) * (1612981533141 : Int) * (8654208417842020783098953728 : Int) = (2496186644895868665208359375 : Int) * 1007482458120447209 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G032082Y * q11EdgeS002G032082P02AtanValue.hi) = N3.frac (2496186644895868665208359375) (8654208417842020783098953728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11077386774837786602366660771840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8654208417842020783098953728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11077386774837786602366660771840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-7514116639334509353509488980185789 : Int) * 8654208417842020783098953728 + (2496186644895868665208359375 : Int) * 11077386774837786602366660771840000) * (11077386774837786602366660771840000 : Int) = (-4318997733867797462042788980185789 : Int) * 11077386774837786602366660771840000 * 8654208417842020783098953728 := rfl
  have hBridge77 : ((q11EdgeS002G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P02AtanValue.hi)) = N3.frac (-4318997733867797462042788980185789) (11077386774837786602366660771840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2769346693709446650591665192960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-428692102686 : Int) * 2769346693709446650591665192960000 ≤ (-1079749433475070560181535064639103 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2436037842025108576378806780035072 rfl
  have hInt80 : (-1079749433475070560181535064639103 : Int) * 1099511627776 < ((-428692102686 : Int)+1) * 2769346693709446650591665192960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 333308851684338074212858412924927 rfl
  have hBridge81 : (rdn ((q11EdgeS002G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P02AtanValue.lo))) = N3.frac (-428692102686) 1099511627776 := root129_rdn_cert (-428692102686 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11077386774837786602366660771840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-428692102681 : Int)-1) * 11077386774837786602366660771840000 < (-4318997733867797462042788980185789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1151996156823958048142779782004735 rfl
  have hInt84 : (-4318997733867797462042788980185789 : Int) * 1099511627776 ≤ (-428692102681 : Int) * 11077386774837786602366660771840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9925390618013828554223880989835264 rfl
  have hBridge85 : (rup ((q11EdgeS002G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P02AtanValue.hi))) = N3.frac (-428692102681) 1099511627776 := root129_rup_cert (-428692102681 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G032082P02.g.lo = N3.frac (-214346051343) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-428692102686 : Int) * 549755813888 = (-214346051343 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P02AtanValue.lo))) = q11EdgeS002G032082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G032082P02.g.hi = N3.frac (-428692102681) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-428692102681 : Int) * 1099511627776 = (-428692102681 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P02AtanValue.hi))) = q11EdgeS002G032082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G032082P02.l.lo = N3.frac (352175516605) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (352175516605 : Int) * 549755813888 = (352175516605 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P02LogValue.lo) = q11EdgeS002G032082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G032082P02.l.hi = N3.frac (1408702066423) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1408702066423 : Int) * 2199023255552 = (1408702066423 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P02LogValue.hi) = q11EdgeS002G032082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G032082P02.a.lo = N3.frac (1612981533139) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1612981533139 : Int) * 1099511627776 = (1612981533139 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G032082P02AtanValue.lo = q11EdgeS002G032082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G032082P02.a.hi = N3.frac (1612981533141) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1612981533141 : Int) * 1099511627776 = (1612981533141 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G032082P02AtanValue.hi = q11EdgeS002G032082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G032082P02_exact : edge (q11EdgeS002G032082X - pinnedEdge 2) q11EdgeS002G032082Y = q11EdgeS002G032082P02 := by
  rw [q11EdgeS002G032082P02U_exact]
  exact q11EdgeS002G032082P02AtU_exact

end Li2Lean.P0.Q11Data
end
