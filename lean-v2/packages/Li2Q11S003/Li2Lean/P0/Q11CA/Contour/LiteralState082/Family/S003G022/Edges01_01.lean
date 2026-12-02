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
def q11EdgeS003G022082P01U : Rat := ((5051411117159087306927 : Rat) / 2551578223230983802500)
def q11EdgeS003G022082P01LogArgument : Rat := ((26192957675672423867320211586143285502183329 : Rat) / 6510551429266584209702819432017359006250000)
def q11EdgeS003G022082P01AtanArgument : Rat := ((721630159594155329561 : Rat) / 117473696675000000000)
theorem q11EdgeS003G022082P01U_exact : q11EdgeS003G022082X - pinnedEdge 1 = q11EdgeS003G022082P01U := by
  have hBridge1 : q11EdgeS003G022082X = N3.frac (12016505901741412465729) (5103156446461967605000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2551578223230983802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12016505901741412465729 : Int) * 32 - (12 : Int) * 5103156446461967605000) * (2551578223230983802500 : Int) = (5051411117159087306927 : Int) * 5103156446461967605000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G022082X - pinnedEdge 1) = N3.frac (5051411117159087306927) (2551578223230983802500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G022082P01U = N3.frac (5051411117159087306927) (2551578223230983802500) := rfl
  have hInt9 : (2551578223230983802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2551578223230983802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5051411117159087306927 : Int) * 2551578223230983802500 = (5051411117159087306927 : Int) * 2551578223230983802500 := rfl
  have hBridge12 : (q11EdgeS003G022082X - pinnedEdge 1) = q11EdgeS003G022082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G022082P01LogArgument_exact : q11EdgeS003G022082P01U ^ 2 + q11EdgeS003G022082Y ^ 2 = q11EdgeS003G022082P01LogArgument := by
  have hBridge1 : q11EdgeS003G022082P01U = N3.frac (5051411117159087306927) (2551578223230983802500) := rfl
  have hInt2 : (2551578223230983802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2551578223230983802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6510551429266584209702819432017359006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5051411117159087306927 : Int) * (5051411117159087306927 : Int) * (6510551429266584209702819432017359006250000 : Int) = (25516754274558418470594586586143285502183329 : Int) * 2551578223230983802500 * 2551578223230983802500 := rfl
  have hBridge6 : (q11EdgeS003G022082P01U * q11EdgeS003G022082P01U) = N3.frac (25516754274558418470594586586143285502183329) (6510551429266584209702819432017359006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P01U ^ 2) = (q11EdgeS003G022082P01U * q11EdgeS003G022082P01U) := pow_two q11EdgeS003G022082P01U
  have hBridge8 : (q11EdgeS003G022082P01U ^ 2) = N3.frac (25516754274558418470594586586143285502183329) (6510551429266584209702819432017359006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082Y = N3.frac (328926350690000000) (1020631289292393521) := rfl
  have hInt10 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1041688228682653473552451109122777441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (328926350690000000 : Int) * (328926350690000000 : Int) * (1041688228682653473552451109122777441 : Int) = (108192544178240863476100000000000000 : Int) * 1020631289292393521 * 1020631289292393521 := rfl
  have hBridge14 : (q11EdgeS003G022082Y * q11EdgeS003G022082Y) = N3.frac (108192544178240863476100000000000000) (1041688228682653473552451109122777441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G022082Y ^ 2) = (q11EdgeS003G022082Y * q11EdgeS003G022082Y) := pow_two q11EdgeS003G022082Y
  have hBridge16 : (q11EdgeS003G022082Y ^ 2) = N3.frac (108192544178240863476100000000000000) (1041688228682653473552451109122777441) := hBridge15.trans hBridge14
  have hInt17 : (6510551429266584209702819432017359006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1041688228682653473552451109122777441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6510551429266584209702819432017359006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25516754274558418470594586586143285502183329 : Int) * 1041688228682653473552451109122777441 + (108192544178240863476100000000000000 : Int) * 6510551429266584209702819432017359006250000) * (6510551429266584209702819432017359006250000 : Int) = (26192957675672423867320211586143285502183329 : Int) * 6510551429266584209702819432017359006250000 * 1041688228682653473552451109122777441 := rfl
  have hBridge21 : ((q11EdgeS003G022082P01U ^ 2) + (q11EdgeS003G022082Y ^ 2)) = N3.frac (26192957675672423867320211586143285502183329) (6510551429266584209702819432017359006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G022082P01LogArgument = N3.frac (26192957675672423867320211586143285502183329) (6510551429266584209702819432017359006250000) := rfl
  have hInt23 : (6510551429266584209702819432017359006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6510551429266584209702819432017359006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26192957675672423867320211586143285502183329 : Int) * 6510551429266584209702819432017359006250000 = (26192957675672423867320211586143285502183329 : Int) * 6510551429266584209702819432017359006250000 := rfl
  have hBridge26 : ((q11EdgeS003G022082P01U ^ 2) + (q11EdgeS003G022082Y ^ 2)) = q11EdgeS003G022082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G022082P01AtanArgument_exact : q11EdgeS003G022082P01U / q11EdgeS003G022082Y = q11EdgeS003G022082P01AtanArgument := by
  have hBridge1 : q11EdgeS003G022082P01U = N3.frac (5051411117159087306927) (2551578223230983802500) := rfl
  have hBridge2 : q11EdgeS003G022082Y = N3.frac (328926350690000000) (1020631289292393521) := rfl
  have hInt3 : (2551578223230983802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (117473696675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (328926350690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5051411117159087306927 : Int) * 1020631289292393521 * (117473696675000000000 : Int) = (721630159594155329561 : Int) * 2551578223230983802500 * (328926350690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G022082P01U / q11EdgeS003G022082Y) = N3.frac (721630159594155329561) (117473696675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G022082P01AtanArgument = N3.frac (721630159594155329561) (117473696675000000000) := rfl
  have hInt10 : (117473696675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (117473696675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (721630159594155329561 : Int) * 117473696675000000000 = (721630159594155329561 : Int) * 117473696675000000000 := rfl
  have hBridge13 : (q11EdgeS003G022082P01U / q11EdgeS003G022082Y) = q11EdgeS003G022082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G022082P01LogK : Int := 2
def q11EdgeS003G022082P01LogDown : Rat := ((1105876431633 : Rat) / 1099511627776)
def q11EdgeS003G022082P01LogUp : Rat := ((552938215817 : Rat) / 549755813888)
def q11EdgeS003G022082P01LogY : Rat := ((6364803857 : Rat) / 2205388059409)
theorem q11EdgeS003G022082P01LogK_exact : logRed q11EdgeS003G022082P01LogArgument = q11EdgeS003G022082P01LogK := by
  have hBridge1 : q11EdgeS003G022082P01LogArgument = N3.frac (26192957675672423867320211586143285502183329) (6510551429266584209702819432017359006250000) := rfl
  have hInt2 : (6510551429266584209702819432017359006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-891217800814971518772280338080415398119231 : Int) * 26192957675672423867320211586143285502183329 + (3585507370637892855050248813325935468213242 : Int) * 6510551429266584209702819432017359006250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G022082P01LogArgument.num = (26192957675672423867320211586143285502183329 : Int) ∧ q11EdgeS003G022082P01LogArgument.den = (6510551429266584209702819432017359006250000 : Nat) := N3.canonical hInt2 (-891217800814971518772280338080415398119231) (3585507370637892855050248813325935468213242) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 26192957675672423867320211586143285502183329 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (26192957675672423867320211586143285502183329 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 26192957675672423867320211586143285502183329 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6510551429266584209702819432017359006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6510551429266584209702819432017359006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6510551429266584209702819432017359006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6510551429266584209702819432017359006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26192957675672423867320211586143285502183329 : Int) * 1 * (26042205717066336838811277728069436025000000 : Int) = (26192957675672423867320211586143285502183329 : Int) * 6510551429266584209702819432017359006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G022082P01LogArgument / pow2z (2 : Int)) = N3.frac (26192957675672423867320211586143285502183329) (26042205717066336838811277728069436025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (26192957675672423867320211586143285502183329 : Int) * 3 ≤ (4 : Int) * 26042205717066336838811277728069436025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25589949841248075753284476153847887593450013 rfl
  have hBridge42 : (q11EdgeS003G022082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (26042205717066336838811277728069436025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26042205717066336838811277728069436024999999 rfl
  have hInt45 : (2 : Int) * 26042205717066336838811277728069436025000000 ≤ (26192957675672423867320211586143285502183329 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26494461592884597924338079302290984456549987 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G022082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G022082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G022082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 26192957675672423867320211586143285502183329 : Int) - (Nat.log2 6510551429266584209702819432017359006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G022082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G022082P01LogDown_exact : rdn (q11EdgeS003G022082P01LogArgument / pow2z q11EdgeS003G022082P01LogK) = q11EdgeS003G022082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G022082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G022082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G022082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P01LogArgument = N3.frac (26192957675672423867320211586143285502183329) (6510551429266584209702819432017359006250000) := rfl
  have hInt10 : (6510551429266584209702819432017359006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26192957675672423867320211586143285502183329 : Int) * 1 * (26042205717066336838811277728069436025000000 : Int) = (26192957675672423867320211586143285502183329 : Int) * 6510551429266584209702819432017359006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P01LogArgument / pow2z q11EdgeS003G022082P01LogK) = N3.frac (26192957675672423867320211586143285502183329) (26042205717066336838811277728069436025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (26042205717066336838811277728069436025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1105876431633 : Int) * 26042205717066336838811277728069436025000000 ≤ (26192957675672423867320211586143285502183329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4627649261249576670383455100513891935546304 rfl
  have hInt18 : (26192957675672423867320211586143285502183329 : Int) * 1099511627776 < ((1105876431633 : Int)+1) * 26042205717066336838811277728069436025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21414556455816760168427822627555544089453695 rfl
  have hBridge19 : (rdn (q11EdgeS003G022082P01LogArgument / pow2z q11EdgeS003G022082P01LogK)) = N3.frac (1105876431633) 1099511627776 := root129_rdn_cert (1105876431633 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G022082P01LogDown = N3.frac (1105876431633) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1105876431633 : Int) * 1099511627776 = (1105876431633 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G022082P01LogArgument / pow2z q11EdgeS003G022082P01LogK)) = q11EdgeS003G022082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G022082P01LogUp_exact : rup (q11EdgeS003G022082P01LogArgument / pow2z q11EdgeS003G022082P01LogK) = q11EdgeS003G022082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G022082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G022082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G022082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P01LogArgument = N3.frac (26192957675672423867320211586143285502183329) (6510551429266584209702819432017359006250000) := rfl
  have hInt10 : (6510551429266584209702819432017359006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26192957675672423867320211586143285502183329 : Int) * 1 * (26042205717066336838811277728069436025000000 : Int) = (26192957675672423867320211586143285502183329 : Int) * 6510551429266584209702819432017359006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P01LogArgument / pow2z q11EdgeS003G022082P01LogK) = N3.frac (26192957675672423867320211586143285502183329) (26042205717066336838811277728069436025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (26042205717066336838811277728069436025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1105876431634 : Int)-1) * 26042205717066336838811277728069436025000000 < (26192957675672423867320211586143285502183329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4627649261249576670383455100513891935546303 rfl
  have hInt18 : (26192957675672423867320211586143285502183329 : Int) * 1099511627776 ≤ (1105876431634 : Int) * 26042205717066336838811277728069436025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21414556455816760168427822627555544089453696 rfl
  have hBridge19 : (rup (q11EdgeS003G022082P01LogArgument / pow2z q11EdgeS003G022082P01LogK)) = N3.frac (1105876431634) 1099511627776 := root129_rup_cert (1105876431634 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G022082P01LogUp = N3.frac (552938215817) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1105876431634 : Int) * 549755813888 = (552938215817 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G022082P01LogArgument / pow2z q11EdgeS003G022082P01LogK)) = q11EdgeS003G022082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G022082P01LogY_exact : logCoordinate q11EdgeS003G022082P01LogDown = q11EdgeS003G022082P01LogY := by
  have hBridge1 : q11EdgeS003G022082P01LogDown = N3.frac (1105876431633) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1105876431633 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (6364803857 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G022082P01LogDown - (1 : Rat)) = N3.frac (6364803857) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1105876431633 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2205388059409 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G022082P01LogDown + (1 : Rat)) = N3.frac (2205388059409) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2205388059409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2205388059409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6364803857 : Int) * 1099511627776 * (2205388059409 : Int) = (6364803857 : Int) * 1099511627776 * (2205388059409 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G022082P01LogDown - (1 : Rat)) / (q11EdgeS003G022082P01LogDown + (1 : Rat))) = N3.frac (6364803857) (2205388059409) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G022082P01LogDown = ((q11EdgeS003G022082P01LogDown - (1 : Rat)) / (q11EdgeS003G022082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G022082P01LogDown = N3.frac (6364803857) (2205388059409) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G022082P01LogY = N3.frac (6364803857) (2205388059409) := rfl
  have hInt23 : (2205388059409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2205388059409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6364803857 : Int) * 2205388059409 = (6364803857 : Int) * 2205388059409 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G022082P01LogDown = q11EdgeS003G022082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G022082P01LogH0 : Rat := ((9430932429451959663554989168870764609367157328329659083148344155350738936315045775645212957610766720939900945741316097419354348 : Rat) / 9430906245550693243665113762945678523751888401822688207122656121289086514439236368265859871971779886760553716538617128265639465)
def q11EdgeS003G022082P01LogH1 : Rat := ((646344868874517591465053563920469144464162145124372073102183807736200511645394836628789153743863847267 : Rat) / 1939024916323262925754522074594440265129935136760177277878495239836666689899062296645061482992392480265)
def q11EdgeS003G022082P01LogH2 : Rat := ((79734436902894387238913424470988705632182693580044651770760333039961682357088 : Rat) / 398669812659439922015030223566785262820496360714278253286103611321615937817065)
def q11EdgeS003G022082P01LogH3 : Rat := ((2341952505943253266403114304521257283643427074788015 : Rat) / 16393561339818881511854090992532351148214616006633973)
def q11EdgeS003G022082P01LogH4 : Rat := ((53501466014974986786410132 : Rat) / 481509912765795696429498819)
def q11EdgeS003G022082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G022082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G022082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G022082P01LogP1 : Rat := ((40510728138082076449 : Rat) / 4863736492583794913429281)
def q11EdgeS003G022082P01LogP2 : Rat := ((1641119094277594900467949580467480449601 : Rat) / 23655932669291315312920766222990405697279388176961)
def q11EdgeS003G022082P01LogP3 : Rat := ((66482929470495135744996675646300173183491932128218173546849 : Rat) / 115056222989737351230888953410327637177632427334568038466407968635386995041)
def q11EdgeS003G022082P01LogP4 : Rat := ((2693271881602513419187022111834754058032612750165580230116536205919153101059201 : Rat) / 559603150454044134416889487617443077959577240046227208622942349159211165916035294847059591051195521)
def q11EdgeS003G022082P01LogP5 : Rat := ((109106404997540199094415768481254073266875327747661991968004193283537365832170708422120015356857249 : Rat) / 2721762264228194298316050148036270858225653218419246235821834378438408806475970091851619010670066345385441188034232937450401)
def q11EdgeS003G022082P01LogP6 : Rat := ((4419979910978830630525624944160855573426067380525713777958596732906388083993540100441689389439131072225888672797828801 : Rat) / 13237934448664165789406289783388670732000152119084373417605493969814444614292034485684802598692867902355678426089910823754338021114406843231758591681)
theorem q11EdgeS003G022082P01LogH6_exact : hsum (q11EdgeS003G022082P01LogY ^ 2) 6 0 = q11EdgeS003G022082P01LogH6 := by
  have hBridge1 : q11EdgeS003G022082P01LogY = N3.frac (6364803857) (2205388059409) := rfl
  have hInt2 : (2205388059409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2205388059409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4863736492583794913429281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6364803857 : Int) * (6364803857 : Int) * (4863736492583794913429281 : Int) = (40510728138082076449 : Int) * 2205388059409 * 2205388059409 := rfl
  have hBridge6 : (q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogY) = N3.frac (40510728138082076449) (4863736492583794913429281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P01LogY ^ 2) = (q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogY) := pow_two q11EdgeS003G022082P01LogY
  have hBridge8 : (q11EdgeS003G022082P01LogY ^ 2) = N3.frac (40510728138082076449) (4863736492583794913429281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G022082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G022082P01LogH5_exact : hsum (q11EdgeS003G022082P01LogY ^ 2) 5 1 = q11EdgeS003G022082P01LogH5 := by
  have hBridge1 : q11EdgeS003G022082P01LogY = N3.frac (6364803857) (2205388059409) := rfl
  have hInt2 : (2205388059409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2205388059409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4863736492583794913429281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6364803857 : Int) * (6364803857 : Int) * (4863736492583794913429281 : Int) = (40510728138082076449 : Int) * 2205388059409 * 2205388059409 := rfl
  have hBridge6 : (q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogY) = N3.frac (40510728138082076449) (4863736492583794913429281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P01LogY ^ 2) = (q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogY) := pow_two q11EdgeS003G022082P01LogY
  have hBridge8 : (q11EdgeS003G022082P01LogY ^ 2) = N3.frac (40510728138082076449) (4863736492583794913429281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4863736492583794913429281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40510728138082076449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4863736492583794913429281 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G022082P01LogY ^ 2) * q11EdgeS003G022082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G022082P01LogY ^ 2) * q11EdgeS003G022082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G022082P01LogY ^ 2) * q11EdgeS003G022082P01LogH6)) = q11EdgeS003G022082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P01LogY ^ 2) 5 0 q11EdgeS003G022082P01LogH6 q11EdgeS003G022082P01LogH5 q11EdgeS003G022082P01LogH6_exact hBridge32
theorem q11EdgeS003G022082P01LogH4_exact : hsum (q11EdgeS003G022082P01LogY ^ 2) 4 2 = q11EdgeS003G022082P01LogH4 := by
  have hBridge1 : q11EdgeS003G022082P01LogY = N3.frac (6364803857) (2205388059409) := rfl
  have hInt2 : (2205388059409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2205388059409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4863736492583794913429281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6364803857 : Int) * (6364803857 : Int) * (4863736492583794913429281 : Int) = (40510728138082076449 : Int) * 2205388059409 * 2205388059409 := rfl
  have hBridge6 : (q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogY) = N3.frac (40510728138082076449) (4863736492583794913429281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P01LogY ^ 2) = (q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogY) := pow_two q11EdgeS003G022082P01LogY
  have hBridge8 : (q11EdgeS003G022082P01LogY ^ 2) = N3.frac (40510728138082076449) (4863736492583794913429281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P01LogH4 = N3.frac (53501466014974986786410132) (481509912765795696429498819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4863736492583794913429281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53501101418421744047722091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40510728138082076449 : Int) * (1 : Int) * (53501101418421744047722091 : Int) = (40510728138082076449 : Int) * 4863736492583794913429281 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G022082P01LogY ^ 2) * q11EdgeS003G022082P01LogH5) = N3.frac (40510728138082076449) (53501101418421744047722091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53501101418421744047722091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (481509912765795696429498819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53501101418421744047722091 + (40510728138082076449 : Int) * 9) * (481509912765795696429498819 : Int) = (53501466014974986786410132 : Int) * 9 * 53501101418421744047722091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G022082P01LogY ^ 2) * q11EdgeS003G022082P01LogH5)) = N3.frac (53501466014974986786410132) (481509912765795696429498819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (481509912765795696429498819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (481509912765795696429498819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53501466014974986786410132 : Int) * 481509912765795696429498819 = (53501466014974986786410132 : Int) * 481509912765795696429498819 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G022082P01LogY ^ 2) * q11EdgeS003G022082P01LogH5)) = q11EdgeS003G022082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P01LogY ^ 2) 4 1 q11EdgeS003G022082P01LogH5 q11EdgeS003G022082P01LogH4 q11EdgeS003G022082P01LogH5_exact hBridge32
theorem q11EdgeS003G022082P01LogH3_exact : hsum (q11EdgeS003G022082P01LogY ^ 2) 3 3 = q11EdgeS003G022082P01LogH3 := by
  have hBridge1 : q11EdgeS003G022082P01LogY = N3.frac (6364803857) (2205388059409) := rfl
  have hInt2 : (2205388059409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2205388059409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4863736492583794913429281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6364803857 : Int) * (6364803857 : Int) * (4863736492583794913429281 : Int) = (40510728138082076449 : Int) * 2205388059409 * 2205388059409 := rfl
  have hBridge6 : (q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogY) = N3.frac (40510728138082076449) (4863736492583794913429281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P01LogY ^ 2) = (q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogY) := pow_two q11EdgeS003G022082P01LogY
  have hBridge8 : (q11EdgeS003G022082P01LogY ^ 2) = N3.frac (40510728138082076449) (4863736492583794913429281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P01LogH3 = N3.frac (2341952505943253266403114304521257283643427074788015) (16393561339818881511854090992532351148214616006633973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P01LogH4 = N3.frac (53501466014974986786410132) (481509912765795696429498819) := rfl
  have hInt19 : (4863736492583794913429281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (481509912765795696429498819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2341937334259840215979155856076050164030659429519139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40510728138082076449 : Int) * (53501466014974986786410132 : Int) * (2341937334259840215979155856076050164030659429519139 : Int) = (2167383344721489136921206458159944681092181268 : Int) * 4863736492583794913429281 * 481509912765795696429498819 := rfl
  have hBridge23 : ((q11EdgeS003G022082P01LogY ^ 2) * q11EdgeS003G022082P01LogH4) = N3.frac (2167383344721489136921206458159944681092181268) (2341937334259840215979155856076050164030659429519139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2341937334259840215979155856076050164030659429519139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16393561339818881511854090992532351148214616006633973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2341937334259840215979155856076050164030659429519139 + (2167383344721489136921206458159944681092181268 : Int) * 7) * (16393561339818881511854090992532351148214616006633973 : Int) = (2341952505943253266403114304521257283643427074788015 : Int) * 7 * 2341937334259840215979155856076050164030659429519139 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G022082P01LogY ^ 2) * q11EdgeS003G022082P01LogH4)) = N3.frac (2341952505943253266403114304521257283643427074788015) (16393561339818881511854090992532351148214616006633973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16393561339818881511854090992532351148214616006633973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16393561339818881511854090992532351148214616006633973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2341952505943253266403114304521257283643427074788015 : Int) * 16393561339818881511854090992532351148214616006633973 = (2341952505943253266403114304521257283643427074788015 : Int) * 16393561339818881511854090992532351148214616006633973 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G022082P01LogY ^ 2) * q11EdgeS003G022082P01LogH4)) = q11EdgeS003G022082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P01LogY ^ 2) 3 2 q11EdgeS003G022082P01LogH4 q11EdgeS003G022082P01LogH3 q11EdgeS003G022082P01LogH4_exact hBridge32
theorem q11EdgeS003G022082P01LogH2_exact : hsum (q11EdgeS003G022082P01LogY ^ 2) 2 4 = q11EdgeS003G022082P01LogH2 := by
  have hBridge1 : q11EdgeS003G022082P01LogY = N3.frac (6364803857) (2205388059409) := rfl
  have hInt2 : (2205388059409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2205388059409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4863736492583794913429281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6364803857 : Int) * (6364803857 : Int) * (4863736492583794913429281 : Int) = (40510728138082076449 : Int) * 2205388059409 * 2205388059409 := rfl
  have hBridge6 : (q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogY) = N3.frac (40510728138082076449) (4863736492583794913429281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P01LogY ^ 2) = (q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogY) := pow_two q11EdgeS003G022082P01LogY
  have hBridge8 : (q11EdgeS003G022082P01LogY ^ 2) = N3.frac (40510728138082076449) (4863736492583794913429281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P01LogH2 = N3.frac (79734436902894387238913424470988705632182693580044651770760333039961682357088) (398669812659439922015030223566785262820496360714278253286103611321615937817065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P01LogH3 = N3.frac (2341952505943253266403114304521257283643427074788015) (16393561339818881511854090992532351148214616006633973) := rfl
  have hInt19 : (4863736492583794913429281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16393561339818881511854090992532351148214616006633973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (79733962531887984403006044713357052564099272142855650657220722264323187563413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40510728138082076449 : Int) * (2341952505943253266403114304521257283643427074788015 : Int) * (79733962531887984403006044713357052564099272142855650657220722264323187563413 : Int) = (94874201280567181475951526330613616684287437800222707922155127698958735 : Int) * 4863736492583794913429281 * 16393561339818881511854090992532351148214616006633973 := rfl
  have hBridge23 : ((q11EdgeS003G022082P01LogY ^ 2) * q11EdgeS003G022082P01LogH3) = N3.frac (94874201280567181475951526330613616684287437800222707922155127698958735) (79733962531887984403006044713357052564099272142855650657220722264323187563413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79733962531887984403006044713357052564099272142855650657220722264323187563413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (398669812659439922015030223566785262820496360714278253286103611321615937817065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 79733962531887984403006044713357052564099272142855650657220722264323187563413 + (94874201280567181475951526330613616684287437800222707922155127698958735 : Int) * 5) * (398669812659439922015030223566785262820496360714278253286103611321615937817065 : Int) = (79734436902894387238913424470988705632182693580044651770760333039961682357088 : Int) * 5 * 79733962531887984403006044713357052564099272142855650657220722264323187563413 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G022082P01LogY ^ 2) * q11EdgeS003G022082P01LogH3)) = N3.frac (79734436902894387238913424470988705632182693580044651770760333039961682357088) (398669812659439922015030223566785262820496360714278253286103611321615937817065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (398669812659439922015030223566785262820496360714278253286103611321615937817065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (398669812659439922015030223566785262820496360714278253286103611321615937817065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (79734436902894387238913424470988705632182693580044651770760333039961682357088 : Int) * 398669812659439922015030223566785262820496360714278253286103611321615937817065 = (79734436902894387238913424470988705632182693580044651770760333039961682357088 : Int) * 398669812659439922015030223566785262820496360714278253286103611321615937817065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G022082P01LogY ^ 2) * q11EdgeS003G022082P01LogH3)) = q11EdgeS003G022082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P01LogY ^ 2) 2 3 q11EdgeS003G022082P01LogH3 q11EdgeS003G022082P01LogH2 q11EdgeS003G022082P01LogH3_exact hBridge32
theorem q11EdgeS003G022082P01LogH1_exact : hsum (q11EdgeS003G022082P01LogY ^ 2) 1 5 = q11EdgeS003G022082P01LogH1 := by
  have hBridge1 : q11EdgeS003G022082P01LogY = N3.frac (6364803857) (2205388059409) := rfl
  have hInt2 : (2205388059409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2205388059409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4863736492583794913429281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6364803857 : Int) * (6364803857 : Int) * (4863736492583794913429281 : Int) = (40510728138082076449 : Int) * 2205388059409 * 2205388059409 := rfl
  have hBridge6 : (q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogY) = N3.frac (40510728138082076449) (4863736492583794913429281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P01LogY ^ 2) = (q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogY) := pow_two q11EdgeS003G022082P01LogY
  have hBridge8 : (q11EdgeS003G022082P01LogY ^ 2) = N3.frac (40510728138082076449) (4863736492583794913429281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P01LogH1 = N3.frac (646344868874517591465053563920469144464162145124372073102183807736200511645394836628789153743863847267) (1939024916323262925754522074594440265129935136760177277878495239836666689899062296645061482992392480265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P01LogH2 = N3.frac (79734436902894387238913424470988705632182693580044651770760333039961682357088) (398669812659439922015030223566785262820496360714278253286103611321615937817065) := rfl
  have hInt19 : (4863736492583794913429281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (398669812659439922015030223566785262820496360714278253286103611321615937817065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1939024916323262925754522074594440265129935136760177277878495239836666689899062296645061482992392480265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40510728138082076449 : Int) * (79734436902894387238913424470988705632182693580044651770760333039961682357088 : Int) * (1939024916323262925754522074594440265129935136760177277878495239836666689899062296645061482992392480265 : Int) = (3230100096616213546205722322389420850432870979647142685394457311615012374071080435326079733020512 : Int) * 4863736492583794913429281 * 398669812659439922015030223566785262820496360714278253286103611321615937817065 := rfl
  have hBridge23 : ((q11EdgeS003G022082P01LogY ^ 2) * q11EdgeS003G022082P01LogH2) = N3.frac (3230100096616213546205722322389420850432870979647142685394457311615012374071080435326079733020512) (1939024916323262925754522074594440265129935136760177277878495239836666689899062296645061482992392480265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1939024916323262925754522074594440265129935136760177277878495239836666689899062296645061482992392480265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1939024916323262925754522074594440265129935136760177277878495239836666689899062296645061482992392480265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1939024916323262925754522074594440265129935136760177277878495239836666689899062296645061482992392480265 + (3230100096616213546205722322389420850432870979647142685394457311615012374071080435326079733020512 : Int) * 3) * (1939024916323262925754522074594440265129935136760177277878495239836666689899062296645061482992392480265 : Int) = (646344868874517591465053563920469144464162145124372073102183807736200511645394836628789153743863847267 : Int) * 3 * 1939024916323262925754522074594440265129935136760177277878495239836666689899062296645061482992392480265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G022082P01LogY ^ 2) * q11EdgeS003G022082P01LogH2)) = N3.frac (646344868874517591465053563920469144464162145124372073102183807736200511645394836628789153743863847267) (1939024916323262925754522074594440265129935136760177277878495239836666689899062296645061482992392480265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1939024916323262925754522074594440265129935136760177277878495239836666689899062296645061482992392480265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1939024916323262925754522074594440265129935136760177277878495239836666689899062296645061482992392480265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (646344868874517591465053563920469144464162145124372073102183807736200511645394836628789153743863847267 : Int) * 1939024916323262925754522074594440265129935136760177277878495239836666689899062296645061482992392480265 = (646344868874517591465053563920469144464162145124372073102183807736200511645394836628789153743863847267 : Int) * 1939024916323262925754522074594440265129935136760177277878495239836666689899062296645061482992392480265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G022082P01LogY ^ 2) * q11EdgeS003G022082P01LogH2)) = q11EdgeS003G022082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P01LogY ^ 2) 1 4 q11EdgeS003G022082P01LogH2 q11EdgeS003G022082P01LogH1 q11EdgeS003G022082P01LogH2_exact hBridge32
theorem q11EdgeS003G022082P01LogH0_exact : hsum (q11EdgeS003G022082P01LogY ^ 2) 0 6 = q11EdgeS003G022082P01LogH0 := by
  have hBridge1 : q11EdgeS003G022082P01LogY = N3.frac (6364803857) (2205388059409) := rfl
  have hInt2 : (2205388059409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2205388059409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4863736492583794913429281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6364803857 : Int) * (6364803857 : Int) * (4863736492583794913429281 : Int) = (40510728138082076449 : Int) * 2205388059409 * 2205388059409 := rfl
  have hBridge6 : (q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogY) = N3.frac (40510728138082076449) (4863736492583794913429281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P01LogY ^ 2) = (q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogY) := pow_two q11EdgeS003G022082P01LogY
  have hBridge8 : (q11EdgeS003G022082P01LogY ^ 2) = N3.frac (40510728138082076449) (4863736492583794913429281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P01LogH0 = N3.frac (9430932429451959663554989168870764609367157328329659083148344155350738936315045775645212957610766720939900945741316097419354348) (9430906245550693243665113762945678523751888401822688207122656121289086514439236368265859871971779886760553716538617128265639465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P01LogH1 = N3.frac (646344868874517591465053563920469144464162145124372073102183807736200511645394836628789153743863847267) (1939024916323262925754522074594440265129935136760177277878495239836666689899062296645061482992392480265) := rfl
  have hInt19 : (4863736492583794913429281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1939024916323262925754522074594440265129935136760177277878495239836666689899062296645061482992392480265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9430906245550693243665113762945678523751888401822688207122656121289086514439236368265859871971779886760553716538617128265639465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40510728138082076449 : Int) * (646344868874517591465053563920469144464162145124372073102183807736200511645394836628789153743863847267 : Int) * (9430906245550693243665113762945678523751888401822688207122656121289086514439236368265859871971779886760553716538617128265639465 : Int) = (26183901266419889875405925086085615268926506970876025688034061652421875809407379353085638986834179347229202698969153714883 : Int) * 4863736492583794913429281 * 1939024916323262925754522074594440265129935136760177277878495239836666689899062296645061482992392480265 := rfl
  have hBridge23 : ((q11EdgeS003G022082P01LogY ^ 2) * q11EdgeS003G022082P01LogH1) = N3.frac (26183901266419889875405925086085615268926506970876025688034061652421875809407379353085638986834179347229202698969153714883) (9430906245550693243665113762945678523751888401822688207122656121289086514439236368265859871971779886760553716538617128265639465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9430906245550693243665113762945678523751888401822688207122656121289086514439236368265859871971779886760553716538617128265639465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9430906245550693243665113762945678523751888401822688207122656121289086514439236368265859871971779886760553716538617128265639465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9430906245550693243665113762945678523751888401822688207122656121289086514439236368265859871971779886760553716538617128265639465 + (26183901266419889875405925086085615268926506970876025688034061652421875809407379353085638986834179347229202698969153714883 : Int) * 1) * (9430906245550693243665113762945678523751888401822688207122656121289086514439236368265859871971779886760553716538617128265639465 : Int) = (9430932429451959663554989168870764609367157328329659083148344155350738936315045775645212957610766720939900945741316097419354348 : Int) * 1 * 9430906245550693243665113762945678523751888401822688207122656121289086514439236368265859871971779886760553716538617128265639465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G022082P01LogY ^ 2) * q11EdgeS003G022082P01LogH1)) = N3.frac (9430932429451959663554989168870764609367157328329659083148344155350738936315045775645212957610766720939900945741316097419354348) (9430906245550693243665113762945678523751888401822688207122656121289086514439236368265859871971779886760553716538617128265639465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9430906245550693243665113762945678523751888401822688207122656121289086514439236368265859871971779886760553716538617128265639465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9430906245550693243665113762945678523751888401822688207122656121289086514439236368265859871971779886760553716538617128265639465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9430932429451959663554989168870764609367157328329659083148344155350738936315045775645212957610766720939900945741316097419354348 : Int) * 9430906245550693243665113762945678523751888401822688207122656121289086514439236368265859871971779886760553716538617128265639465 = (9430932429451959663554989168870764609367157328329659083148344155350738936315045775645212957610766720939900945741316097419354348 : Int) * 9430906245550693243665113762945678523751888401822688207122656121289086514439236368265859871971779886760553716538617128265639465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G022082P01LogY ^ 2) * q11EdgeS003G022082P01LogH1)) = q11EdgeS003G022082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P01LogY ^ 2) 0 5 q11EdgeS003G022082P01LogH1 q11EdgeS003G022082P01LogH0 q11EdgeS003G022082P01LogH1_exact hBridge32
theorem q11EdgeS003G022082P01LogP0_exact : (q11EdgeS003G022082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G022082P01LogP0 := by
  have hBridge1 : q11EdgeS003G022082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G022082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G022082P01LogP1_exact : (q11EdgeS003G022082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G022082P01LogP1 := by
  have hBridge1 : q11EdgeS003G022082P01LogP1 = N3.frac (40510728138082076449) (4863736492583794913429281) := rfl
  have hBridge2 : q11EdgeS003G022082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G022082P01LogY = N3.frac (6364803857) (2205388059409) := rfl
  have hInt4 : (2205388059409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2205388059409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4863736492583794913429281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6364803857 : Int) * (6364803857 : Int) * (4863736492583794913429281 : Int) = (40510728138082076449 : Int) * 2205388059409 * 2205388059409 := rfl
  have hBridge8 : (q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogY) = N3.frac (40510728138082076449) (4863736492583794913429281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P01LogY ^ 2) = (q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogY) := pow_two q11EdgeS003G022082P01LogY
  have hBridge10 : (q11EdgeS003G022082P01LogY ^ 2) = N3.frac (40510728138082076449) (4863736492583794913429281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4863736492583794913429281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4863736492583794913429281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (40510728138082076449 : Int) * (4863736492583794913429281 : Int) = (40510728138082076449 : Int) * 1 * 4863736492583794913429281 := rfl
  have hBridge15 : (q11EdgeS003G022082P01LogP0 * (q11EdgeS003G022082P01LogY ^ 2)) = N3.frac (40510728138082076449) (4863736492583794913429281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4863736492583794913429281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4863736492583794913429281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40510728138082076449 : Int) * 4863736492583794913429281 = (40510728138082076449 : Int) * 4863736492583794913429281 := rfl
  have hBridge19 : (q11EdgeS003G022082P01LogP0 * (q11EdgeS003G022082P01LogY ^ 2)) = q11EdgeS003G022082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P01LogY ^ 2) 0 q11EdgeS003G022082P01LogP0 q11EdgeS003G022082P01LogP1 q11EdgeS003G022082P01LogP0_exact hBridge19
theorem q11EdgeS003G022082P01LogP2_exact : (q11EdgeS003G022082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G022082P01LogP2 := by
  have hBridge1 : q11EdgeS003G022082P01LogP2 = N3.frac (1641119094277594900467949580467480449601) (23655932669291315312920766222990405697279388176961) := rfl
  have hBridge2 : q11EdgeS003G022082P01LogP1 = N3.frac (40510728138082076449) (4863736492583794913429281) := rfl
  have hBridge3 : q11EdgeS003G022082P01LogY = N3.frac (6364803857) (2205388059409) := rfl
  have hInt4 : (2205388059409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2205388059409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4863736492583794913429281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6364803857 : Int) * (6364803857 : Int) * (4863736492583794913429281 : Int) = (40510728138082076449 : Int) * 2205388059409 * 2205388059409 := rfl
  have hBridge8 : (q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogY) = N3.frac (40510728138082076449) (4863736492583794913429281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P01LogY ^ 2) = (q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogY) := pow_two q11EdgeS003G022082P01LogY
  have hBridge10 : (q11EdgeS003G022082P01LogY ^ 2) = N3.frac (40510728138082076449) (4863736492583794913429281) := hBridge9.trans hBridge8
  have hInt11 : (4863736492583794913429281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4863736492583794913429281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23655932669291315312920766222990405697279388176961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40510728138082076449 : Int) * (40510728138082076449 : Int) * (23655932669291315312920766222990405697279388176961 : Int) = (1641119094277594900467949580467480449601 : Int) * 4863736492583794913429281 * 4863736492583794913429281 := rfl
  have hBridge15 : (q11EdgeS003G022082P01LogP1 * (q11EdgeS003G022082P01LogY ^ 2)) = N3.frac (1641119094277594900467949580467480449601) (23655932669291315312920766222990405697279388176961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23655932669291315312920766222990405697279388176961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23655932669291315312920766222990405697279388176961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1641119094277594900467949580467480449601 : Int) * 23655932669291315312920766222990405697279388176961 = (1641119094277594900467949580467480449601 : Int) * 23655932669291315312920766222990405697279388176961 := rfl
  have hBridge19 : (q11EdgeS003G022082P01LogP1 * (q11EdgeS003G022082P01LogY ^ 2)) = q11EdgeS003G022082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P01LogY ^ 2) 1 q11EdgeS003G022082P01LogP1 q11EdgeS003G022082P01LogP2 q11EdgeS003G022082P01LogP1_exact hBridge19
theorem q11EdgeS003G022082P01LogP3_exact : (q11EdgeS003G022082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G022082P01LogP3 := by
  have hBridge1 : q11EdgeS003G022082P01LogP3 = N3.frac (66482929470495135744996675646300173183491932128218173546849) (115056222989737351230888953410327637177632427334568038466407968635386995041) := rfl
  have hBridge2 : q11EdgeS003G022082P01LogP2 = N3.frac (1641119094277594900467949580467480449601) (23655932669291315312920766222990405697279388176961) := rfl
  have hBridge3 : q11EdgeS003G022082P01LogY = N3.frac (6364803857) (2205388059409) := rfl
  have hInt4 : (2205388059409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2205388059409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4863736492583794913429281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6364803857 : Int) * (6364803857 : Int) * (4863736492583794913429281 : Int) = (40510728138082076449 : Int) * 2205388059409 * 2205388059409 := rfl
  have hBridge8 : (q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogY) = N3.frac (40510728138082076449) (4863736492583794913429281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P01LogY ^ 2) = (q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogY) := pow_two q11EdgeS003G022082P01LogY
  have hBridge10 : (q11EdgeS003G022082P01LogY ^ 2) = N3.frac (40510728138082076449) (4863736492583794913429281) := hBridge9.trans hBridge8
  have hInt11 : (23655932669291315312920766222990405697279388176961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4863736492583794913429281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (115056222989737351230888953410327637177632427334568038466407968635386995041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1641119094277594900467949580467480449601 : Int) * (40510728138082076449 : Int) * (115056222989737351230888953410327637177632427334568038466407968635386995041 : Int) = (66482929470495135744996675646300173183491932128218173546849 : Int) * 23655932669291315312920766222990405697279388176961 * 4863736492583794913429281 := rfl
  have hBridge15 : (q11EdgeS003G022082P01LogP2 * (q11EdgeS003G022082P01LogY ^ 2)) = N3.frac (66482929470495135744996675646300173183491932128218173546849) (115056222989737351230888953410327637177632427334568038466407968635386995041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (115056222989737351230888953410327637177632427334568038466407968635386995041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (115056222989737351230888953410327637177632427334568038466407968635386995041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (66482929470495135744996675646300173183491932128218173546849 : Int) * 115056222989737351230888953410327637177632427334568038466407968635386995041 = (66482929470495135744996675646300173183491932128218173546849 : Int) * 115056222989737351230888953410327637177632427334568038466407968635386995041 := rfl
  have hBridge19 : (q11EdgeS003G022082P01LogP2 * (q11EdgeS003G022082P01LogY ^ 2)) = q11EdgeS003G022082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P01LogY ^ 2) 2 q11EdgeS003G022082P01LogP2 q11EdgeS003G022082P01LogP3 q11EdgeS003G022082P01LogP2_exact hBridge19
theorem q11EdgeS003G022082P01LogP4_exact : (q11EdgeS003G022082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G022082P01LogP4 := by
  have hBridge1 : q11EdgeS003G022082P01LogP4 = N3.frac (2693271881602513419187022111834754058032612750165580230116536205919153101059201) (559603150454044134416889487617443077959577240046227208622942349159211165916035294847059591051195521) := rfl
  have hBridge2 : q11EdgeS003G022082P01LogP3 = N3.frac (66482929470495135744996675646300173183491932128218173546849) (115056222989737351230888953410327637177632427334568038466407968635386995041) := rfl
  have hBridge3 : q11EdgeS003G022082P01LogY = N3.frac (6364803857) (2205388059409) := rfl
  have hInt4 : (2205388059409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2205388059409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4863736492583794913429281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6364803857 : Int) * (6364803857 : Int) * (4863736492583794913429281 : Int) = (40510728138082076449 : Int) * 2205388059409 * 2205388059409 := rfl
  have hBridge8 : (q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogY) = N3.frac (40510728138082076449) (4863736492583794913429281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P01LogY ^ 2) = (q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogY) := pow_two q11EdgeS003G022082P01LogY
  have hBridge10 : (q11EdgeS003G022082P01LogY ^ 2) = N3.frac (40510728138082076449) (4863736492583794913429281) := hBridge9.trans hBridge8
  have hInt11 : (115056222989737351230888953410327637177632427334568038466407968635386995041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4863736492583794913429281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (559603150454044134416889487617443077959577240046227208622942349159211165916035294847059591051195521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (66482929470495135744996675646300173183491932128218173546849 : Int) * (40510728138082076449 : Int) * (559603150454044134416889487617443077959577240046227208622942349159211165916035294847059591051195521 : Int) = (2693271881602513419187022111834754058032612750165580230116536205919153101059201 : Int) * 115056222989737351230888953410327637177632427334568038466407968635386995041 * 4863736492583794913429281 := rfl
  have hBridge15 : (q11EdgeS003G022082P01LogP3 * (q11EdgeS003G022082P01LogY ^ 2)) = N3.frac (2693271881602513419187022111834754058032612750165580230116536205919153101059201) (559603150454044134416889487617443077959577240046227208622942349159211165916035294847059591051195521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (559603150454044134416889487617443077959577240046227208622942349159211165916035294847059591051195521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (559603150454044134416889487617443077959577240046227208622942349159211165916035294847059591051195521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2693271881602513419187022111834754058032612750165580230116536205919153101059201 : Int) * 559603150454044134416889487617443077959577240046227208622942349159211165916035294847059591051195521 = (2693271881602513419187022111834754058032612750165580230116536205919153101059201 : Int) * 559603150454044134416889487617443077959577240046227208622942349159211165916035294847059591051195521 := rfl
  have hBridge19 : (q11EdgeS003G022082P01LogP3 * (q11EdgeS003G022082P01LogY ^ 2)) = q11EdgeS003G022082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P01LogY ^ 2) 3 q11EdgeS003G022082P01LogP3 q11EdgeS003G022082P01LogP4 q11EdgeS003G022082P01LogP3_exact hBridge19
theorem q11EdgeS003G022082P01LogP5_exact : (q11EdgeS003G022082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G022082P01LogP5 := by
  have hBridge1 : q11EdgeS003G022082P01LogP5 = N3.frac (109106404997540199094415768481254073266875327747661991968004193283537365832170708422120015356857249) (2721762264228194298316050148036270858225653218419246235821834378438408806475970091851619010670066345385441188034232937450401) := rfl
  have hBridge2 : q11EdgeS003G022082P01LogP4 = N3.frac (2693271881602513419187022111834754058032612750165580230116536205919153101059201) (559603150454044134416889487617443077959577240046227208622942349159211165916035294847059591051195521) := rfl
  have hBridge3 : q11EdgeS003G022082P01LogY = N3.frac (6364803857) (2205388059409) := rfl
  have hInt4 : (2205388059409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2205388059409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4863736492583794913429281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6364803857 : Int) * (6364803857 : Int) * (4863736492583794913429281 : Int) = (40510728138082076449 : Int) * 2205388059409 * 2205388059409 := rfl
  have hBridge8 : (q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogY) = N3.frac (40510728138082076449) (4863736492583794913429281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P01LogY ^ 2) = (q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogY) := pow_two q11EdgeS003G022082P01LogY
  have hBridge10 : (q11EdgeS003G022082P01LogY ^ 2) = N3.frac (40510728138082076449) (4863736492583794913429281) := hBridge9.trans hBridge8
  have hInt11 : (559603150454044134416889487617443077959577240046227208622942349159211165916035294847059591051195521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4863736492583794913429281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2721762264228194298316050148036270858225653218419246235821834378438408806475970091851619010670066345385441188034232937450401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2693271881602513419187022111834754058032612750165580230116536205919153101059201 : Int) * (40510728138082076449 : Int) * (2721762264228194298316050148036270858225653218419246235821834378438408806475970091851619010670066345385441188034232937450401 : Int) = (109106404997540199094415768481254073266875327747661991968004193283537365832170708422120015356857249 : Int) * 559603150454044134416889487617443077959577240046227208622942349159211165916035294847059591051195521 * 4863736492583794913429281 := rfl
  have hBridge15 : (q11EdgeS003G022082P01LogP4 * (q11EdgeS003G022082P01LogY ^ 2)) = N3.frac (109106404997540199094415768481254073266875327747661991968004193283537365832170708422120015356857249) (2721762264228194298316050148036270858225653218419246235821834378438408806475970091851619010670066345385441188034232937450401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2721762264228194298316050148036270858225653218419246235821834378438408806475970091851619010670066345385441188034232937450401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2721762264228194298316050148036270858225653218419246235821834378438408806475970091851619010670066345385441188034232937450401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (109106404997540199094415768481254073266875327747661991968004193283537365832170708422120015356857249 : Int) * 2721762264228194298316050148036270858225653218419246235821834378438408806475970091851619010670066345385441188034232937450401 = (109106404997540199094415768481254073266875327747661991968004193283537365832170708422120015356857249 : Int) * 2721762264228194298316050148036270858225653218419246235821834378438408806475970091851619010670066345385441188034232937450401 := rfl
  have hBridge19 : (q11EdgeS003G022082P01LogP4 * (q11EdgeS003G022082P01LogY ^ 2)) = q11EdgeS003G022082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P01LogY ^ 2) 4 q11EdgeS003G022082P01LogP4 q11EdgeS003G022082P01LogP5 q11EdgeS003G022082P01LogP4_exact hBridge19
theorem q11EdgeS003G022082P01LogP6_exact : (q11EdgeS003G022082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G022082P01LogP6 := by
  have hBridge1 : q11EdgeS003G022082P01LogP6 = N3.frac (4419979910978830630525624944160855573426067380525713777958596732906388083993540100441689389439131072225888672797828801) (13237934448664165789406289783388670732000152119084373417605493969814444614292034485684802598692867902355678426089910823754338021114406843231758591681) := rfl
  have hBridge2 : q11EdgeS003G022082P01LogP5 = N3.frac (109106404997540199094415768481254073266875327747661991968004193283537365832170708422120015356857249) (2721762264228194298316050148036270858225653218419246235821834378438408806475970091851619010670066345385441188034232937450401) := rfl
  have hBridge3 : q11EdgeS003G022082P01LogY = N3.frac (6364803857) (2205388059409) := rfl
  have hInt4 : (2205388059409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2205388059409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4863736492583794913429281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6364803857 : Int) * (6364803857 : Int) * (4863736492583794913429281 : Int) = (40510728138082076449 : Int) * 2205388059409 * 2205388059409 := rfl
  have hBridge8 : (q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogY) = N3.frac (40510728138082076449) (4863736492583794913429281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P01LogY ^ 2) = (q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogY) := pow_two q11EdgeS003G022082P01LogY
  have hBridge10 : (q11EdgeS003G022082P01LogY ^ 2) = N3.frac (40510728138082076449) (4863736492583794913429281) := hBridge9.trans hBridge8
  have hInt11 : (2721762264228194298316050148036270858225653218419246235821834378438408806475970091851619010670066345385441188034232937450401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4863736492583794913429281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13237934448664165789406289783388670732000152119084373417605493969814444614292034485684802598692867902355678426089910823754338021114406843231758591681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (109106404997540199094415768481254073266875327747661991968004193283537365832170708422120015356857249 : Int) * (40510728138082076449 : Int) * (13237934448664165789406289783388670732000152119084373417605493969814444614292034485684802598692867902355678426089910823754338021114406843231758591681 : Int) = (4419979910978830630525624944160855573426067380525713777958596732906388083993540100441689389439131072225888672797828801 : Int) * 2721762264228194298316050148036270858225653218419246235821834378438408806475970091851619010670066345385441188034232937450401 * 4863736492583794913429281 := rfl
  have hBridge15 : (q11EdgeS003G022082P01LogP5 * (q11EdgeS003G022082P01LogY ^ 2)) = N3.frac (4419979910978830630525624944160855573426067380525713777958596732906388083993540100441689389439131072225888672797828801) (13237934448664165789406289783388670732000152119084373417605493969814444614292034485684802598692867902355678426089910823754338021114406843231758591681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13237934448664165789406289783388670732000152119084373417605493969814444614292034485684802598692867902355678426089910823754338021114406843231758591681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13237934448664165789406289783388670732000152119084373417605493969814444614292034485684802598692867902355678426089910823754338021114406843231758591681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4419979910978830630525624944160855573426067380525713777958596732906388083993540100441689389439131072225888672797828801 : Int) * 13237934448664165789406289783388670732000152119084373417605493969814444614292034485684802598692867902355678426089910823754338021114406843231758591681 = (4419979910978830630525624944160855573426067380525713777958596732906388083993540100441689389439131072225888672797828801 : Int) * 13237934448664165789406289783388670732000152119084373417605493969814444614292034485684802598692867902355678426089910823754338021114406843231758591681 := rfl
  have hBridge19 : (q11EdgeS003G022082P01LogP5 * (q11EdgeS003G022082P01LogY ^ 2)) = q11EdgeS003G022082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P01LogY ^ 2) 5 q11EdgeS003G022082P01LogP5 q11EdgeS003G022082P01LogP6 q11EdgeS003G022082P01LogP5_exact hBridge19
def q11EdgeS003G022082P01LogPositive : QI := ⟨((1530593222069 : Rat) / 1099511627776), ((1530593222071 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G022082P01LogPositive_exact : logPos q11EdgeS003G022082P01LogArgument q11EdgeS003G022082P01LogK = q11EdgeS003G022082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G022082P01LogArgument q11EdgeS003G022082P01LogK q11EdgeS003G022082P01LogDown q11EdgeS003G022082P01LogUp q11EdgeS003G022082P01LogY q11EdgeS003G022082P01LogH0 q11EdgeS003G022082P01LogP6 q11EdgeS003G022082P01LogPositive
    q11EdgeS003G022082P01LogDown_exact q11EdgeS003G022082P01LogUp_exact q11EdgeS003G022082P01LogY_exact q11EdgeS003G022082P01LogH0_exact q11EdgeS003G022082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P01LogDown = N3.frac (1105876431633) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G022082P01LogUp = N3.frac (552938215817) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G022082P01LogY = N3.frac (6364803857) (2205388059409) := rfl
  have hBridge7 : q11EdgeS003G022082P01LogH0 = N3.frac (9430932429451959663554989168870764609367157328329659083148344155350738936315045775645212957610766720939900945741316097419354348) (9430906245550693243665113762945678523751888401822688207122656121289086514439236368265859871971779886760553716538617128265639465) := rfl
  have hBridge8 : q11EdgeS003G022082P01LogP6 = N3.frac (4419979910978830630525624944160855573426067380525713777958596732906388083993540100441689389439131072225888672797828801) (13237934448664165789406289783388670732000152119084373417605493969814444614292034485684802598692867902355678426089910823754338021114406843231758591681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1105876431633 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1105876431632 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G022082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2205388059409 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2205388059408 rfl
  have hInt15 : (0 : Int) * 2205388059409 ≤ (6364803857 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6364803857 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G022082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2205388059409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9430906245550693243665113762945678523751888401822688207122656121289086514439236368265859871971779886760553716538617128265639465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (20798808023343261413181252824335987610979945076294872763613904034967373439569459352057701573634568834874555332367403497114207061570794976185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6364803857 : Int) * (9430932429451959663554989168870764609367157328329659083148344155350738936315045775645212957610766720939900945741316097419354348 : Int) * (20798808023343261413181252824335987610979945076294872763613904034967373439569459352057701573634568834874555332367403497114207061570794976185 : Int) = (60026035102082213262803217393621866920239181292478429499917664583139790369658080719958208096187385530165524204652276421110894300600120236 : Int) * 2205388059409 * 9430906245550693243665113762945678523751888401822688207122656121289086514439236368265859871971779886760553716538617128265639465 := rfl
  have hBridge21 : (q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogH0) = N3.frac (60026035102082213262803217393621866920239181292478429499917664583139790369658080719958208096187385530165524204652276421110894300600120236) (20798808023343261413181252824335987610979945076294872763613904034967373439569459352057701573634568834874555332367403497114207061570794976185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (20798808023343261413181252824335987610979945076294872763613904034967373439569459352057701573634568834874555332367403497114207061570794976185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (20798808023343261413181252824335987610979945076294872763613904034967373439569459352057701573634568834874555332367403497114207061570794976185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (60026035102082213262803217393621866920239181292478429499917664583139790369658080719958208096187385530165524204652276421110894300600120236 : Int) * (20798808023343261413181252824335987610979945076294872763613904034967373439569459352057701573634568834874555332367403497114207061570794976185 : Int) = (120052070204164426525606434787243733840478362584956858999835329166279580739316161439916416192374771060331048409304552842221788601200240472 : Int) * 1 * 20798808023343261413181252824335987610979945076294872763613904034967373439569459352057701573634568834874555332367403497114207061570794976185 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogH0)) = N3.frac (120052070204164426525606434787243733840478362584956858999835329166279580739316161439916416192374771060331048409304552842221788601200240472) (20798808023343261413181252824335987610979945076294872763613904034967373439569459352057701573634568834874555332367403497114207061570794976185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2205388059409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (13237934448664165789406289783388670732000152119084373417605493969814444614292034485684802598692867902355678426089910823754338021114406843231758591681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (29194782564323014922656583995646243509641890999000285365389685501625929631730621440790912193574504143184974143806075867353444148130926975566997766545723401176529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6364803857 : Int) * (4419979910978830630525624944160855573426067380525713777958596732906388083993540100441689389439131072225888672797828801 : Int) * (29194782564323014922656583995646243509641890999000285365389685501625929631730621440790912193574504143184974143806075867353444148130926975566997766545723401176529 : Int) = (28132305185260577842519239581930423182162180367911949741628918071910177696940923994375432029498156515231881799876231733830485457 : Int) * 2205388059409 * 13237934448664165789406289783388670732000152119084373417605493969814444614292034485684802598692867902355678426089910823754338021114406843231758591681 := rfl
  have hBridge31 : (q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogP6) = N3.frac (28132305185260577842519239581930423182162180367911949741628918071910177696940923994375432029498156515231881799876231733830485457) (29194782564323014922656583995646243509641890999000285365389685501625929631730621440790912193574504143184974143806075867353444148130926975566997766545723401176529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2205388059409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2205388059409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4863736492583794913429281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (6364803857 : Int) * (6364803857 : Int) * (4863736492583794913429281 : Int) = (40510728138082076449 : Int) * 2205388059409 * 2205388059409 := rfl
  have hBridge36 : (q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogY) = N3.frac (40510728138082076449) (4863736492583794913429281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G022082P01LogY ^ 2) = (q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogY) := pow_two q11EdgeS003G022082P01LogY
  have hBridge38 : (q11EdgeS003G022082P01LogY ^ 2) = N3.frac (40510728138082076449) (4863736492583794913429281) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4863736492583794913429281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4863736492583794913429281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4863736492583794913429281 - (40510728138082076449 : Int) * 1) * (4863736492583794913429281 : Int) = (4863695981855656831352832 : Int) * 1 * 4863736492583794913429281 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G022082P01LogY ^ 2)) = N3.frac (4863695981855656831352832) (4863736492583794913429281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (29194782564323014922656583995646243509641890999000285365389685501625929631730621440790912193574504143184974143806075867353444148130926975566997766545723401176529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4863736492583794913429281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29194539396975993329838901559817415286697156991099159255581272185342526824008612627736533657367678425567768742316368281008316679489930979140335766206731400511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4863695981855656831352832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (28132305185260577842519239581930423182162180367911949741628918071910177696940923994375432029498156515231881799876231733830485457 : Int) * 4863736492583794913429281 * (29194539396975993329838901559817415286697156991099159255581272185342526824008612627736533657367678425567768742316368281008316679489930979140335766206731400511488 : Int) = (28132305185260577842519239581930423182162180367911949741628918071910177696940923994375432029498156515231881799876231733830485457 : Int) * 29194782564323014922656583995646243509641890999000285365389685501625929631730621440790912193574504143184974143806075867353444148130926975566997766545723401176529 * (4863695981855656831352832 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogP6) / ((1 : Rat) - (q11EdgeS003G022082P01LogY ^ 2))) = N3.frac (28132305185260577842519239581930423182162180367911949741628918071910177696940923994375432029498156515231881799876231733830485457) (29194539396975993329838901559817415286697156991099159255581272185342526824008612627736533657367678425567768742316368281008316679489930979140335766206731400511488) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (29194539396975993329838901559817415286697156991099159255581272185342526824008612627736533657367678425567768742316368281008316679489930979140335766206731400511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14597269698487996664919450779908707643348578495549579627790636092671263412004306313868266828683839212783884371158184140504158339744965489570167883103365700255744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (28132305185260577842519239581930423182162180367911949741628918071910177696940923994375432029498156515231881799876231733830485457 : Int) * (14597269698487996664919450779908707643348578495549579627790636092671263412004306313868266828683839212783884371158184140504158339744965489570167883103365700255744 : Int) = (28132305185260577842519239581930423182162180367911949741628918071910177696940923994375432029498156515231881799876231733830485457 : Int) * 1 * 29194539396975993329838901559817415286697156991099159255581272185342526824008612627736533657367678425567768742316368281008316679489930979140335766206731400511488 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogP6) / ((1 : Rat) - (q11EdgeS003G022082P01LogY ^ 2)))) = N3.frac (28132305185260577842519239581930423182162180367911949741628918071910177696940923994375432029498156515231881799876231733830485457) (14597269698487996664919450779908707643348578495549579627790636092671263412004306313868266828683839212783884371158184140504158339744965489570167883103365700255744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G022082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G022082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G022082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G022082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((552938215817 : Int) * 1099511627776 - (1105876431633 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G022082P01LogUp - q11EdgeS003G022082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1105876431633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1105876431633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1105876431633 : Int) = (1 : Int) * 1099511627776 * (1105876431633 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G022082P01LogUp - q11EdgeS003G022082P01LogDown) / q11EdgeS003G022082P01LogDown) = N3.frac (1) (1105876431633) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (20798808023343261413181252824335987610979945076294872763613904034967373439569459352057701573634568834874555332367403497114207061570794976185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (14597269698487996664919450779908707643348578495549579627790636092671263412004306313868266828683839212783884371158184140504158339744965489570167883103365700255744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (16859846501753636147981965650794557328067608162359764470098184687035309240864973792517848187129834290765386448687702682282302882405435140453543904984387383795384320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((120052070204164426525606434787243733840478362584956858999835329166279580739316161439916416192374771060331048409304552842221788601200240472 : Int) * 14597269698487996664919450779908707643348578495549579627790636092671263412004306313868266828683839212783884371158184140504158339744965489570167883103365700255744 - (28132305185260577842519239581930423182162180367911949741628918071910177696940923994375432029498156515231881799876231733830485457 : Int) * 20798808023343261413181252824335987610979945076294872763613904034967373439569459352057701573634568834874555332367403497114207061570794976185) * (16859846501753636147981965650794557328067608162359764470098184687035309240864973792517848187129834290765386448687702682282302882405435140453543904984387383795384320 : Int) = (97316128577574624124000813116728244459263058923145124032916134694380353234186325041294636474119306129616750000398554139220611196139657840184753236755450368999949 : Int) * 20798808023343261413181252824335987610979945076294872763613904034967373439569459352057701573634568834874555332367403497114207061570794976185 * 14597269698487996664919450779908707643348578495549579627790636092671263412004306313868266828683839212783884371158184140504158339744965489570167883103365700255744 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogP6) / ((1 : Rat) - (q11EdgeS003G022082P01LogY ^ 2))))) = N3.frac (97316128577574624124000813116728244459263058923145124032916134694380353234186325041294636474119306129616750000398554139220611196139657840184753236755450368999949) (16859846501753636147981965650794557328067608162359764470098184687035309240864973792517848187129834290765386448687702682282302882405435140453543904984387383795384320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G022082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (16859846501753636147981965650794557328067608162359764470098184687035309240864973792517848187129834290765386448687702682282302882405435140453543904984387383795384320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1607880258727420439527699055747466786200295273052193114290064305022746013723847750903878039086326054646052021855135219791631973496001733823160543917120684032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((97316128577574624124000813116728244459263058923145124032916134694380353234186325041294636474119306129616750000398554139220611196139657840184753236755450368999949 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 16859846501753636147981965650794557328067608162359764470098184687035309240864973792517848187129834290765386448687702682282302882405435140453543904984387383795384320) * (1607880258727420439527699055747466786200295273052193114290064305022746013723847750903878039086326054646052021855135219791631973496001733823160543917120684032000000000000000000000 : Int) = (2238276125269465871606698496675505456924067144682042518824932517121366196880834207317107395130771455424038622400828581378181263823839901815451164308219581581215964335959473586813 : Int) * 16859846501753636147981965650794557328067608162359764470098184687035309240864973792517848187129834290765386448687702682282302882405435140453543904984387383795384320 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogP6) / ((1 : Rat) - (q11EdgeS003G022082P01LogY ^ 2))))) + ((q11EdgeS003G022082P01LogK : Rat) * L2.lo)) = N3.frac (2238276125269465871606698496675505456924067144682042518824932517121366196880834207317107395130771455424038622400828581378181263823839901815451164308219581581215964335959473586813) (1607880258727420439527699055747466786200295273052193114290064305022746013723847750903878039086326054646052021855135219791631973496001733823160543917120684032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (20798808023343261413181252824335987610979945076294872763613904034967373439569459352057701573634568834874555332367403497114207061570794976185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (14597269698487996664919450779908707643348578495549579627790636092671263412004306313868266828683839212783884371158184140504158339744965489570167883103365700255744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (16859846501753636147981965650794557328067608162359764470098184687035309240864973792517848187129834290765386448687702682282302882405435140453543904984387383795384320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((120052070204164426525606434787243733840478362584956858999835329166279580739316161439916416192374771060331048409304552842221788601200240472 : Int) * 14597269698487996664919450779908707643348578495549579627790636092671263412004306313868266828683839212783884371158184140504158339744965489570167883103365700255744 + (28132305185260577842519239581930423182162180367911949741628918071910177696940923994375432029498156515231881799876231733830485457 : Int) * 20798808023343261413181252824335987610979945076294872763613904034967373439569459352057701573634568834874555332367403497114207061570794976185) * (16859846501753636147981965650794557328067608162359764470098184687035309240864973792517848187129834290765386448687702682282302882405435140453543904984387383795384320 : Int) = (97316128577574624124000813116793230084241010857961343476350393971931147870836201645197799274865418640096683534825561387208751937689843487142467332060598790405619 : Int) * 20798808023343261413181252824335987610979945076294872763613904034967373439569459352057701573634568834874555332367403497114207061570794976185 * 14597269698487996664919450779908707643348578495549579627790636092671263412004306313868266828683839212783884371158184140504158339744965489570167883103365700255744 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogP6) / ((1 : Rat) - (q11EdgeS003G022082P01LogY ^ 2))))) = N3.frac (97316128577574624124000813116793230084241010857961343476350393971931147870836201645197799274865418640096683534825561387208751937689843487142467332060598790405619) (16859846501753636147981965650794557328067608162359764470098184687035309240864973792517848187129834290765386448687702682282302882405435140453543904984387383795384320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (16859846501753636147981965650794557328067608162359764470098184687035309240864973792517848187129834290765386448687702682282302882405435140453543904984387383795384320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1105876431633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (16859846501753636147981965650794557328067608162359764470098184687035309240864973792517848187129834290765386448687702682282302882405435140453543904984387383795384320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((97316128577574624124000813116793230084241010857961343476350393971931147870836201645197799274865418640096683534825561387208751937689843487142467332060598790405619 : Int) * 1105876431633 + (1 : Int) * 16859846501753636147981965650794557328067608162359764470098184687035309240864973792517848187129834290765386448687702682282302882405435140453543904984387383795384320) * (16859846501753636147981965650794557328067608162359764470098184687035309240864973792517848187129834290765386448687702682282302882405435140453543904984387383795384320 : Int) = (97316128592820311634365265358131636347849450274284762717235762014120435397418355774259322088730238448299471204303456114045728283552934637037946425212287126748659 : Int) * 16859846501753636147981965650794557328067608162359764470098184687035309240864973792517848187129834290765386448687702682282302882405435140453543904984387383795384320 * 1105876431633 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogP6) / ((1 : Rat) - (q11EdgeS003G022082P01LogY ^ 2))))) + ((q11EdgeS003G022082P01LogUp - q11EdgeS003G022082P01LogDown) / q11EdgeS003G022082P01LogDown)) = N3.frac (97316128592820311634365265358131636347849450274284762717235762014120435397418355774259322088730238448299471204303456114045728283552934637037946425212287126748659) (16859846501753636147981965650794557328067608162359764470098184687035309240864973792517848187129834290765386448687702682282302882405435140453543904984387383795384320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G022082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (16859846501753636147981965650794557328067608162359764470098184687035309240864973792517848187129834290765386448687702682282302882405435140453543904984387383795384320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1607880258727420439527699055747466786200295273052193114290064305022746013723847750903878039086326054646052021855135219791631973496001733823160543917120684032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((97316128592820311634365265358131636347849450274284762717235762014120435397418355774259322088730238448299471204303456114045728283552934637037946425212287126748659 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 16859846501753636147981965650794557328067608162359764470098184687035309240864973792517848187129834290765386448687702682282302882405435140453543904984387383795384320) * (1607880258727420439527699055747466786200295273052193114290064305022746013723847750903878039086326054646052021855135219791631973496001733823160543917120684032000000000000000000000 : Int) = (2238276125270919813671373269438272358339372313086881915620248721539973871584759187490889295927312753327454151420962989428370843786073319532566356621725489311190310287990492298627 : Int) * 16859846501753636147981965650794557328067608162359764470098184687035309240864973792517848187129834290765386448687702682282302882405435140453543904984387383795384320 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogP6) / ((1 : Rat) - (q11EdgeS003G022082P01LogY ^ 2))))) + ((q11EdgeS003G022082P01LogUp - q11EdgeS003G022082P01LogDown) / q11EdgeS003G022082P01LogDown)) + ((q11EdgeS003G022082P01LogK : Rat) * L2.hi)) = N3.frac (2238276125270919813671373269438272358339372313086881915620248721539973871584759187490889295927312753327454151420962989428370843786073319532566356621725489311190310287990492298627) (1607880258727420439527699055747466786200295273052193114290064305022746013723847750903878039086326054646052021855135219791631973496001733823160543917120684032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1607880258727420439527699055747466786200295273052193114290064305022746013723847750903878039086326054646052021855135219791631973496001733823160543917120684032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1530593222069 : Int) * 1607880258727420439527699055747466786200295273052193114290064305022746013723847750903878039086326054646052021855135219791631973496001733823160543917120684032000000000000000000000 ≤ (2238276125269465871606698496675505456924067144682042518824932517121366196880834207317107395130771455424038622400828581378181263823839901815451164308219581581215964335959473586813 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 448698982810618234653087935281428699526665021599582575496295401618690943649806879492422519715998554384227827712481720248608498724932445188618855136234590220363734204838878117888 rfl
  have hInt114 : (2238276125269465871606698496675505456924067144682042518824932517121366196880834207317107395130771455424038622400828581378181263823839901815451164308219581581215964335959473586813 : Int) * 1099511627776 < ((1530593222069 : Int)+1) * 1607880258727420439527699055747466786200295273052193114290064305022746013723847750903878039086326054646052021855135219791631973496001733823160543917120684032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1159181275916802204874611120466038086673630251452610538793768903404055070074040871411455519370327500261824194142653499543023474771069288634541688780886093811636265795161121882111 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogP6) / ((1 : Rat) - (q11EdgeS003G022082P01LogY ^ 2))))) + ((q11EdgeS003G022082P01LogK : Rat) * L2.lo))) = N3.frac (1530593222069) 1099511627776 := root129_rdn_cert (1530593222069 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1607880258727420439527699055747466786200295273052193114290064305022746013723847750903878039086326054646052021855135219791631973496001733823160543917120684032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1530593222071 : Int)-1) * 1607880258727420439527699055747466786200295273052193114290064305022746013723847750903878039086326054646052021855135219791631973496001733823160543917120684032000000000000000000000 < (2238276125270919813671373269438272358339372313086881915620248721539973871584759187490889295927312753327454151420962989428370843786073319532566356621725489311190310287990492298627 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 439444930305755463558133340331865825917140274819467274139519213834798736989424231401017929221816842782325079427489870125954243838013706887622228795668090626945531274964659863551 rfl
  have hInt118 : (2238276125270919813671373269438272358339372313086881915620248721539973871584759187490889295927312753327454151420962989428370843786073319532566356621725489311190310287990492298627 : Int) * 1099511627776 ≤ (1530593222071 : Int) * 1607880258727420439527699055747466786200295273052193114290064305022746013723847750903878039086326054646052021855135219791631973496001733823160543917120684032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1168435328421664975969565715415600960283154998232725840150545091187947276734423519502860109864509211863726942427645349665677729657988026935538315121452593405054468725035340136448 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogP6) / ((1 : Rat) - (q11EdgeS003G022082P01LogY ^ 2))))) + ((q11EdgeS003G022082P01LogUp - q11EdgeS003G022082P01LogDown) / q11EdgeS003G022082P01LogDown)) + ((q11EdgeS003G022082P01LogK : Rat) * L2.hi))) = N3.frac (1530593222071) 1099511627776 := root129_rup_cert (1530593222071 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G022082P01LogPositive.lo = N3.frac (1530593222069) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G022082P01LogPositive.hi = N3.frac (1530593222071) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1530593222069 : Int) * 1099511627776 = (1530593222069 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogP6) / ((1 : Rat) - (q11EdgeS003G022082P01LogY ^ 2))))) + ((q11EdgeS003G022082P01LogK : Rat) * L2.lo))) = q11EdgeS003G022082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1530593222071 : Int) * 1099511627776 = (1530593222071 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G022082P01LogY * q11EdgeS003G022082P01LogP6) / ((1 : Rat) - (q11EdgeS003G022082P01LogY ^ 2))))) + ((q11EdgeS003G022082P01LogUp - q11EdgeS003G022082P01LogDown) / q11EdgeS003G022082P01LogDown)) + ((q11EdgeS003G022082P01LogK : Rat) * L2.hi))) = q11EdgeS003G022082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G022082P01LogValue : QI := ⟨((1530593222069 : Rat) / 1099511627776), ((1530593222071 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G022082P01LogValue_exact : logI q11EdgeS003G022082P01LogArgument = q11EdgeS003G022082P01LogValue := by
  refine q11LogI082_exact q11EdgeS003G022082P01LogArgument q11EdgeS003G022082P01LogK q11EdgeS003G022082P01LogPositive q11EdgeS003G022082P01LogValue q11EdgeS003G022082P01LogK_exact q11EdgeS003G022082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P01LogArgument = N3.frac (26192957675672423867320211586143285502183329) (6510551429266584209702819432017359006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6510551429266584209702819432017359006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6510551429266584209702819432017359006249999 rfl
  have hInt7 : (0 : Int) * 6510551429266584209702819432017359006250000 < (26192957675672423867320211586143285502183329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26192957675672423867320211586143285502183328 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G022082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G022082P01LogPositive.lo = N3.frac (1530593222069) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G022082P01LogPositive.hi = N3.frac (1530593222071) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G022082P01LogValue.lo = N3.frac (1530593222069) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G022082P01LogValue.hi = N3.frac (1530593222071) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1530593222069 : Int) * 1099511627776 = (1530593222069 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G022082P01LogPositive.lo = q11EdgeS003G022082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1530593222071 : Int) * 1099511627776 = (1530593222071 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G022082P01LogPositive.hi = q11EdgeS003G022082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G022082P01AtanMagnitude : Rat := ((721630159594155329561 : Rat) / 117473696675000000000)
def q11EdgeS003G022082P01AtanReduced : Rat := ((117473696675000000000 : Rat) / 721630159594155329561)
def q11EdgeS003G022082P01AtanRatio : Rat := ((-251735372894155329561 : Rat) / 3003994335051621318244)
def q11EdgeS003G022082P01AtanDown : Rat := ((-92139311447 : Rat) / 1099511627776)
def q11EdgeS003G022082P01AtanUp : Rat := ((-46069655723 : Rat) / 549755813888)
def q11EdgeS003G022082P01AtanIndex : Nat := 1
theorem q11EdgeS003G022082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G022082P01AtanArgument = q11EdgeS003G022082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G022082P01AtanArgument = N3.frac (721630159594155329561) (117473696675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (117473696675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117473696674999999999 rfl
  have hInt5 : (0 : Int) * 117473696675000000000 ≤ (721630159594155329561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 721630159594155329561 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G022082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G022082P01AtanMagnitude = N3.frac (721630159594155329561) (117473696675000000000) := rfl
  have hInt8 : (117473696675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (117473696675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (721630159594155329561 : Int) * 117473696675000000000 = (721630159594155329561 : Int) * 117473696675000000000 := rfl
  have hBridge11 : q11EdgeS003G022082P01AtanArgument = q11EdgeS003G022082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G022082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G022082P01AtanMagnitude = q11EdgeS003G022082P01AtanReduced := by
  have hBridge1 : q11EdgeS003G022082P01AtanMagnitude = N3.frac (721630159594155329561) (117473696675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (117473696675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117473696674999999999 rfl
  have hInt5 : (1 : Int) * 117473696675000000000 < (721630159594155329561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 604156462919155329560 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G022082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (117473696675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (721630159594155329561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (721630159594155329561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 117473696675000000000 * (721630159594155329561 : Int) = (117473696675000000000 : Int) * 1 * (721630159594155329561 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G022082P01AtanMagnitude) = N3.frac (117473696675000000000) (721630159594155329561) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G022082P01AtanReduced = N3.frac (117473696675000000000) (721630159594155329561) := rfl
  have hInt14 : (721630159594155329561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (721630159594155329561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (117473696675000000000 : Int) * 721630159594155329561 = (117473696675000000000 : Int) * 721630159594155329561 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G022082P01AtanMagnitude) = q11EdgeS003G022082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G022082P01AtanIndex_exact : atIdx q11EdgeS003G022082P01AtanReduced = q11EdgeS003G022082P01AtanIndex := by
  have hBridge1 : q11EdgeS003G022082P01AtanReduced = N3.frac (117473696675000000000) (721630159594155329561) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (721630159594155329561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 721630159594155329560 rfl
  have hInt12 : (1 : Int) * 721630159594155329561 ≤ (117473696675000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 218159413805844670439 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G022082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (721630159594155329561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 721630159594155329560 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (117473696675000000000 : Int) * 8 < (3 : Int) * 721630159594155329561 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1225100905382465988682 rfl
  have hBridge25 : q11EdgeS003G022082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G022082P01AtanIndex]
theorem q11EdgeS003G022082P01AtanRatio_exact : (q11EdgeS003G022082P01AtanReduced - (q11EdgeS003G022082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G022082P01AtanReduced * ((q11EdgeS003G022082P01AtanIndex : Rat) / 4)) = q11EdgeS003G022082P01AtanRatio := by
  have hBridge1 : q11EdgeS003G022082P01AtanReduced = N3.frac (117473696675000000000) (721630159594155329561) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G022082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G022082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G022082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G022082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (721630159594155329561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2886520638376621318244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((117473696675000000000 : Int) * 4 - (1 : Int) * 721630159594155329561) * (2886520638376621318244 : Int) = (-251735372894155329561 : Int) * 721630159594155329561 * 4 := rfl
  have hBridge16 : (q11EdgeS003G022082P01AtanReduced - ((q11EdgeS003G022082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-251735372894155329561) (2886520638376621318244) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (721630159594155329561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (721630159594155329561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (117473696675000000000 : Int) * (1 : Int) * (721630159594155329561 : Int) = (29368424168750000000 : Int) * 721630159594155329561 * 4 := rfl
  have hBridge22 : (q11EdgeS003G022082P01AtanReduced * ((q11EdgeS003G022082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (29368424168750000000) (721630159594155329561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (721630159594155329561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (721630159594155329561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 721630159594155329561 + (29368424168750000000 : Int) * 1) * (721630159594155329561 : Int) = (750998583762905329561 : Int) * 1 * 721630159594155329561 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G022082P01AtanReduced * ((q11EdgeS003G022082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (750998583762905329561) (721630159594155329561) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2886520638376621318244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (721630159594155329561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3003994335051621318244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (750998583762905329561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-251735372894155329561 : Int) * 721630159594155329561 * (3003994335051621318244 : Int) = (-251735372894155329561 : Int) * 2886520638376621318244 * (750998583762905329561 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G022082P01AtanReduced - ((q11EdgeS003G022082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G022082P01AtanReduced * ((q11EdgeS003G022082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-251735372894155329561) (3003994335051621318244) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G022082P01AtanRatio = N3.frac (-251735372894155329561) (3003994335051621318244) := rfl
  have hInt35 : (3003994335051621318244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3003994335051621318244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-251735372894155329561 : Int) * 3003994335051621318244 = (-251735372894155329561 : Int) * 3003994335051621318244 := rfl
  have hBridge38 : ((q11EdgeS003G022082P01AtanReduced - ((q11EdgeS003G022082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G022082P01AtanReduced * ((q11EdgeS003G022082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G022082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G022082P01AtanDown_exact : rdn q11EdgeS003G022082P01AtanRatio = q11EdgeS003G022082P01AtanDown := by
  have hBridge1 : q11EdgeS003G022082P01AtanRatio = N3.frac (-251735372894155329561) (3003994335051621318244) := rfl
  have hInt2 : 0 < (3003994335051621318244 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-92139311447 : Int) * 3003994335051621318244 ≤ (-251735372894155329561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2693930901787777652732 rfl
  have hInt4 : (-251735372894155329561 : Int) * 1099511627776 < ((-92139311447 : Int)+1) * 3003994335051621318244 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 310063433263843665511 rfl
  have hBridge5 : (rdn q11EdgeS003G022082P01AtanRatio) = N3.frac (-92139311447) 1099511627776 := root129_rdn_cert (-92139311447 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G022082P01AtanDown = N3.frac (-92139311447) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-92139311447 : Int) * 1099511627776 = (-92139311447 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G022082P01AtanRatio) = q11EdgeS003G022082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G022082P01AtanUp_exact : rup q11EdgeS003G022082P01AtanRatio = q11EdgeS003G022082P01AtanUp := by
  have hBridge1 : q11EdgeS003G022082P01AtanRatio = N3.frac (-251735372894155329561) (3003994335051621318244) := rfl
  have hInt2 : 0 < (3003994335051621318244 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-92139311446 : Int)-1) * 3003994335051621318244 < (-251735372894155329561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2693930901787777652731 rfl
  have hInt4 : (-251735372894155329561 : Int) * 1099511627776 ≤ (-92139311446 : Int) * 3003994335051621318244 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 310063433263843665512 rfl
  have hBridge5 : (rup q11EdgeS003G022082P01AtanRatio) = N3.frac (-92139311446) 1099511627776 := root129_rup_cert (-92139311446 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G022082P01AtanUp = N3.frac (-46069655723) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-92139311446 : Int) * 549755813888 = (-46069655723 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G022082P01AtanRatio) = q11EdgeS003G022082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G022082P01AtanH0 : Rat := ((8926639111470805328692151596650528647825943194094153979121494317675989648499129187359616279821250375992767937541681621577173 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G022082P01AtanH1 : Rat := ((2456721941772425670230949712928701469946739417399366065692719593313406918154429384033632166417722363 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G022082P01AtanH2 : Rat := ((1218316586644075168629628316484858197093392321598475845783102729316409122613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G022082P01AtanH3 : Rat := ((143902924022423221569289565200812540521273075171359 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G022082P01AtanH4 : Rat := ((13221777141335575534663655 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G022082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G022082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G022082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G022082P01AtanP1 : Rat := ((8489652713927265233809 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G022082P01AtanP2 : Rat := ((72074203203092579985614133161464859436648481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G022082P01AtanP3 : Rat := ((611884954827280114549751544457606934012927001583440126757809694129 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G022082P01AtanP4 : Rat := ((5194690767360680716600376271509974489464799447819924158754220886060598025120253959607361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G022082P01AtanP5 : Rat := ((44101120571136511044175323780757325102064696710634523737080050115941500170443217756135120671617170639502468049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G022082P01AtanP6 : Rat := ((374403197943982626357171296913193584580518773246816006179995741034789614585001158749534543268178027830799597685565973023888537068641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G022082P01AtanH6_exact : hsum (-q11EdgeS003G022082P01AtanDown ^ 2) 6 0 = q11EdgeS003G022082P01AtanH6 := by
  have hBridge1 : q11EdgeS003G022082P01AtanDown = N3.frac (-92139311447) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-92139311447 : Int) * (-92139311447 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8489652713927265233809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G022082P01AtanDown * q11EdgeS003G022082P01AtanDown) = N3.frac (8489652713927265233809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P01AtanDown ^ 2) = (q11EdgeS003G022082P01AtanDown * q11EdgeS003G022082P01AtanDown) := pow_two q11EdgeS003G022082P01AtanDown
  have hBridge8 : (q11EdgeS003G022082P01AtanDown ^ 2) = N3.frac (8489652713927265233809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P01AtanDown ^ 2)) = N3.frac (-8489652713927265233809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8489652713927265233809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G022082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G022082P01AtanH5_exact : hsum (-q11EdgeS003G022082P01AtanDown ^ 2) 5 1 = q11EdgeS003G022082P01AtanH5 := by
  have hBridge1 : q11EdgeS003G022082P01AtanDown = N3.frac (-92139311447) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-92139311447 : Int) * (-92139311447 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8489652713927265233809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G022082P01AtanDown * q11EdgeS003G022082P01AtanDown) = N3.frac (8489652713927265233809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P01AtanDown ^ 2) = (q11EdgeS003G022082P01AtanDown * q11EdgeS003G022082P01AtanDown) := pow_two q11EdgeS003G022082P01AtanDown
  have hBridge8 : (q11EdgeS003G022082P01AtanDown ^ 2) = N3.frac (8489652713927265233809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P01AtanDown ^ 2)) = N3.frac (-8489652713927265233809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8489652713927265233809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8489652713927265233809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P01AtanDown ^ 2)) * q11EdgeS003G022082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G022082P01AtanDown ^ 2)) * q11EdgeS003G022082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G022082P01AtanDown ^ 2)) * q11EdgeS003G022082P01AtanH6)) = q11EdgeS003G022082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P01AtanDown ^ 2) 5 0 q11EdgeS003G022082P01AtanH6 q11EdgeS003G022082P01AtanH5 q11EdgeS003G022082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_647cb777dbb6939d : q11EdgeS003G022082P01AtanH4 = N3.frac (13221777141335575534663655) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G022082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P01AtanH4_exact : hsum (-q11EdgeS003G022082P01AtanDown ^ 2) 4 2 = q11EdgeS003G022082P01AtanH4 := by
  have hBridge1 : q11EdgeS003G022082P01AtanDown = N3.frac (-92139311447) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-92139311447 : Int) * (-92139311447 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8489652713927265233809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G022082P01AtanDown * q11EdgeS003G022082P01AtanDown) = N3.frac (8489652713927265233809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P01AtanDown ^ 2) = (q11EdgeS003G022082P01AtanDown * q11EdgeS003G022082P01AtanDown) := pow_two q11EdgeS003G022082P01AtanDown
  have hBridge8 : (q11EdgeS003G022082P01AtanDown ^ 2) = N3.frac (8489652713927265233809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P01AtanDown ^ 2)) = N3.frac (-8489652713927265233809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8489652713927265233809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P01AtanH4 = N3.frac (13221777141335575534663655) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_647cb777dbb6939d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8489652713927265233809 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8489652713927265233809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P01AtanDown ^ 2)) * q11EdgeS003G022082P01AtanH5) = N3.frac (-8489652713927265233809) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8489652713927265233809 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13221777141335575534663655 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G022082P01AtanDown ^ 2)) * q11EdgeS003G022082P01AtanH5)) = N3.frac (13221777141335575534663655) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13221777141335575534663655 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13221777141335575534663655 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G022082P01AtanDown ^ 2)) * q11EdgeS003G022082P01AtanH5)) = q11EdgeS003G022082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P01AtanDown ^ 2) 4 1 q11EdgeS003G022082P01AtanH5 q11EdgeS003G022082P01AtanH4 q11EdgeS003G022082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a4cbdb5f629da704 : q11EdgeS003G022082P01AtanH3 = N3.frac (143902924022423221569289565200812540521273075171359) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G022082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P01AtanH3_exact : hsum (-q11EdgeS003G022082P01AtanDown ^ 2) 3 3 = q11EdgeS003G022082P01AtanH3 := by
  have hBridge1 : q11EdgeS003G022082P01AtanDown = N3.frac (-92139311447) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-92139311447 : Int) * (-92139311447 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8489652713927265233809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G022082P01AtanDown * q11EdgeS003G022082P01AtanDown) = N3.frac (8489652713927265233809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P01AtanDown ^ 2) = (q11EdgeS003G022082P01AtanDown * q11EdgeS003G022082P01AtanDown) := pow_two q11EdgeS003G022082P01AtanDown
  have hBridge8 : (q11EdgeS003G022082P01AtanDown ^ 2) = N3.frac (8489652713927265233809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P01AtanDown ^ 2)) = N3.frac (-8489652713927265233809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8489652713927265233809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P01AtanH3 = N3.frac (143902924022423221569289565200812540521273075171359) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a4cbdb5f629da704
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P01AtanH4 = N3.frac (13221777141335575534663655) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_647cb777dbb6939d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8489652713927265233809 : Int) * (13221777141335575534663655 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-112248296190881047553604748299925489237749511895 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P01AtanDown ^ 2)) * q11EdgeS003G022082P01AtanH4) = N3.frac (-112248296190881047553604748299925489237749511895) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-112248296190881047553604748299925489237749511895 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143902924022423221569289565200812540521273075171359 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G022082P01AtanDown ^ 2)) * q11EdgeS003G022082P01AtanH4)) = N3.frac (143902924022423221569289565200812540521273075171359) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143902924022423221569289565200812540521273075171359 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143902924022423221569289565200812540521273075171359 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G022082P01AtanDown ^ 2)) * q11EdgeS003G022082P01AtanH4)) = q11EdgeS003G022082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P01AtanDown ^ 2) 3 2 q11EdgeS003G022082P01AtanH4 q11EdgeS003G022082P01AtanH3 q11EdgeS003G022082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_28e271d0dbdcd472 : q11EdgeS003G022082P01AtanH2 = N3.frac (1218316586644075168629628316484858197093392321598475845783102729316409122613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G022082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P01AtanH2_exact : hsum (-q11EdgeS003G022082P01AtanDown ^ 2) 2 4 = q11EdgeS003G022082P01AtanH2 := by
  have hBridge1 : q11EdgeS003G022082P01AtanDown = N3.frac (-92139311447) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-92139311447 : Int) * (-92139311447 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8489652713927265233809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G022082P01AtanDown * q11EdgeS003G022082P01AtanDown) = N3.frac (8489652713927265233809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P01AtanDown ^ 2) = (q11EdgeS003G022082P01AtanDown * q11EdgeS003G022082P01AtanDown) := pow_two q11EdgeS003G022082P01AtanDown
  have hBridge8 : (q11EdgeS003G022082P01AtanDown ^ 2) = N3.frac (8489652713927265233809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P01AtanDown ^ 2)) = N3.frac (-8489652713927265233809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8489652713927265233809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P01AtanH2 = N3.frac (1218316586644075168629628316484858197093392321598475845783102729316409122613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_28e271d0dbdcd472
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P01AtanH3 = N3.frac (143902924022423221569289565200812540521273075171359) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a4cbdb5f629da704
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8489652713927265233809 : Int) * (143902924022423221569289565200812540521273075171359 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1221685849469034354319370305996866875010803787265618439034073635875276431 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P01AtanDown ^ 2)) * q11EdgeS003G022082P01AtanH3) = N3.frac (-1221685849469034354319370305996866875010803787265618439034073635875276431) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1221685849469034354319370305996866875010803787265618439034073635875276431 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218316586644075168629628316484858197093392321598475845783102729316409122613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G022082P01AtanDown ^ 2)) * q11EdgeS003G022082P01AtanH3)) = N3.frac (1218316586644075168629628316484858197093392321598475845783102729316409122613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218316586644075168629628316484858197093392321598475845783102729316409122613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218316586644075168629628316484858197093392321598475845783102729316409122613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G022082P01AtanDown ^ 2)) * q11EdgeS003G022082P01AtanH3)) = q11EdgeS003G022082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P01AtanDown ^ 2) 2 3 q11EdgeS003G022082P01AtanH3 q11EdgeS003G022082P01AtanH2 q11EdgeS003G022082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_61ed6e31a268d79f : q11EdgeS003G022082P01AtanH1 = N3.frac (2456721941772425670230949712928701469946739417399366065692719593313406918154429384033632166417722363) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G022082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P01AtanH1_exact : hsum (-q11EdgeS003G022082P01AtanDown ^ 2) 1 5 = q11EdgeS003G022082P01AtanH1 := by
  have hBridge1 : q11EdgeS003G022082P01AtanDown = N3.frac (-92139311447) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-92139311447 : Int) * (-92139311447 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8489652713927265233809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G022082P01AtanDown * q11EdgeS003G022082P01AtanDown) = N3.frac (8489652713927265233809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P01AtanDown ^ 2) = (q11EdgeS003G022082P01AtanDown * q11EdgeS003G022082P01AtanDown) := pow_two q11EdgeS003G022082P01AtanDown
  have hBridge8 : (q11EdgeS003G022082P01AtanDown ^ 2) = N3.frac (8489652713927265233809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P01AtanDown ^ 2)) = N3.frac (-8489652713927265233809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8489652713927265233809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P01AtanH1 = N3.frac (2456721941772425670230949712928701469946739417399366065692719593313406918154429384033632166417722363) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_61ed6e31a268d79f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P01AtanH2 = N3.frac (1218316586644075168629628316484858197093392321598475845783102729316409122613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_28e271d0dbdcd472
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8489652713927265233809 : Int) * (1218316586644075168629628316484858197093392321598475845783102729316409122613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-10343084716225474935300357697131222419384305922567883596113463721256865122210451242889043994022917 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P01AtanDown ^ 2)) * q11EdgeS003G022082P01AtanH2) = N3.frac (-10343084716225474935300357697131222419384305922567883596113463721256865122210451242889043994022917) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-10343084716225474935300357697131222419384305922567883596113463721256865122210451242889043994022917 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2456721941772425670230949712928701469946739417399366065692719593313406918154429384033632166417722363 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G022082P01AtanDown ^ 2)) * q11EdgeS003G022082P01AtanH2)) = N3.frac (2456721941772425670230949712928701469946739417399366065692719593313406918154429384033632166417722363) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2456721941772425670230949712928701469946739417399366065692719593313406918154429384033632166417722363 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2456721941772425670230949712928701469946739417399366065692719593313406918154429384033632166417722363 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G022082P01AtanDown ^ 2)) * q11EdgeS003G022082P01AtanH2)) = q11EdgeS003G022082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P01AtanDown ^ 2) 1 4 q11EdgeS003G022082P01AtanH2 q11EdgeS003G022082P01AtanH1 q11EdgeS003G022082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cb9f19b4bd706958 : q11EdgeS003G022082P01AtanH0 = N3.frac (8926639111470805328692151596650528647825943194094153979121494317675989648499129187359616279821250375992767937541681621577173) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G022082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P01AtanH0_exact : hsum (-q11EdgeS003G022082P01AtanDown ^ 2) 0 6 = q11EdgeS003G022082P01AtanH0 := by
  have hBridge1 : q11EdgeS003G022082P01AtanDown = N3.frac (-92139311447) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-92139311447 : Int) * (-92139311447 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8489652713927265233809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G022082P01AtanDown * q11EdgeS003G022082P01AtanDown) = N3.frac (8489652713927265233809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P01AtanDown ^ 2) = (q11EdgeS003G022082P01AtanDown * q11EdgeS003G022082P01AtanDown) := pow_two q11EdgeS003G022082P01AtanDown
  have hBridge8 : (q11EdgeS003G022082P01AtanDown ^ 2) = N3.frac (8489652713927265233809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P01AtanDown ^ 2)) = N3.frac (-8489652713927265233809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8489652713927265233809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P01AtanH0 = N3.frac (8926639111470805328692151596650528647825943194094153979121494317675989648499129187359616279821250375992767937541681621577173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cb9f19b4bd706958
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P01AtanH1 = N3.frac (2456721941772425670230949712928701469946739417399366065692719593313406918154429384033632166417722363) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_61ed6e31a268d79f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8489652713927265233809 : Int) * (2456721941772425670230949712928701469946739417399366065692719593313406918154429384033632166417722363 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-20856716100332934465608334339907496726487378059105492836740352737354361789225552032104869294427209932636553343888442970667 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P01AtanDown ^ 2)) * q11EdgeS003G022082P01AtanH1) = N3.frac (-20856716100332934465608334339907496726487378059105492836740352737354361789225552032104869294427209932636553343888442970667) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-20856716100332934465608334339907496726487378059105492836740352737354361789225552032104869294427209932636553343888442970667 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8926639111470805328692151596650528647825943194094153979121494317675989648499129187359616279821250375992767937541681621577173 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G022082P01AtanDown ^ 2)) * q11EdgeS003G022082P01AtanH1)) = N3.frac (8926639111470805328692151596650528647825943194094153979121494317675989648499129187359616279821250375992767937541681621577173) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8926639111470805328692151596650528647825943194094153979121494317675989648499129187359616279821250375992767937541681621577173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8926639111470805328692151596650528647825943194094153979121494317675989648499129187359616279821250375992767937541681621577173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G022082P01AtanDown ^ 2)) * q11EdgeS003G022082P01AtanH1)) = q11EdgeS003G022082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P01AtanDown ^ 2) 0 5 q11EdgeS003G022082P01AtanH1 q11EdgeS003G022082P01AtanH0 q11EdgeS003G022082P01AtanH1_exact hBridge33
theorem q11EdgeS003G022082P01AtanP0_exact : (q11EdgeS003G022082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G022082P01AtanP0 := by
  have hBridge1 : q11EdgeS003G022082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G022082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1a2839bc14ccb936 : q11EdgeS003G022082P01AtanP1 = N3.frac (8489652713927265233809) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G022082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P01AtanP1_exact : (q11EdgeS003G022082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G022082P01AtanP1 := by
  have hBridge1 : q11EdgeS003G022082P01AtanP1 = N3.frac (8489652713927265233809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1a2839bc14ccb936
  have hBridge2 : q11EdgeS003G022082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G022082P01AtanDown = N3.frac (-92139311447) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-92139311447 : Int) * (-92139311447 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8489652713927265233809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G022082P01AtanDown * q11EdgeS003G022082P01AtanDown) = N3.frac (8489652713927265233809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P01AtanDown ^ 2) = (q11EdgeS003G022082P01AtanDown * q11EdgeS003G022082P01AtanDown) := pow_two q11EdgeS003G022082P01AtanDown
  have hBridge10 : (q11EdgeS003G022082P01AtanDown ^ 2) = N3.frac (8489652713927265233809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8489652713927265233809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8489652713927265233809 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P01AtanP0 * (q11EdgeS003G022082P01AtanDown ^ 2)) = N3.frac (8489652713927265233809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8489652713927265233809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8489652713927265233809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P01AtanP0 * (q11EdgeS003G022082P01AtanDown ^ 2)) = q11EdgeS003G022082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P01AtanDown ^ 2) 0 q11EdgeS003G022082P01AtanP0 q11EdgeS003G022082P01AtanP1 q11EdgeS003G022082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_990935d975d3f515 : q11EdgeS003G022082P01AtanP2 = N3.frac (72074203203092579985614133161464859436648481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G022082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P01AtanP2_exact : (q11EdgeS003G022082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G022082P01AtanP2 := by
  have hBridge1 : q11EdgeS003G022082P01AtanP2 = N3.frac (72074203203092579985614133161464859436648481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_990935d975d3f515
  have hBridge2 : q11EdgeS003G022082P01AtanP1 = N3.frac (8489652713927265233809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1a2839bc14ccb936
  have hBridge3 : q11EdgeS003G022082P01AtanDown = N3.frac (-92139311447) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-92139311447 : Int) * (-92139311447 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8489652713927265233809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G022082P01AtanDown * q11EdgeS003G022082P01AtanDown) = N3.frac (8489652713927265233809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P01AtanDown ^ 2) = (q11EdgeS003G022082P01AtanDown * q11EdgeS003G022082P01AtanDown) := pow_two q11EdgeS003G022082P01AtanDown
  have hBridge10 : (q11EdgeS003G022082P01AtanDown ^ 2) = N3.frac (8489652713927265233809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8489652713927265233809 : Int) * (8489652713927265233809 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (72074203203092579985614133161464859436648481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P01AtanP1 * (q11EdgeS003G022082P01AtanDown ^ 2)) = N3.frac (72074203203092579985614133161464859436648481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (72074203203092579985614133161464859436648481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (72074203203092579985614133161464859436648481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P01AtanP1 * (q11EdgeS003G022082P01AtanDown ^ 2)) = q11EdgeS003G022082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P01AtanDown ^ 2) 1 q11EdgeS003G022082P01AtanP1 q11EdgeS003G022082P01AtanP2 q11EdgeS003G022082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_adfb74d5579d5291 : q11EdgeS003G022082P01AtanP3 = N3.frac (611884954827280114549751544457606934012927001583440126757809694129) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G022082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P01AtanP3_exact : (q11EdgeS003G022082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G022082P01AtanP3 := by
  have hBridge1 : q11EdgeS003G022082P01AtanP3 = N3.frac (611884954827280114549751544457606934012927001583440126757809694129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_adfb74d5579d5291
  have hBridge2 : q11EdgeS003G022082P01AtanP2 = N3.frac (72074203203092579985614133161464859436648481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_990935d975d3f515
  have hBridge3 : q11EdgeS003G022082P01AtanDown = N3.frac (-92139311447) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-92139311447 : Int) * (-92139311447 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8489652713927265233809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G022082P01AtanDown * q11EdgeS003G022082P01AtanDown) = N3.frac (8489652713927265233809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P01AtanDown ^ 2) = (q11EdgeS003G022082P01AtanDown * q11EdgeS003G022082P01AtanDown) := pow_two q11EdgeS003G022082P01AtanDown
  have hBridge10 : (q11EdgeS003G022082P01AtanDown ^ 2) = N3.frac (8489652713927265233809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (72074203203092579985614133161464859436648481 : Int) * (8489652713927265233809 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (611884954827280114549751544457606934012927001583440126757809694129 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P01AtanP2 * (q11EdgeS003G022082P01AtanDown ^ 2)) = N3.frac (611884954827280114549751544457606934012927001583440126757809694129) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (611884954827280114549751544457606934012927001583440126757809694129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (611884954827280114549751544457606934012927001583440126757809694129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P01AtanP2 * (q11EdgeS003G022082P01AtanDown ^ 2)) = q11EdgeS003G022082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P01AtanDown ^ 2) 2 q11EdgeS003G022082P01AtanP2 q11EdgeS003G022082P01AtanP3 q11EdgeS003G022082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d5694013635bc9df : q11EdgeS003G022082P01AtanP4 = N3.frac (5194690767360680716600376271509974489464799447819924158754220886060598025120253959607361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G022082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P01AtanP4_exact : (q11EdgeS003G022082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G022082P01AtanP4 := by
  have hBridge1 : q11EdgeS003G022082P01AtanP4 = N3.frac (5194690767360680716600376271509974489464799447819924158754220886060598025120253959607361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d5694013635bc9df
  have hBridge2 : q11EdgeS003G022082P01AtanP3 = N3.frac (611884954827280114549751544457606934012927001583440126757809694129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_adfb74d5579d5291
  have hBridge3 : q11EdgeS003G022082P01AtanDown = N3.frac (-92139311447) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-92139311447 : Int) * (-92139311447 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8489652713927265233809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G022082P01AtanDown * q11EdgeS003G022082P01AtanDown) = N3.frac (8489652713927265233809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P01AtanDown ^ 2) = (q11EdgeS003G022082P01AtanDown * q11EdgeS003G022082P01AtanDown) := pow_two q11EdgeS003G022082P01AtanDown
  have hBridge10 : (q11EdgeS003G022082P01AtanDown ^ 2) = N3.frac (8489652713927265233809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (611884954827280114549751544457606934012927001583440126757809694129 : Int) * (8489652713927265233809 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5194690767360680716600376271509974489464799447819924158754220886060598025120253959607361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P01AtanP3 * (q11EdgeS003G022082P01AtanDown ^ 2)) = N3.frac (5194690767360680716600376271509974489464799447819924158754220886060598025120253959607361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5194690767360680716600376271509974489464799447819924158754220886060598025120253959607361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5194690767360680716600376271509974489464799447819924158754220886060598025120253959607361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P01AtanP3 * (q11EdgeS003G022082P01AtanDown ^ 2)) = q11EdgeS003G022082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P01AtanDown ^ 2) 3 q11EdgeS003G022082P01AtanP3 q11EdgeS003G022082P01AtanP4 q11EdgeS003G022082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c9ca52291a3ccc44 : q11EdgeS003G022082P01AtanP5 = N3.frac (44101120571136511044175323780757325102064696710634523737080050115941500170443217756135120671617170639502468049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G022082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P01AtanP5_exact : (q11EdgeS003G022082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G022082P01AtanP5 := by
  have hBridge1 : q11EdgeS003G022082P01AtanP5 = N3.frac (44101120571136511044175323780757325102064696710634523737080050115941500170443217756135120671617170639502468049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c9ca52291a3ccc44
  have hBridge2 : q11EdgeS003G022082P01AtanP4 = N3.frac (5194690767360680716600376271509974489464799447819924158754220886060598025120253959607361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d5694013635bc9df
  have hBridge3 : q11EdgeS003G022082P01AtanDown = N3.frac (-92139311447) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-92139311447 : Int) * (-92139311447 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8489652713927265233809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G022082P01AtanDown * q11EdgeS003G022082P01AtanDown) = N3.frac (8489652713927265233809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P01AtanDown ^ 2) = (q11EdgeS003G022082P01AtanDown * q11EdgeS003G022082P01AtanDown) := pow_two q11EdgeS003G022082P01AtanDown
  have hBridge10 : (q11EdgeS003G022082P01AtanDown ^ 2) = N3.frac (8489652713927265233809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5194690767360680716600376271509974489464799447819924158754220886060598025120253959607361 : Int) * (8489652713927265233809 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (44101120571136511044175323780757325102064696710634523737080050115941500170443217756135120671617170639502468049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P01AtanP4 * (q11EdgeS003G022082P01AtanDown ^ 2)) = N3.frac (44101120571136511044175323780757325102064696710634523737080050115941500170443217756135120671617170639502468049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44101120571136511044175323780757325102064696710634523737080050115941500170443217756135120671617170639502468049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (44101120571136511044175323780757325102064696710634523737080050115941500170443217756135120671617170639502468049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P01AtanP4 * (q11EdgeS003G022082P01AtanDown ^ 2)) = q11EdgeS003G022082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P01AtanDown ^ 2) 4 q11EdgeS003G022082P01AtanP4 q11EdgeS003G022082P01AtanP5 q11EdgeS003G022082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_41dcdac404297365 : q11EdgeS003G022082P01AtanP6 = N3.frac (374403197943982626357171296913193584580518773246816006179995741034789614585001158749534543268178027830799597685565973023888537068641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G022082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P01AtanP6_exact : (q11EdgeS003G022082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G022082P01AtanP6 := by
  have hBridge1 : q11EdgeS003G022082P01AtanP6 = N3.frac (374403197943982626357171296913193584580518773246816006179995741034789614585001158749534543268178027830799597685565973023888537068641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_41dcdac404297365
  have hBridge2 : q11EdgeS003G022082P01AtanP5 = N3.frac (44101120571136511044175323780757325102064696710634523737080050115941500170443217756135120671617170639502468049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c9ca52291a3ccc44
  have hBridge3 : q11EdgeS003G022082P01AtanDown = N3.frac (-92139311447) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-92139311447 : Int) * (-92139311447 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8489652713927265233809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G022082P01AtanDown * q11EdgeS003G022082P01AtanDown) = N3.frac (8489652713927265233809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P01AtanDown ^ 2) = (q11EdgeS003G022082P01AtanDown * q11EdgeS003G022082P01AtanDown) := pow_two q11EdgeS003G022082P01AtanDown
  have hBridge10 : (q11EdgeS003G022082P01AtanDown ^ 2) = N3.frac (8489652713927265233809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44101120571136511044175323780757325102064696710634523737080050115941500170443217756135120671617170639502468049 : Int) * (8489652713927265233809 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (374403197943982626357171296913193584580518773246816006179995741034789614585001158749534543268178027830799597685565973023888537068641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P01AtanP5 * (q11EdgeS003G022082P01AtanDown ^ 2)) = N3.frac (374403197943982626357171296913193584580518773246816006179995741034789614585001158749534543268178027830799597685565973023888537068641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (374403197943982626357171296913193584580518773246816006179995741034789614585001158749534543268178027830799597685565973023888537068641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (374403197943982626357171296913193584580518773246816006179995741034789614585001158749534543268178027830799597685565973023888537068641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P01AtanP5 * (q11EdgeS003G022082P01AtanDown ^ 2)) = q11EdgeS003G022082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P01AtanDown ^ 2) 5 q11EdgeS003G022082P01AtanP5 q11EdgeS003G022082P01AtanP6 q11EdgeS003G022082P01AtanP5_exact hBridge19
def q11EdgeS003G022082P01AtanSeries : QI := ⟨((-12926351022017918737986461491924814595294676336456671205310302487184716516096528357994781727110520126610975574917307010716287939595054322489596894475621762958383 : Rat) / (45045 * 2 ^ 520)), ((-12926351021877060508575143175963713048648928839596073049354206521747101744351235825413808030940334244979705671217237334757729343108224016717747647291613809638353 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G022082P01AtanShifted : QI := ⟨((2379454548957483005688965212723798400133457910136110100711154258296381953389673514416070924012125432116198787121865444776818799046276057229093017446506140184526132746137659649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2379454548970916293282858562043417088836719020285037742906664901161808013485600384676308282950946585613811797787154836903618469154447478377596455169041768459497846489764566783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G022082P01AtanPositive : QI := ⟨((20781918429489580636690110065821981368092713793646888814981117425510809140699101267932297664748940765872865028210698257506610746305284617029507316809573175683987073242381445377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20781918429503013924357728355107940912063346968742616059082427388858240127516165568030480197117286202032836489530397826012841261756719009877315850192663507724002378748640073471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G022082P01AtanValue : QI := ⟨((193709558895 : Rat) / 137438953472), ((774838235581 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_da9276ccc68f0956 : q11EdgeS003G022082P01AtanSeries.lo = N3.frac (-12926351022017918737986461491924814595294676336456671205310302487184716516096528357994781727110520126610975574917307010716287939595054322489596894475621762958383) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G022082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_df6e97dd68155004 : q11EdgeS003G022082P01AtanSeries.hi = N3.frac (-12926351021877060508575143175963713048648928839596073049354206521747101744351235825413808030940334244979705671217237334757729343108224016717747647291613809638353) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G022082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P01AtanSeries_exact : atser q11EdgeS003G022082P01AtanRatio = q11EdgeS003G022082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G022082P01AtanRatio q11EdgeS003G022082P01AtanDown q11EdgeS003G022082P01AtanUp q11EdgeS003G022082P01AtanH0 q11EdgeS003G022082P01AtanP6 q11EdgeS003G022082P01AtanSeries
    q11EdgeS003G022082P01AtanDown_exact q11EdgeS003G022082P01AtanUp_exact q11EdgeS003G022082P01AtanH0_exact q11EdgeS003G022082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P01AtanDown = N3.frac (-92139311447) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G022082P01AtanUp = N3.frac (-46069655723) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G022082P01AtanH0 = N3.frac (8926639111470805328692151596650528647825943194094153979121494317675989648499129187359616279821250375992767937541681621577173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cb9f19b4bd706958
  have hBridge7 : q11EdgeS003G022082P01AtanP6 = N3.frac (374403197943982626357171296913193584580518773246816006179995741034789614585001158749534543268178027830799597685565973023888537068641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_41dcdac404297365
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-92139311447 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92139311446 rfl
  have hBridge11 : q11EdgeS003G022082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-92139311447 : Int) * (8926639111470805328692151596650528647825943194094153979121494317675989648499129187359616279821250375992767937541681621577173 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-822494381266779882428273361148321381099230359407171224524249700388388767457009320302415699996861689882563496816748846474615138392799331 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G022082P01AtanDown * q11EdgeS003G022082P01AtanH0) = N3.frac (-822494381266779882428273361148321381099230359407171224524249700388388767457009320302415699996861689882563496816748846474615138392799331) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G022082P01AtanDown) = N3.frac (92139311447) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-92139311447) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (92139311447 : Int) * (374403197943982626357171296913193584580518773246816006179995741034789614585001158749534543268178027830799597685565973023888537068641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (34497252862113405269480437188213653413066756097018751394523304324338038360368515420879252348471552550544277950192663564913666287980717516033527 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G022082P01AtanDown) * q11EdgeS003G022082P01AtanP6) = N3.frac (34497252862113405269480437188213653413066756097018751394523304324338038360368515420879252348471552550544277950192663564913666287980717516033527) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34497252862113405269480437188213653413066756097018751394523304324338038360368515420879252348471552550544277950192663564913666287980717516033527 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (34497252862113405269480437188213653413066756097018751394523304324338038360368515420879252348471552550544277950192663564913666287980717516033527 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G022082P01AtanDown) * q11EdgeS003G022082P01AtanP6) / (13 : Rat)) = N3.frac (34497252862113405269480437188213653413066756097018751394523304324338038360368515420879252348471552550544277950192663564913666287980717516033527) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-822494381266779882428273361148321381099230359407171224524249700388388767457009320302415699996861689882563496816748846474615138392799331 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (34497252862113405269480437188213653413066756097018751394523304324338038360368515420879252348471552550544277950192663564913666287980717516033527 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-12926351022017918737986461491924814595294676336456671205310302487184716516096528357994781727110520126610975574917307010716287939595054322489596894475621762958383 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G022082P01AtanDown * q11EdgeS003G022082P01AtanH0) - (((-q11EdgeS003G022082P01AtanDown) * q11EdgeS003G022082P01AtanP6) / (13 : Rat))) = N3.frac (-12926351022017918737986461491924814595294676336456671205310302487184716516096528357994781727110520126610975574917307010716287939595054322489596894475621762958383) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-822494381266779882428273361148321381099230359407171224524249700388388767457009320302415699996861689882563496816748846474615138392799331 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (34497252862113405269480437188213653413066756097018751394523304324338038360368515420879252348471552550544277950192663564913666287980717516033527 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-12926351022017679672024127046026297095864962015838518652690550147237552469597560695388944373298653433392200667058131738870093104436549470782221188103235650616273 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G022082P01AtanDown * q11EdgeS003G022082P01AtanH0) + (((-q11EdgeS003G022082P01AtanDown) * q11EdgeS003G022082P01AtanP6) / (13 : Rat))) = N3.frac (-12926351022017679672024127046026297095864962015838518652690550147237552469597560695388944373298653433392200667058131738870093104436549470782221188103235650616273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-46069655723 : Int) * 1099511627776 - (-92139311447 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G022082P01AtanUp - q11EdgeS003G022082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-12926351022017679672024127046026297095864962015838518652690550147237552469597560695388944373298653433392200667058131738870093104436549470782221188103235650616273 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-12926351021877060508575143175963713048648928839596073049354206521747101744351235825413808030940334244979705671217237334757729343108224016717747647291613809638353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G022082P01AtanDown * q11EdgeS003G022082P01AtanH0) + (((-q11EdgeS003G022082P01AtanDown) * q11EdgeS003G022082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G022082P01AtanUp - q11EdgeS003G022082P01AtanDown)) = N3.frac (-12926351021877060508575143175963713048648928839596073049354206521747101744351235825413808030940334244979705671217237334757729343108224016717747647291613809638353) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G022082P01AtanSeries.lo = N3.frac (-12926351022017918737986461491924814595294676336456671205310302487184716516096528357994781727110520126610975574917307010716287939595054322489596894475621762958383) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_da9276ccc68f0956
  have hBridge53 : q11EdgeS003G022082P01AtanSeries.hi = N3.frac (-12926351021877060508575143175963713048648928839596073049354206521747101744351235825413808030940334244979705671217237334757729343108224016717747647291613809638353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df6e97dd68155004
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-12926351022017918737986461491924814595294676336456671205310302487184716516096528357994781727110520126610975574917307010716287939595054322489596894475621762958383 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-12926351022017918737986461491924814595294676336456671205310302487184716516096528357994781727110520126610975574917307010716287939595054322489596894475621762958383 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G022082P01AtanDown * q11EdgeS003G022082P01AtanH0) - (((-q11EdgeS003G022082P01AtanDown) * q11EdgeS003G022082P01AtanP6) / (13 : Rat))) = q11EdgeS003G022082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-12926351021877060508575143175963713048648928839596073049354206521747101744351235825413808030940334244979705671217237334757729343108224016717747647291613809638353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-12926351021877060508575143175963713048648928839596073049354206521747101744351235825413808030940334244979705671217237334757729343108224016717747647291613809638353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G022082P01AtanDown * q11EdgeS003G022082P01AtanH0) + (((-q11EdgeS003G022082P01AtanDown) * q11EdgeS003G022082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G022082P01AtanUp - q11EdgeS003G022082P01AtanDown)) = q11EdgeS003G022082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_d4e583b860fc176d : q11EdgeS003G022082P01AtanShifted.lo = N3.frac (2379454548957483005688965212723798400133457910136110100711154258296381953389673514416070924012125432116198787121865444776818799046276057229093017446506140184526132746137659649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G022082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_07c70f8ac8f6aa55 : q11EdgeS003G022082P01AtanShifted.hi = N3.frac (2379454548970916293282858562043417088836719020285037742906664901161808013485600384676308282950946585613811797787154836903618469154447478377596455169041768459497846489764566783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G022082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P01AtanShifted_exact : atanS q11EdgeS003G022082P01AtanReduced = q11EdgeS003G022082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G022082P01AtanReduced q11EdgeS003G022082P01AtanRatio q11EdgeS003G022082P01AtanIndex q11EdgeS003G022082P01AtanSeries q11EdgeS003G022082P01AtanShifted
    q11EdgeS003G022082P01AtanIndex_exact q11EdgeS003G022082P01AtanRatio_exact q11EdgeS003G022082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G022082P01AtanSeries.lo = N3.frac (-12926351022017918737986461491924814595294676336456671205310302487184716516096528357994781727110520126610975574917307010716287939595054322489596894475621762958383) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_da9276ccc68f0956
  have hBridge9 : q11EdgeS003G022082P01AtanSeries.hi = N3.frac (-12926351021877060508575143175963713048648928839596073049354206521747101744351235825413808030940334244979705671217237334757729343108224016717747647291613809638353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df6e97dd68155004
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-12926351022017918737986461491924814595294676336456671205310302487184716516096528357994781727110520126610975574917307010716287939595054322489596894475621762958383 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2379454548957483005688965212723798400133457910136110100711154258296381953389673514416070924012125432116198787121865444776818799046276057229093017446506140184526132746137659649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G022082P01AtanSeries.lo) = N3.frac (2379454548957483005688965212723798400133457910136110100711154258296381953389673514416070924012125432116198787121865444776818799046276057229093017446506140184526132746137659649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-12926351021877060508575143175963713048648928839596073049354206521747101744351235825413808030940334244979705671217237334757729343108224016717747647291613809638353 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2379454548970916293282858562043417088836719020285037742906664901161808013485600384676308282950946585613811797787154836903618469154447478377596455169041768459497846489764566783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G022082P01AtanSeries.hi) = N3.frac (2379454548970916293282858562043417088836719020285037742906664901161808013485600384676308282950946585613811797787154836903618469154447478377596455169041768459497846489764566783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G022082P01AtanShifted.lo = N3.frac (2379454548957483005688965212723798400133457910136110100711154258296381953389673514416070924012125432116198787121865444776818799046276057229093017446506140184526132746137659649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4e583b860fc176d
  have hBridge21 : q11EdgeS003G022082P01AtanShifted.hi = N3.frac (2379454548970916293282858562043417088836719020285037742906664901161808013485600384676308282950946585613811797787154836903618469154447478377596455169041768459497846489764566783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_07c70f8ac8f6aa55
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2379454548957483005688965212723798400133457910136110100711154258296381953389673514416070924012125432116198787121865444776818799046276057229093017446506140184526132746137659649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2379454548957483005688965212723798400133457910136110100711154258296381953389673514416070924012125432116198787121865444776818799046276057229093017446506140184526132746137659649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G022082P01AtanSeries.lo) = q11EdgeS003G022082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2379454548970916293282858562043417088836719020285037742906664901161808013485600384676308282950946585613811797787154836903618469154447478377596455169041768459497846489764566783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2379454548970916293282858562043417088836719020285037742906664901161808013485600384676308282950946585613811797787154836903618469154447478377596455169041768459497846489764566783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G022082P01AtanSeries.hi) = q11EdgeS003G022082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G022082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_fa3d889f79b8e7cf : q11EdgeS003G022082P01AtanPositive.lo = N3.frac (20781918429489580636690110065821981368092713793646888814981117425510809140699101267932297664748940765872865028210698257506610746305284617029507316809573175683987073242381445377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G022082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c4aa12653230ad2f : q11EdgeS003G022082P01AtanPositive.hi = N3.frac (20781918429503013924357728355107940912063346968742616059082427388858240127516165568030480197117286202032836489530397826012841261756719009877315850192663507724002378748640073471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G022082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P01AtanPositive_exact : atanP q11EdgeS003G022082P01AtanMagnitude = q11EdgeS003G022082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G022082P01AtanMagnitude q11EdgeS003G022082P01AtanReduced q11EdgeS003G022082P01AtanShifted q11EdgeS003G022082P01AtanPositive
    q11EdgeS003G022082P01AtanReduced_exact q11EdgeS003G022082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P01AtanMagnitude = N3.frac (721630159594155329561) (117473696675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (117473696675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117473696674999999999 rfl
  have hInt7 : (1 : Int) * 117473696675000000000 < (721630159594155329561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 604156462919155329560 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G022082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G022082P01AtanShifted.lo = N3.frac (2379454548957483005688965212723798400133457910136110100711154258296381953389673514416070924012125432116198787121865444776818799046276057229093017446506140184526132746137659649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4e583b860fc176d
  have hBridge24 : q11EdgeS003G022082P01AtanShifted.hi = N3.frac (2379454548970916293282858562043417088836719020285037742906664901161808013485600384676308282950946585613811797787154836903618469154447478377596455169041768459497846489764566783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_07c70f8ac8f6aa55
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2379454548970916293282858562043417088836719020285037742906664901161808013485600384676308282950946585613811797787154836903618469154447478377596455169041768459497846489764566783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20781918429489580636690110065821981368092713793646888814981117425510809140699101267932297664748940765872865028210698257506610746305284617029507316809573175683987073242381445377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G022082P01AtanShifted.hi) = N3.frac (20781918429489580636690110065821981368092713793646888814981117425510809140699101267932297664748940765872865028210698257506610746305284617029507316809573175683987073242381445377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2379454548957483005688965212723798400133457910136110100711154258296381953389673514416070924012125432116198787121865444776818799046276057229093017446506140184526132746137659649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20781918429503013924357728355107940912063346968742616059082427388858240127516165568030480197117286202032836489530397826012841261756719009877315850192663507724002378748640073471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G022082P01AtanShifted.lo) = N3.frac (20781918429503013924357728355107940912063346968742616059082427388858240127516165568030480197117286202032836489530397826012841261756719009877315850192663507724002378748640073471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G022082P01AtanPositive.lo = N3.frac (20781918429489580636690110065821981368092713793646888814981117425510809140699101267932297664748940765872865028210698257506610746305284617029507316809573175683987073242381445377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fa3d889f79b8e7cf
  have hBridge46 : q11EdgeS003G022082P01AtanPositive.hi = N3.frac (20781918429503013924357728355107940912063346968742616059082427388858240127516165568030480197117286202032836489530397826012841261756719009877315850192663507724002378748640073471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4aa12653230ad2f
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20781918429489580636690110065821981368092713793646888814981117425510809140699101267932297664748940765872865028210698257506610746305284617029507316809573175683987073242381445377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20781918429489580636690110065821981368092713793646888814981117425510809140699101267932297664748940765872865028210698257506610746305284617029507316809573175683987073242381445377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G022082P01AtanShifted.hi) = q11EdgeS003G022082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20781918429503013924357728355107940912063346968742616059082427388858240127516165568030480197117286202032836489530397826012841261756719009877315850192663507724002378748640073471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20781918429503013924357728355107940912063346968742616059082427388858240127516165568030480197117286202032836489530397826012841261756719009877315850192663507724002378748640073471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G022082P01AtanShifted.lo) = q11EdgeS003G022082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G022082P01AtanValue_exact : atanI q11EdgeS003G022082P01AtanArgument = q11EdgeS003G022082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G022082P01AtanArgument q11EdgeS003G022082P01AtanMagnitude q11EdgeS003G022082P01AtanPositive q11EdgeS003G022082P01AtanValue
    q11EdgeS003G022082P01AtanMagnitude_exact q11EdgeS003G022082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P01AtanArgument = N3.frac (721630159594155329561) (117473696675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (117473696675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117473696674999999999 rfl
  have hInt7 : (0 : Int) * 117473696675000000000 ≤ (721630159594155329561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 721630159594155329561 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G022082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G022082P01AtanPositive.lo = N3.frac (20781918429489580636690110065821981368092713793646888814981117425510809140699101267932297664748940765872865028210698257506610746305284617029507316809573175683987073242381445377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fa3d889f79b8e7cf
  have hBridge10 : q11EdgeS003G022082P01AtanPositive.hi = N3.frac (20781918429503013924357728355107940912063346968742616059082427388858240127516165568030480197117286202032836489530397826012841261756719009877315850192663507724002378748640073471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4aa12653230ad2f
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1549676471160 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20781918429489580636690110065821981368092713793646888814981117425510809140699101267932297664748940765872865028210698257506610746305284617029507316809573175683987073242381445377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11753132983265408648781194058782831002117863728647784694994781409051582977703400505600431282762412475992829233846539260009159350702550471241991021964746358472957197164899991552 rfl
  have hInt13 : (20781918429489580636690110065821981368092713793646888814981117425510809140699101267932297664748940765872865028210698257506610746305284617029507316809573175683987073242381445377 : Int) * 1099511627776 < ((1549676471160 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2991855010002762404693218930577089379042000367753200649232704558537451708201456026871258848119622799893339834806055079851859781408390281766727330561597833527042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G022082P01AtanPositive.lo) = N3.frac (1549676471160) 1099511627776 := root129_rdn_cert (1549676471160 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1549676471162 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20781918429503013924357728355107940912063346968742616059082427388858240127516165568030480197117286202032836489530397826012841261756719009877315850192663507724002378748640073471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11778200979803489293140620002656439311848286416588611404828037584514914026409376756618040079991289369434953868764283762038288972755822492658159844003957491613317128443444330495 rfl
  have hInt17 : (20781918429503013924357728355107940912063346968742616059082427388858240127516165568030480197117286202032836489530397826012841261756719009877315850192663507724002378748640073471 : Int) * 1099511627776 ≤ (1549676471162 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2966787013464681760333792986703481069311577679812373939399448383074120659495479775853650050890745906451215199888310577822730159355118260350558508522386700386682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G022082P01AtanPositive.hi) = N3.frac (1549676471162) 1099511627776 := root129_rup_cert (1549676471162 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G022082P01AtanValue.lo = N3.frac (193709558895) (137438953472) := rfl
  have hBridge20 : q11EdgeS003G022082P01AtanValue.hi = N3.frac (774838235581) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1549676471160 : Int) * 137438953472 = (193709558895 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G022082P01AtanPositive.lo) = q11EdgeS003G022082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1549676471162 : Int) * 549755813888 = (774838235581 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G022082P01AtanPositive.hi) = q11EdgeS003G022082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G022082P01 : EV := ⟨⟨((-40556652477 : Rat) / 274877906944), ((-10139163119 : Rat) / 68719476736)⟩, ⟨((1530593222069 : Rat) / 2199023255552), ((1530593222071 : Rat) / 2199023255552)⟩, ⟨((193709558895 : Rat) / 137438953472), ((774838235581 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G022082P01AtU_exact : edge q11EdgeS003G022082P01U q11EdgeS003G022082Y = q11EdgeS003G022082P01 := by
  refine q11Edge082_exact q11EdgeS003G022082P01U q11EdgeS003G022082Y q11EdgeS003G022082P01LogArgument q11EdgeS003G022082P01AtanArgument q11EdgeS003G022082P01LogValue q11EdgeS003G022082P01AtanValue q11EdgeS003G022082P01
    q11EdgeS003G022082P01LogArgument_exact q11EdgeS003G022082P01AtanArgument_exact q11EdgeS003G022082P01LogValue_exact q11EdgeS003G022082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P01U = N3.frac (5051411117159087306927) (2551578223230983802500) := rfl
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
  have hInt17 : 0 < (2551578223230983802500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2551578223230983802499 rfl
  have hInt18 : (0 : Int) * 2551578223230983802500 ≤ (5051411117159087306927 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5051411117159087306927 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G022082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1020631289292393521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1020631289292393520 rfl
  have hInt22 : (0 : Int) * 1020631289292393521 ≤ (328926350690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 328926350690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G022082P01LogValue.lo = N3.frac (1530593222069) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G022082P01LogValue.hi = N3.frac (1530593222071) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1530593222069 : Int) * (2199023255552 : Int) = (1530593222069 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P01LogValue.lo) = N3.frac (1530593222069) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1530593222071 : Int) * (2199023255552 : Int) = (1530593222071 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P01LogValue.hi) = N3.frac (1530593222071) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G022082P01AtanValue.lo = N3.frac (193709558895) (137438953472) := rfl
  have hBridge37 : q11EdgeS003G022082P01AtanValue.hi = N3.frac (774838235581) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1530593222069 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-668430033483 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P01LogValue.lo) - (1 : Rat)) = N3.frac (-668430033483) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2551578223230983802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5610979851244985797449330196480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5051411117159087306927 : Int) * (-668430033483 : Int) * (5610979851244985797449330196480000 : Int) = (-3376514902179047164406934907836741 : Int) * 2551578223230983802500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P01LogValue.lo) - (1 : Rat))) = N3.frac (-3376514902179047164406934907836741) (5610979851244985797449330196480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1095894502196286288564322304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (328926350690000000 : Int) * (193709558895 : Int) * (1095894502196286288564322304 : Int) = (497782642977359210058984375 : Int) * 1020631289292393521 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS003G022082Y * q11EdgeS003G022082P01AtanValue.lo) = N3.frac (497782642977359210058984375) (1095894502196286288564322304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5610979851244985797449330196480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1095894502196286288564322304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5610979851244985797449330196480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3376514902179047164406934907836741 : Int) * 1095894502196286288564322304 + (497782642977359210058984375 : Int) * 5610979851244985797449330196480000) * (5610979851244985797449330196480000 : Int) = (-827867770134968008904934907836741 : Int) * 5610979851244985797449330196480000 * 1095894502196286288564322304 := rfl
  have hBridge57 : ((q11EdgeS003G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P01AtanValue.lo)) = N3.frac (-827867770134968008904934907836741) (5610979851244985797449330196480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1530593222071 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-668430033481 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P01LogValue.hi) - (1 : Rat)) = N3.frac (-668430033481) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2551578223230983802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5610979851244985797449330196480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5051411117159087306927 : Int) * (-668430033481 : Int) * (5610979851244985797449330196480000 : Int) = (-3376514902168944342172616733222887 : Int) * 2551578223230983802500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P01LogValue.hi) - (1 : Rat))) = N3.frac (-3376514902168944342172616733222887) (5610979851244985797449330196480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4383578008785145154257289216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (328926350690000000 : Int) * (774838235581 : Int) * (4383578008785145154257289216 : Int) = (1991130571912006577350703125 : Int) * 1020631289292393521 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G022082Y * q11EdgeS003G022082P01AtanValue.hi) = N3.frac (1991130571912006577350703125) (4383578008785145154257289216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5610979851244985797449330196480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4383578008785145154257289216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5610979851244985797449330196480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3376514902168944342172616733222887 : Int) * 4383578008785145154257289216 + (1991130571912006577350703125 : Int) * 5610979851244985797449330196480000) * (5610979851244985797449330196480000 : Int) = (-827867770121575923163716733222887 : Int) * 5610979851244985797449330196480000 * 4383578008785145154257289216 := rfl
  have hBridge77 : ((q11EdgeS003G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P01AtanValue.hi)) = N3.frac (-827867770121575923163716733222887) (5610979851244985797449330196480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5610979851244985797449330196480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-162226609908 : Int) * 5610979851244985797449330196480000 ≤ (-827867770134968008904934907836741 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5182104415062147425346318954921984 rfl
  have hInt80 : (-827867770134968008904934907836741 : Int) * 1099511627776 < ((-162226609908 : Int)+1) * 5610979851244985797449330196480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428875436182838372103011241558015 rfl
  have hBridge81 : (rdn ((q11EdgeS003G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P01AtanValue.lo))) = N3.frac (-162226609908) 1099511627776 := root129_rdn_cert (-162226609908 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5610979851244985797449330196480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-162226609904 : Int)-1) * 5610979851244985797449330196480000 < (-827867770121575923163716733222887 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3073918853969744699832340146290687 rfl
  have hInt84 : (-827867770121575923163716733222887 : Int) * 1099511627776 ≤ (-162226609904 : Int) * 5610979851244985797449330196480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2537060997275241097616990050189312 rfl
  have hBridge85 : (rup ((q11EdgeS003G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P01AtanValue.hi))) = N3.frac (-162226609904) 1099511627776 := root129_rup_cert (-162226609904 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G022082P01.g.lo = N3.frac (-40556652477) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-162226609908 : Int) * 274877906944 = (-40556652477 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P01AtanValue.lo))) = q11EdgeS003G022082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G022082P01.g.hi = N3.frac (-10139163119) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-162226609904 : Int) * 68719476736 = (-10139163119 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G022082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P01AtanValue.hi))) = q11EdgeS003G022082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G022082P01.l.lo = N3.frac (1530593222069) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1530593222069 : Int) * 2199023255552 = (1530593222069 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P01LogValue.lo) = q11EdgeS003G022082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G022082P01.l.hi = N3.frac (1530593222071) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1530593222071 : Int) * 2199023255552 = (1530593222071 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P01LogValue.hi) = q11EdgeS003G022082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G022082P01.a.lo = N3.frac (193709558895) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (193709558895 : Int) * 137438953472 = (193709558895 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS003G022082P01AtanValue.lo = q11EdgeS003G022082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G022082P01.a.hi = N3.frac (774838235581) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (774838235581 : Int) * 549755813888 = (774838235581 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G022082P01AtanValue.hi = q11EdgeS003G022082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G022082P01_exact : edge (q11EdgeS003G022082X - pinnedEdge 1) q11EdgeS003G022082Y = q11EdgeS003G022082P01 := by
  rw [q11EdgeS003G022082P01U_exact]
  exact q11EdgeS003G022082P01AtU_exact

end Li2Lean.P0.Q11Data
end
