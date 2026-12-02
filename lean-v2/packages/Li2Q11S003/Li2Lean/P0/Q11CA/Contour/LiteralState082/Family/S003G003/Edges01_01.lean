/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G003.Coordinates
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
def q11EdgeS003G003082P01U : Rat := ((316665516873157559047 : Rat) / 157660382952860702500)
def q11EdgeS003G003082P01LogArgument : Rat := ((101432704145777911291655631924915291548209 : Rat) / 24856796352842689605820228368793506250000)
def q11EdgeS003G003082P01AtanArgument : Rat := ((316665516873157559047 : Rat) / 33994919756250000000)
theorem q11EdgeS003G003082P01U_exact : q11EdgeS003G003082X - pinnedEdge 1 = q11EdgeS003G003082P01U := by
  have hBridge1 : q11EdgeS003G003082X = N3.frac (751576320960960644969) (315320765905721405000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (157660382952860702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751576320960960644969 : Int) * 32 - (12 : Int) * 315320765905721405000) * (157660382952860702500 : Int) = (316665516873157559047 : Int) * 315320765905721405000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G003082X - pinnedEdge 1) = N3.frac (316665516873157559047) (157660382952860702500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G003082P01U = N3.frac (316665516873157559047) (157660382952860702500) := rfl
  have hInt9 : (157660382952860702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (157660382952860702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (316665516873157559047 : Int) * 157660382952860702500 = (316665516873157559047 : Int) * 157660382952860702500 := rfl
  have hBridge12 : (q11EdgeS003G003082X - pinnedEdge 1) = q11EdgeS003G003082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G003082P01LogArgument_exact : q11EdgeS003G003082P01U ^ 2 + q11EdgeS003G003082Y ^ 2 = q11EdgeS003G003082P01LogArgument := by
  have hBridge1 : q11EdgeS003G003082P01U = N3.frac (316665516873157559047) (157660382952860702500) := rfl
  have hInt2 : (157660382952860702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (157660382952860702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24856796352842689605820228368793506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (316665516873157559047 : Int) * (316665516873157559047 : Int) * (24856796352842689605820228368793506250000 : Int) = (100277049576544034732241569424915291548209 : Int) * 157660382952860702500 * 157660382952860702500 := rfl
  have hBridge6 : (q11EdgeS003G003082P01U * q11EdgeS003G003082P01U) = N3.frac (100277049576544034732241569424915291548209) (24856796352842689605820228368793506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P01U ^ 2) = (q11EdgeS003G003082P01U * q11EdgeS003G003082P01U) := pow_two q11EdgeS003G003082P01U
  have hBridge8 : (q11EdgeS003G003082P01U ^ 2) = N3.frac (100277049576544034732241569424915291548209) (24856796352842689605820228368793506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082Y = N3.frac (13597967902500000) (63064153181144281) := rfl
  have hInt10 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3977087416454830336931236539006961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13597967902500000 : Int) * (13597967902500000 : Int) * (3977087416454830336931236539006961 : Int) = (184904731077420249506250000000000 : Int) * 63064153181144281 * 63064153181144281 := rfl
  have hBridge14 : (q11EdgeS003G003082Y * q11EdgeS003G003082Y) = N3.frac (184904731077420249506250000000000) (3977087416454830336931236539006961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G003082Y ^ 2) = (q11EdgeS003G003082Y * q11EdgeS003G003082Y) := pow_two q11EdgeS003G003082Y
  have hBridge16 : (q11EdgeS003G003082Y ^ 2) = N3.frac (184904731077420249506250000000000) (3977087416454830336931236539006961) := hBridge15.trans hBridge14
  have hInt17 : (24856796352842689605820228368793506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3977087416454830336931236539006961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24856796352842689605820228368793506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((100277049576544034732241569424915291548209 : Int) * 3977087416454830336931236539006961 + (184904731077420249506250000000000 : Int) * 24856796352842689605820228368793506250000) * (24856796352842689605820228368793506250000 : Int) = (101432704145777911291655631924915291548209 : Int) * 24856796352842689605820228368793506250000 * 3977087416454830336931236539006961 := rfl
  have hBridge21 : ((q11EdgeS003G003082P01U ^ 2) + (q11EdgeS003G003082Y ^ 2)) = N3.frac (101432704145777911291655631924915291548209) (24856796352842689605820228368793506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G003082P01LogArgument = N3.frac (101432704145777911291655631924915291548209) (24856796352842689605820228368793506250000) := rfl
  have hInt23 : (24856796352842689605820228368793506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24856796352842689605820228368793506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (101432704145777911291655631924915291548209 : Int) * 24856796352842689605820228368793506250000 = (101432704145777911291655631924915291548209 : Int) * 24856796352842689605820228368793506250000 := rfl
  have hBridge26 : ((q11EdgeS003G003082P01U ^ 2) + (q11EdgeS003G003082Y ^ 2)) = q11EdgeS003G003082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G003082P01AtanArgument_exact : q11EdgeS003G003082P01U / q11EdgeS003G003082Y = q11EdgeS003G003082P01AtanArgument := by
  have hBridge1 : q11EdgeS003G003082P01U = N3.frac (316665516873157559047) (157660382952860702500) := rfl
  have hBridge2 : q11EdgeS003G003082Y = N3.frac (13597967902500000) (63064153181144281) := rfl
  have hInt3 : (157660382952860702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33994919756250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13597967902500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (316665516873157559047 : Int) * 63064153181144281 * (33994919756250000000 : Int) = (316665516873157559047 : Int) * 157660382952860702500 * (13597967902500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G003082P01U / q11EdgeS003G003082Y) = N3.frac (316665516873157559047) (33994919756250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G003082P01AtanArgument = N3.frac (316665516873157559047) (33994919756250000000) := rfl
  have hInt10 : (33994919756250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (33994919756250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (316665516873157559047 : Int) * 33994919756250000000 = (316665516873157559047 : Int) * 33994919756250000000 := rfl
  have hBridge13 : (q11EdgeS003G003082P01U / q11EdgeS003G003082Y) = q11EdgeS003G003082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G003082P01LogK : Int := 2
def q11EdgeS003G003082P01LogDown : Rat := ((140211197249 : Rat) / 137438953472)
def q11EdgeS003G003082P01LogUp : Rat := ((1121689577993 : Rat) / 1099511627776)
def q11EdgeS003G003082P01LogY : Rat := ((2772243777 : Rat) / 277650150721)
theorem q11EdgeS003G003082P01LogK_exact : logRed q11EdgeS003G003082P01LogArgument = q11EdgeS003G003082P01LogK := by
  have hBridge1 : q11EdgeS003G003082P01LogArgument = N3.frac (101432704145777911291655631924915291548209) (24856796352842689605820228368793506250000) := rfl
  have hInt2 : (24856796352842689605820228368793506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (6879417804680660833055872850036620426689 : Int) * 101432704145777911291655631924915291548209 + (-28072722686066034663633144867568317958799 : Int) * 24856796352842689605820228368793506250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G003082P01LogArgument.num = (101432704145777911291655631924915291548209 : Int) ∧ q11EdgeS003G003082P01LogArgument.den = (24856796352842689605820228368793506250000 : Nat) := N3.canonical hInt2 (6879417804680660833055872850036620426689) (-28072722686066034663633144867568317958799) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 101432704145777911291655631924915291548209 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (101432704145777911291655631924915291548209 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 101432704145777911291655631924915291548209 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24856796352842689605820228368793506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24856796352842689605820228368793506250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24856796352842689605820228368793506250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (24856796352842689605820228368793506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (101432704145777911291655631924915291548209 : Int) * 1 * (99427185411370758423280913475174025000000 : Int) = (101432704145777911291655631924915291548209 : Int) * 24856796352842689605820228368793506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G003082P01LogArgument / pow2z (2 : Int)) = N3.frac (101432704145777911291655631924915291548209) (99427185411370758423280913475174025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (99427185411370758423280913475174025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99427185411370758423280913475174024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (101432704145777911291655631924915291548209 : Int) * 3 ≤ (4 : Int) * 99427185411370758423280913475174025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93410629208149299818156758125950225355373 rfl
  have hBridge42 : (q11EdgeS003G003082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (99427185411370758423280913475174025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99427185411370758423280913475174024999999 rfl
  have hInt45 : (2 : Int) * 99427185411370758423280913475174025000000 ≤ (101432704145777911291655631924915291548209 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105443741614592217028405068824397824644627 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G003082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G003082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G003082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 101432704145777911291655631924915291548209 : Int) - (Nat.log2 24856796352842689605820228368793506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G003082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G003082P01LogDown_exact : rdn (q11EdgeS003G003082P01LogArgument / pow2z q11EdgeS003G003082P01LogK) = q11EdgeS003G003082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G003082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G003082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G003082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P01LogArgument = N3.frac (101432704145777911291655631924915291548209) (24856796352842689605820228368793506250000) := rfl
  have hInt10 : (24856796352842689605820228368793506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (101432704145777911291655631924915291548209 : Int) * 1 * (99427185411370758423280913475174025000000 : Int) = (101432704145777911291655631924915291548209 : Int) * 24856796352842689605820228368793506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P01LogArgument / pow2z q11EdgeS003G003082P01LogK) = N3.frac (101432704145777911291655631924915291548209) (99427185411370758423280913475174025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (99427185411370758423280913475174025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1121689577992 : Int) * 99427185411370758423280913475174025000000 ≤ (101432704145777911291655631924915291548209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32889908014667399765306150074834967453184 rfl
  have hInt18 : (101432704145777911291655631924915291548209 : Int) * 1099511627776 < ((1121689577992 : Int)+1) * 99427185411370758423280913475174025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66537277396703358657974763400339057546815 rfl
  have hBridge19 : (rdn (q11EdgeS003G003082P01LogArgument / pow2z q11EdgeS003G003082P01LogK)) = N3.frac (1121689577992) 1099511627776 := root129_rdn_cert (1121689577992 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G003082P01LogDown = N3.frac (140211197249) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1121689577992 : Int) * 137438953472 = (140211197249 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G003082P01LogArgument / pow2z q11EdgeS003G003082P01LogK)) = q11EdgeS003G003082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G003082P01LogUp_exact : rup (q11EdgeS003G003082P01LogArgument / pow2z q11EdgeS003G003082P01LogK) = q11EdgeS003G003082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G003082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G003082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G003082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P01LogArgument = N3.frac (101432704145777911291655631924915291548209) (24856796352842689605820228368793506250000) := rfl
  have hInt10 : (24856796352842689605820228368793506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (101432704145777911291655631924915291548209 : Int) * 1 * (99427185411370758423280913475174025000000 : Int) = (101432704145777911291655631924915291548209 : Int) * 24856796352842689605820228368793506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P01LogArgument / pow2z q11EdgeS003G003082P01LogK) = N3.frac (101432704145777911291655631924915291548209) (99427185411370758423280913475174025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (99427185411370758423280913475174025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1121689577993 : Int)-1) * 99427185411370758423280913475174025000000 < (101432704145777911291655631924915291548209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32889908014667399765306150074834967453183 rfl
  have hInt18 : (101432704145777911291655631924915291548209 : Int) * 1099511627776 ≤ (1121689577993 : Int) * 99427185411370758423280913475174025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66537277396703358657974763400339057546816 rfl
  have hBridge19 : (rup (q11EdgeS003G003082P01LogArgument / pow2z q11EdgeS003G003082P01LogK)) = N3.frac (1121689577993) 1099511627776 := root129_rup_cert (1121689577993 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G003082P01LogUp = N3.frac (1121689577993) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1121689577993 : Int) * 1099511627776 = (1121689577993 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G003082P01LogArgument / pow2z q11EdgeS003G003082P01LogK)) = q11EdgeS003G003082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G003082P01LogY_exact : logCoordinate q11EdgeS003G003082P01LogDown = q11EdgeS003G003082P01LogY := by
  have hBridge1 : q11EdgeS003G003082P01LogDown = N3.frac (140211197249) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((140211197249 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (2772243777 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS003G003082P01LogDown - (1 : Rat)) = N3.frac (2772243777) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((140211197249 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (277650150721 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS003G003082P01LogDown + (1 : Rat)) = N3.frac (277650150721) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (277650150721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (277650150721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2772243777 : Int) * 137438953472 * (277650150721 : Int) = (2772243777 : Int) * 137438953472 * (277650150721 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G003082P01LogDown - (1 : Rat)) / (q11EdgeS003G003082P01LogDown + (1 : Rat))) = N3.frac (2772243777) (277650150721) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G003082P01LogDown = ((q11EdgeS003G003082P01LogDown - (1 : Rat)) / (q11EdgeS003G003082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G003082P01LogDown = N3.frac (2772243777) (277650150721) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G003082P01LogY = N3.frac (2772243777) (277650150721) := rfl
  have hInt23 : (277650150721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (277650150721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2772243777 : Int) * 277650150721 = (2772243777 : Int) * 277650150721 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G003082P01LogDown = q11EdgeS003G003082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G003082P01LogH0 : Rat := ((1048224479954221828605308702308289903548406221830873167332867494466540012834536064691232018897108877484468669253011212 : Rat) / 1048189645292561346318221001486449064423002595899908553848833487850927184024355143596615919467555595989132929459152385)
def q11EdgeS003G003082P01LogH1 : Rat := ((13597842823856852222436074522681997751414439269997444565192883786783914516492854509680585955489 : Rat) / 40791088333067228792214931318853443192792754699666792232059497901228729796394623711686590349955)
def q11EdgeS003G003082P01LogH2 : Rat := ((35278420608218353204913556799006250737213251691129557525823420488528992 : Rat) / 176379542138174058218900147071790060699085284668953351408373106967523585)
def q11EdgeS003G003082P01LogH3 : Rat := ((65375950450516852331983939975545481544923261495 : Rat) / 457596168518791731735202292879891686358947426637)
def q11EdgeS003G003082P01LogH4 : Rat := ((848054836169366222049812 : Rat) / 7631871013344007665164259)
def q11EdgeS003G003082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G003082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G003082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G003082P01LogP1 : Rat := ((7685335559115225729 : Rat) / 77089606195394016819841)
def q11EdgeS003G003082P01LogP2 : Rat := ((59064382656200939265804071990623581441 : Rat) / 5942807383360931580976653154284307615051265281)
def q11EdgeS003G003082P01LogP3 : Rat := ((453929600304889686938179096793922323998737843855130095489 : Rat) / 458128680878374177191948433952701456361260479659619094567202875240321)
def q11EdgeS003G003082P01LogP4 : Rat := ((3488601298558130321708175183742867596072060285050949730570772728993559636481 : Rat) / 35316959595729202417502105037968349084669051688023196737713850996734830992549457759036008961)
def q11EdgeS003G003082P01LogP5 : Rat := ((26811071611384351017796655575816248059527934502401620773953972505089045030026145273297498219649 : Rat) / 2722570507253406094333041562302465102397409339999762477529437630781629049413909463887314076539105444127617998595201)
def q11EdgeS003G003082P01LogP6 : Rat := ((206052082032956907364903445473313743274340125737834088682205044927129536924956998392071625731383260665026258149121 : Rat) / 209881888243359205457608080507269025709853931978198060439385700603861101697632207135632028468551699931399738829668242259235149303504183041)
theorem q11EdgeS003G003082P01LogH6_exact : hsum (q11EdgeS003G003082P01LogY ^ 2) 6 0 = q11EdgeS003G003082P01LogH6 := by
  have hBridge1 : q11EdgeS003G003082P01LogY = N3.frac (2772243777) (277650150721) := rfl
  have hInt2 : (277650150721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (277650150721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77089606195394016819841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2772243777 : Int) * (2772243777 : Int) * (77089606195394016819841 : Int) = (7685335559115225729 : Int) * 277650150721 * 277650150721 := rfl
  have hBridge6 : (q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogY) = N3.frac (7685335559115225729) (77089606195394016819841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P01LogY ^ 2) = (q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogY) := pow_two q11EdgeS003G003082P01LogY
  have hBridge8 : (q11EdgeS003G003082P01LogY ^ 2) = N3.frac (7685335559115225729) (77089606195394016819841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G003082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G003082P01LogH5_exact : hsum (q11EdgeS003G003082P01LogY ^ 2) 5 1 = q11EdgeS003G003082P01LogH5 := by
  have hBridge1 : q11EdgeS003G003082P01LogY = N3.frac (2772243777) (277650150721) := rfl
  have hInt2 : (277650150721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (277650150721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77089606195394016819841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2772243777 : Int) * (2772243777 : Int) * (77089606195394016819841 : Int) = (7685335559115225729 : Int) * 277650150721 * 277650150721 := rfl
  have hBridge6 : (q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogY) = N3.frac (7685335559115225729) (77089606195394016819841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P01LogY ^ 2) = (q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogY) := pow_two q11EdgeS003G003082P01LogY
  have hBridge8 : (q11EdgeS003G003082P01LogY ^ 2) = N3.frac (7685335559115225729) (77089606195394016819841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (77089606195394016819841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7685335559115225729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 77089606195394016819841 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G003082P01LogY ^ 2) * q11EdgeS003G003082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G003082P01LogY ^ 2) * q11EdgeS003G003082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G003082P01LogY ^ 2) * q11EdgeS003G003082P01LogH6)) = q11EdgeS003G003082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P01LogY ^ 2) 5 0 q11EdgeS003G003082P01LogH6 q11EdgeS003G003082P01LogH5 q11EdgeS003G003082P01LogH6_exact hBridge32
theorem q11EdgeS003G003082P01LogH4_exact : hsum (q11EdgeS003G003082P01LogY ^ 2) 4 2 = q11EdgeS003G003082P01LogH4 := by
  have hBridge1 : q11EdgeS003G003082P01LogY = N3.frac (2772243777) (277650150721) := rfl
  have hInt2 : (277650150721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (277650150721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77089606195394016819841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2772243777 : Int) * (2772243777 : Int) * (77089606195394016819841 : Int) = (7685335559115225729 : Int) * 277650150721 * 277650150721 := rfl
  have hBridge6 : (q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogY) = N3.frac (7685335559115225729) (77089606195394016819841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P01LogY ^ 2) = (q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogY) := pow_two q11EdgeS003G003082P01LogY
  have hBridge8 : (q11EdgeS003G003082P01LogY ^ 2) = N3.frac (7685335559115225729) (77089606195394016819841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P01LogH4 = N3.frac (848054836169366222049812) (7631871013344007665164259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (77089606195394016819841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (847985668149334185018251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7685335559115225729 : Int) * (1 : Int) * (847985668149334185018251 : Int) = (7685335559115225729 : Int) * 77089606195394016819841 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G003082P01LogY ^ 2) * q11EdgeS003G003082P01LogH5) = N3.frac (7685335559115225729) (847985668149334185018251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (847985668149334185018251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7631871013344007665164259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 847985668149334185018251 + (7685335559115225729 : Int) * 9) * (7631871013344007665164259 : Int) = (848054836169366222049812 : Int) * 9 * 847985668149334185018251 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G003082P01LogY ^ 2) * q11EdgeS003G003082P01LogH5)) = N3.frac (848054836169366222049812) (7631871013344007665164259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7631871013344007665164259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7631871013344007665164259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (848054836169366222049812 : Int) * 7631871013344007665164259 = (848054836169366222049812 : Int) * 7631871013344007665164259 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G003082P01LogY ^ 2) * q11EdgeS003G003082P01LogH5)) = q11EdgeS003G003082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P01LogY ^ 2) 4 1 q11EdgeS003G003082P01LogH5 q11EdgeS003G003082P01LogH4 q11EdgeS003G003082P01LogH5_exact hBridge32
theorem q11EdgeS003G003082P01LogH3_exact : hsum (q11EdgeS003G003082P01LogY ^ 2) 3 3 = q11EdgeS003G003082P01LogH3 := by
  have hBridge1 : q11EdgeS003G003082P01LogY = N3.frac (2772243777) (277650150721) := rfl
  have hInt2 : (277650150721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (277650150721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77089606195394016819841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2772243777 : Int) * (2772243777 : Int) * (77089606195394016819841 : Int) = (7685335559115225729 : Int) * 277650150721 * 277650150721 := rfl
  have hBridge6 : (q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogY) = N3.frac (7685335559115225729) (77089606195394016819841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P01LogY ^ 2) = (q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogY) := pow_two q11EdgeS003G003082P01LogY
  have hBridge8 : (q11EdgeS003G003082P01LogY ^ 2) = N3.frac (7685335559115225729) (77089606195394016819841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P01LogH3 = N3.frac (65375950450516852331983939975545481544923261495) (457596168518791731735202292879891686358947426637) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P01LogH4 = N3.frac (848054836169366222049812) (7631871013344007665164259) := rfl
  have hInt19 : (77089606195394016819841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7631871013344007665164259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65370881216970247390743184697127383765563918091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7685335559115225729 : Int) * (848054836169366222049812 : Int) * (65370881216970247390743184697127383765563918091 : Int) = (724176220943563034393611202585397051334772 : Int) * 77089606195394016819841 * 7631871013344007665164259 := rfl
  have hBridge23 : ((q11EdgeS003G003082P01LogY ^ 2) * q11EdgeS003G003082P01LogH4) = N3.frac (724176220943563034393611202585397051334772) (65370881216970247390743184697127383765563918091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (65370881216970247390743184697127383765563918091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (457596168518791731735202292879891686358947426637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 65370881216970247390743184697127383765563918091 + (724176220943563034393611202585397051334772 : Int) * 7) * (457596168518791731735202292879891686358947426637 : Int) = (65375950450516852331983939975545481544923261495 : Int) * 7 * 65370881216970247390743184697127383765563918091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G003082P01LogY ^ 2) * q11EdgeS003G003082P01LogH4)) = N3.frac (65375950450516852331983939975545481544923261495) (457596168518791731735202292879891686358947426637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (457596168518791731735202292879891686358947426637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (457596168518791731735202292879891686358947426637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (65375950450516852331983939975545481544923261495 : Int) * 457596168518791731735202292879891686358947426637 = (65375950450516852331983939975545481544923261495 : Int) * 457596168518791731735202292879891686358947426637 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G003082P01LogY ^ 2) * q11EdgeS003G003082P01LogH4)) = q11EdgeS003G003082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P01LogY ^ 2) 3 2 q11EdgeS003G003082P01LogH4 q11EdgeS003G003082P01LogH3 q11EdgeS003G003082P01LogH4_exact hBridge32
theorem q11EdgeS003G003082P01LogH2_exact : hsum (q11EdgeS003G003082P01LogY ^ 2) 2 4 = q11EdgeS003G003082P01LogH2 := by
  have hBridge1 : q11EdgeS003G003082P01LogY = N3.frac (2772243777) (277650150721) := rfl
  have hInt2 : (277650150721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (277650150721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77089606195394016819841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2772243777 : Int) * (2772243777 : Int) * (77089606195394016819841 : Int) = (7685335559115225729 : Int) * 277650150721 * 277650150721 := rfl
  have hBridge6 : (q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogY) = N3.frac (7685335559115225729) (77089606195394016819841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P01LogY ^ 2) = (q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogY) := pow_two q11EdgeS003G003082P01LogY
  have hBridge8 : (q11EdgeS003G003082P01LogY ^ 2) = N3.frac (7685335559115225729) (77089606195394016819841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P01LogH2 = N3.frac (35278420608218353204913556799006250737213251691129557525823420488528992) (176379542138174058218900147071790060699085284668953351408373106967523585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P01LogH3 = N3.frac (65375950450516852331983939975545481544923261495) (457596168518791731735202292879891686358947426637) := rfl
  have hInt19 : (77089606195394016819841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (457596168518791731735202292879891686358947426637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35275908427634811643780029414358012139817056933790670281674621393504717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7685335559115225729 : Int) * (65375950450516852331983939975545481544923261495 : Int) * (35275908427634811643780029414358012139817056933790670281674621393504717 : Int) = (502436116708312226705476929647719479238951467777448829759819004855 : Int) * 77089606195394016819841 * 457596168518791731735202292879891686358947426637 := rfl
  have hBridge23 : ((q11EdgeS003G003082P01LogY ^ 2) * q11EdgeS003G003082P01LogH3) = N3.frac (502436116708312226705476929647719479238951467777448829759819004855) (35275908427634811643780029414358012139817056933790670281674621393504717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35275908427634811643780029414358012139817056933790670281674621393504717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (176379542138174058218900147071790060699085284668953351408373106967523585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 35275908427634811643780029414358012139817056933790670281674621393504717 + (502436116708312226705476929647719479238951467777448829759819004855 : Int) * 5) * (176379542138174058218900147071790060699085284668953351408373106967523585 : Int) = (35278420608218353204913556799006250737213251691129557525823420488528992 : Int) * 5 * 35275908427634811643780029414358012139817056933790670281674621393504717 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G003082P01LogY ^ 2) * q11EdgeS003G003082P01LogH3)) = N3.frac (35278420608218353204913556799006250737213251691129557525823420488528992) (176379542138174058218900147071790060699085284668953351408373106967523585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (176379542138174058218900147071790060699085284668953351408373106967523585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (176379542138174058218900147071790060699085284668953351408373106967523585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35278420608218353204913556799006250737213251691129557525823420488528992 : Int) * 176379542138174058218900147071790060699085284668953351408373106967523585 = (35278420608218353204913556799006250737213251691129557525823420488528992 : Int) * 176379542138174058218900147071790060699085284668953351408373106967523585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G003082P01LogY ^ 2) * q11EdgeS003G003082P01LogH3)) = q11EdgeS003G003082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P01LogY ^ 2) 2 3 q11EdgeS003G003082P01LogH3 q11EdgeS003G003082P01LogH2 q11EdgeS003G003082P01LogH3_exact hBridge32
theorem q11EdgeS003G003082P01LogH1_exact : hsum (q11EdgeS003G003082P01LogY ^ 2) 1 5 = q11EdgeS003G003082P01LogH1 := by
  have hBridge1 : q11EdgeS003G003082P01LogY = N3.frac (2772243777) (277650150721) := rfl
  have hInt2 : (277650150721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (277650150721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77089606195394016819841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2772243777 : Int) * (2772243777 : Int) * (77089606195394016819841 : Int) = (7685335559115225729 : Int) * 277650150721 * 277650150721 := rfl
  have hBridge6 : (q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogY) = N3.frac (7685335559115225729) (77089606195394016819841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P01LogY ^ 2) = (q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogY) := pow_two q11EdgeS003G003082P01LogY
  have hBridge8 : (q11EdgeS003G003082P01LogY ^ 2) = N3.frac (7685335559115225729) (77089606195394016819841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P01LogH1 = N3.frac (13597842823856852222436074522681997751414439269997444565192883786783914516492854509680585955489) (40791088333067228792214931318853443192792754699666792232059497901228729796394623711686590349955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P01LogH2 = N3.frac (35278420608218353204913556799006250737213251691129557525823420488528992) (176379542138174058218900147071790060699085284668953351408373106967523585) := rfl
  have hInt19 : (77089606195394016819841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (176379542138174058218900147071790060699085284668953351408373106967523585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13597029444355742930738310439617814397597584899888930744019832633742909932131541237228863449985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7685335559115225729 : Int) * (35278420608218353204913556799006250737213251691129557525823420488528992 : Int) * (13597029444355742930738310439617814397597584899888930744019832633742909932131541237228863449985 : Int) = (271126500369763899254694354727784605618123369504607057683717680334861453771090817240835168 : Int) * 77089606195394016819841 * 176379542138174058218900147071790060699085284668953351408373106967523585 := rfl
  have hBridge23 : ((q11EdgeS003G003082P01LogY ^ 2) * q11EdgeS003G003082P01LogH2) = N3.frac (271126500369763899254694354727784605618123369504607057683717680334861453771090817240835168) (13597029444355742930738310439617814397597584899888930744019832633742909932131541237228863449985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13597029444355742930738310439617814397597584899888930744019832633742909932131541237228863449985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40791088333067228792214931318853443192792754699666792232059497901228729796394623711686590349955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13597029444355742930738310439617814397597584899888930744019832633742909932131541237228863449985 + (271126500369763899254694354727784605618123369504607057683717680334861453771090817240835168 : Int) * 3) * (40791088333067228792214931318853443192792754699666792232059497901228729796394623711686590349955 : Int) = (13597842823856852222436074522681997751414439269997444565192883786783914516492854509680585955489 : Int) * 3 * 13597029444355742930738310439617814397597584899888930744019832633742909932131541237228863449985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G003082P01LogY ^ 2) * q11EdgeS003G003082P01LogH2)) = N3.frac (13597842823856852222436074522681997751414439269997444565192883786783914516492854509680585955489) (40791088333067228792214931318853443192792754699666792232059497901228729796394623711686590349955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40791088333067228792214931318853443192792754699666792232059497901228729796394623711686590349955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40791088333067228792214931318853443192792754699666792232059497901228729796394623711686590349955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13597842823856852222436074522681997751414439269997444565192883786783914516492854509680585955489 : Int) * 40791088333067228792214931318853443192792754699666792232059497901228729796394623711686590349955 = (13597842823856852222436074522681997751414439269997444565192883786783914516492854509680585955489 : Int) * 40791088333067228792214931318853443192792754699666792232059497901228729796394623711686590349955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G003082P01LogY ^ 2) * q11EdgeS003G003082P01LogH2)) = q11EdgeS003G003082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P01LogY ^ 2) 1 4 q11EdgeS003G003082P01LogH2 q11EdgeS003G003082P01LogH1 q11EdgeS003G003082P01LogH2_exact hBridge32
theorem q11EdgeS003G003082P01LogH0_exact : hsum (q11EdgeS003G003082P01LogY ^ 2) 0 6 = q11EdgeS003G003082P01LogH0 := by
  have hBridge1 : q11EdgeS003G003082P01LogY = N3.frac (2772243777) (277650150721) := rfl
  have hInt2 : (277650150721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (277650150721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77089606195394016819841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2772243777 : Int) * (2772243777 : Int) * (77089606195394016819841 : Int) = (7685335559115225729 : Int) * 277650150721 * 277650150721 := rfl
  have hBridge6 : (q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogY) = N3.frac (7685335559115225729) (77089606195394016819841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P01LogY ^ 2) = (q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogY) := pow_two q11EdgeS003G003082P01LogY
  have hBridge8 : (q11EdgeS003G003082P01LogY ^ 2) = N3.frac (7685335559115225729) (77089606195394016819841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P01LogH0 = N3.frac (1048224479954221828605308702308289903548406221830873167332867494466540012834536064691232018897108877484468669253011212) (1048189645292561346318221001486449064423002595899908553848833487850927184024355143596615919467555595989132929459152385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P01LogH1 = N3.frac (13597842823856852222436074522681997751414439269997444565192883786783914516492854509680585955489) (40791088333067228792214931318853443192792754699666792232059497901228729796394623711686590349955) := rfl
  have hInt19 : (77089606195394016819841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40791088333067228792214931318853443192792754699666792232059497901228729796394623711686590349955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1048189645292561346318221001486449064423002595899908553848833487850927184024355143596615919467555595989132929459152385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7685335559115225729 : Int) * (13597842823856852222436074522681997751414439269997444565192883786783914516492854509680585955489 : Int) * (1048189645292561346318221001486449064423002595899908553848833487850927184024355143596615919467555595989132929459152385 : Int) = (34834661660482287087700821840839125403625930964613484034006615612828810180921094616099429553281495335739793858827 : Int) * 77089606195394016819841 * 40791088333067228792214931318853443192792754699666792232059497901228729796394623711686590349955 := rfl
  have hBridge23 : ((q11EdgeS003G003082P01LogY ^ 2) * q11EdgeS003G003082P01LogH1) = N3.frac (34834661660482287087700821840839125403625930964613484034006615612828810180921094616099429553281495335739793858827) (1048189645292561346318221001486449064423002595899908553848833487850927184024355143596615919467555595989132929459152385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1048189645292561346318221001486449064423002595899908553848833487850927184024355143596615919467555595989132929459152385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1048189645292561346318221001486449064423002595899908553848833487850927184024355143596615919467555595989132929459152385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1048189645292561346318221001486449064423002595899908553848833487850927184024355143596615919467555595989132929459152385 + (34834661660482287087700821840839125403625930964613484034006615612828810180921094616099429553281495335739793858827 : Int) * 1) * (1048189645292561346318221001486449064423002595899908553848833487850927184024355143596615919467555595989132929459152385 : Int) = (1048224479954221828605308702308289903548406221830873167332867494466540012834536064691232018897108877484468669253011212 : Int) * 1 * 1048189645292561346318221001486449064423002595899908553848833487850927184024355143596615919467555595989132929459152385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G003082P01LogY ^ 2) * q11EdgeS003G003082P01LogH1)) = N3.frac (1048224479954221828605308702308289903548406221830873167332867494466540012834536064691232018897108877484468669253011212) (1048189645292561346318221001486449064423002595899908553848833487850927184024355143596615919467555595989132929459152385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1048189645292561346318221001486449064423002595899908553848833487850927184024355143596615919467555595989132929459152385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1048189645292561346318221001486449064423002595899908553848833487850927184024355143596615919467555595989132929459152385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1048224479954221828605308702308289903548406221830873167332867494466540012834536064691232018897108877484468669253011212 : Int) * 1048189645292561346318221001486449064423002595899908553848833487850927184024355143596615919467555595989132929459152385 = (1048224479954221828605308702308289903548406221830873167332867494466540012834536064691232018897108877484468669253011212 : Int) * 1048189645292561346318221001486449064423002595899908553848833487850927184024355143596615919467555595989132929459152385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G003082P01LogY ^ 2) * q11EdgeS003G003082P01LogH1)) = q11EdgeS003G003082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P01LogY ^ 2) 0 5 q11EdgeS003G003082P01LogH1 q11EdgeS003G003082P01LogH0 q11EdgeS003G003082P01LogH1_exact hBridge32
theorem q11EdgeS003G003082P01LogP0_exact : (q11EdgeS003G003082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G003082P01LogP0 := by
  have hBridge1 : q11EdgeS003G003082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G003082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G003082P01LogP1_exact : (q11EdgeS003G003082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G003082P01LogP1 := by
  have hBridge1 : q11EdgeS003G003082P01LogP1 = N3.frac (7685335559115225729) (77089606195394016819841) := rfl
  have hBridge2 : q11EdgeS003G003082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G003082P01LogY = N3.frac (2772243777) (277650150721) := rfl
  have hInt4 : (277650150721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (277650150721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77089606195394016819841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2772243777 : Int) * (2772243777 : Int) * (77089606195394016819841 : Int) = (7685335559115225729 : Int) * 277650150721 * 277650150721 := rfl
  have hBridge8 : (q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogY) = N3.frac (7685335559115225729) (77089606195394016819841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P01LogY ^ 2) = (q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogY) := pow_two q11EdgeS003G003082P01LogY
  have hBridge10 : (q11EdgeS003G003082P01LogY ^ 2) = N3.frac (7685335559115225729) (77089606195394016819841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77089606195394016819841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (77089606195394016819841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7685335559115225729 : Int) * (77089606195394016819841 : Int) = (7685335559115225729 : Int) * 1 * 77089606195394016819841 := rfl
  have hBridge15 : (q11EdgeS003G003082P01LogP0 * (q11EdgeS003G003082P01LogY ^ 2)) = N3.frac (7685335559115225729) (77089606195394016819841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (77089606195394016819841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (77089606195394016819841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7685335559115225729 : Int) * 77089606195394016819841 = (7685335559115225729 : Int) * 77089606195394016819841 := rfl
  have hBridge19 : (q11EdgeS003G003082P01LogP0 * (q11EdgeS003G003082P01LogY ^ 2)) = q11EdgeS003G003082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P01LogY ^ 2) 0 q11EdgeS003G003082P01LogP0 q11EdgeS003G003082P01LogP1 q11EdgeS003G003082P01LogP0_exact hBridge19
theorem q11EdgeS003G003082P01LogP2_exact : (q11EdgeS003G003082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G003082P01LogP2 := by
  have hBridge1 : q11EdgeS003G003082P01LogP2 = N3.frac (59064382656200939265804071990623581441) (5942807383360931580976653154284307615051265281) := rfl
  have hBridge2 : q11EdgeS003G003082P01LogP1 = N3.frac (7685335559115225729) (77089606195394016819841) := rfl
  have hBridge3 : q11EdgeS003G003082P01LogY = N3.frac (2772243777) (277650150721) := rfl
  have hInt4 : (277650150721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (277650150721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77089606195394016819841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2772243777 : Int) * (2772243777 : Int) * (77089606195394016819841 : Int) = (7685335559115225729 : Int) * 277650150721 * 277650150721 := rfl
  have hBridge8 : (q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogY) = N3.frac (7685335559115225729) (77089606195394016819841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P01LogY ^ 2) = (q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogY) := pow_two q11EdgeS003G003082P01LogY
  have hBridge10 : (q11EdgeS003G003082P01LogY ^ 2) = N3.frac (7685335559115225729) (77089606195394016819841) := hBridge9.trans hBridge8
  have hInt11 : (77089606195394016819841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77089606195394016819841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5942807383360931580976653154284307615051265281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7685335559115225729 : Int) * (7685335559115225729 : Int) * (5942807383360931580976653154284307615051265281 : Int) = (59064382656200939265804071990623581441 : Int) * 77089606195394016819841 * 77089606195394016819841 := rfl
  have hBridge15 : (q11EdgeS003G003082P01LogP1 * (q11EdgeS003G003082P01LogY ^ 2)) = N3.frac (59064382656200939265804071990623581441) (5942807383360931580976653154284307615051265281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5942807383360931580976653154284307615051265281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5942807383360931580976653154284307615051265281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59064382656200939265804071990623581441 : Int) * 5942807383360931580976653154284307615051265281 = (59064382656200939265804071990623581441 : Int) * 5942807383360931580976653154284307615051265281 := rfl
  have hBridge19 : (q11EdgeS003G003082P01LogP1 * (q11EdgeS003G003082P01LogY ^ 2)) = q11EdgeS003G003082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P01LogY ^ 2) 1 q11EdgeS003G003082P01LogP1 q11EdgeS003G003082P01LogP2 q11EdgeS003G003082P01LogP1_exact hBridge19
theorem q11EdgeS003G003082P01LogP3_exact : (q11EdgeS003G003082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G003082P01LogP3 := by
  have hBridge1 : q11EdgeS003G003082P01LogP3 = N3.frac (453929600304889686938179096793922323998737843855130095489) (458128680878374177191948433952701456361260479659619094567202875240321) := rfl
  have hBridge2 : q11EdgeS003G003082P01LogP2 = N3.frac (59064382656200939265804071990623581441) (5942807383360931580976653154284307615051265281) := rfl
  have hBridge3 : q11EdgeS003G003082P01LogY = N3.frac (2772243777) (277650150721) := rfl
  have hInt4 : (277650150721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (277650150721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77089606195394016819841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2772243777 : Int) * (2772243777 : Int) * (77089606195394016819841 : Int) = (7685335559115225729 : Int) * 277650150721 * 277650150721 := rfl
  have hBridge8 : (q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogY) = N3.frac (7685335559115225729) (77089606195394016819841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P01LogY ^ 2) = (q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogY) := pow_two q11EdgeS003G003082P01LogY
  have hBridge10 : (q11EdgeS003G003082P01LogY ^ 2) = N3.frac (7685335559115225729) (77089606195394016819841) := hBridge9.trans hBridge8
  have hInt11 : (5942807383360931580976653154284307615051265281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77089606195394016819841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (458128680878374177191948433952701456361260479659619094567202875240321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59064382656200939265804071990623581441 : Int) * (7685335559115225729 : Int) * (458128680878374177191948433952701456361260479659619094567202875240321 : Int) = (453929600304889686938179096793922323998737843855130095489 : Int) * 5942807383360931580976653154284307615051265281 * 77089606195394016819841 := rfl
  have hBridge15 : (q11EdgeS003G003082P01LogP2 * (q11EdgeS003G003082P01LogY ^ 2)) = N3.frac (453929600304889686938179096793922323998737843855130095489) (458128680878374177191948433952701456361260479659619094567202875240321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (458128680878374177191948433952701456361260479659619094567202875240321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (458128680878374177191948433952701456361260479659619094567202875240321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (453929600304889686938179096793922323998737843855130095489 : Int) * 458128680878374177191948433952701456361260479659619094567202875240321 = (453929600304889686938179096793922323998737843855130095489 : Int) * 458128680878374177191948433952701456361260479659619094567202875240321 := rfl
  have hBridge19 : (q11EdgeS003G003082P01LogP2 * (q11EdgeS003G003082P01LogY ^ 2)) = q11EdgeS003G003082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P01LogY ^ 2) 2 q11EdgeS003G003082P01LogP2 q11EdgeS003G003082P01LogP3 q11EdgeS003G003082P01LogP2_exact hBridge19
theorem q11EdgeS003G003082P01LogP4_exact : (q11EdgeS003G003082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G003082P01LogP4 := by
  have hBridge1 : q11EdgeS003G003082P01LogP4 = N3.frac (3488601298558130321708175183742867596072060285050949730570772728993559636481) (35316959595729202417502105037968349084669051688023196737713850996734830992549457759036008961) := rfl
  have hBridge2 : q11EdgeS003G003082P01LogP3 = N3.frac (453929600304889686938179096793922323998737843855130095489) (458128680878374177191948433952701456361260479659619094567202875240321) := rfl
  have hBridge3 : q11EdgeS003G003082P01LogY = N3.frac (2772243777) (277650150721) := rfl
  have hInt4 : (277650150721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (277650150721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77089606195394016819841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2772243777 : Int) * (2772243777 : Int) * (77089606195394016819841 : Int) = (7685335559115225729 : Int) * 277650150721 * 277650150721 := rfl
  have hBridge8 : (q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogY) = N3.frac (7685335559115225729) (77089606195394016819841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P01LogY ^ 2) = (q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogY) := pow_two q11EdgeS003G003082P01LogY
  have hBridge10 : (q11EdgeS003G003082P01LogY ^ 2) = N3.frac (7685335559115225729) (77089606195394016819841) := hBridge9.trans hBridge8
  have hInt11 : (458128680878374177191948433952701456361260479659619094567202875240321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77089606195394016819841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35316959595729202417502105037968349084669051688023196737713850996734830992549457759036008961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (453929600304889686938179096793922323998737843855130095489 : Int) * (7685335559115225729 : Int) * (35316959595729202417502105037968349084669051688023196737713850996734830992549457759036008961 : Int) = (3488601298558130321708175183742867596072060285050949730570772728993559636481 : Int) * 458128680878374177191948433952701456361260479659619094567202875240321 * 77089606195394016819841 := rfl
  have hBridge15 : (q11EdgeS003G003082P01LogP3 * (q11EdgeS003G003082P01LogY ^ 2)) = N3.frac (3488601298558130321708175183742867596072060285050949730570772728993559636481) (35316959595729202417502105037968349084669051688023196737713850996734830992549457759036008961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35316959595729202417502105037968349084669051688023196737713850996734830992549457759036008961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (35316959595729202417502105037968349084669051688023196737713850996734830992549457759036008961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3488601298558130321708175183742867596072060285050949730570772728993559636481 : Int) * 35316959595729202417502105037968349084669051688023196737713850996734830992549457759036008961 = (3488601298558130321708175183742867596072060285050949730570772728993559636481 : Int) * 35316959595729202417502105037968349084669051688023196737713850996734830992549457759036008961 := rfl
  have hBridge19 : (q11EdgeS003G003082P01LogP3 * (q11EdgeS003G003082P01LogY ^ 2)) = q11EdgeS003G003082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P01LogY ^ 2) 3 q11EdgeS003G003082P01LogP3 q11EdgeS003G003082P01LogP4 q11EdgeS003G003082P01LogP3_exact hBridge19
theorem q11EdgeS003G003082P01LogP5_exact : (q11EdgeS003G003082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G003082P01LogP5 := by
  have hBridge1 : q11EdgeS003G003082P01LogP5 = N3.frac (26811071611384351017796655575816248059527934502401620773953972505089045030026145273297498219649) (2722570507253406094333041562302465102397409339999762477529437630781629049413909463887314076539105444127617998595201) := rfl
  have hBridge2 : q11EdgeS003G003082P01LogP4 = N3.frac (3488601298558130321708175183742867596072060285050949730570772728993559636481) (35316959595729202417502105037968349084669051688023196737713850996734830992549457759036008961) := rfl
  have hBridge3 : q11EdgeS003G003082P01LogY = N3.frac (2772243777) (277650150721) := rfl
  have hInt4 : (277650150721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (277650150721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77089606195394016819841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2772243777 : Int) * (2772243777 : Int) * (77089606195394016819841 : Int) = (7685335559115225729 : Int) * 277650150721 * 277650150721 := rfl
  have hBridge8 : (q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogY) = N3.frac (7685335559115225729) (77089606195394016819841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P01LogY ^ 2) = (q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogY) := pow_two q11EdgeS003G003082P01LogY
  have hBridge10 : (q11EdgeS003G003082P01LogY ^ 2) = N3.frac (7685335559115225729) (77089606195394016819841) := hBridge9.trans hBridge8
  have hInt11 : (35316959595729202417502105037968349084669051688023196737713850996734830992549457759036008961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77089606195394016819841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2722570507253406094333041562302465102397409339999762477529437630781629049413909463887314076539105444127617998595201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3488601298558130321708175183742867596072060285050949730570772728993559636481 : Int) * (7685335559115225729 : Int) * (2722570507253406094333041562302465102397409339999762477529437630781629049413909463887314076539105444127617998595201 : Int) = (26811071611384351017796655575816248059527934502401620773953972505089045030026145273297498219649 : Int) * 35316959595729202417502105037968349084669051688023196737713850996734830992549457759036008961 * 77089606195394016819841 := rfl
  have hBridge15 : (q11EdgeS003G003082P01LogP4 * (q11EdgeS003G003082P01LogY ^ 2)) = N3.frac (26811071611384351017796655575816248059527934502401620773953972505089045030026145273297498219649) (2722570507253406094333041562302465102397409339999762477529437630781629049413909463887314076539105444127617998595201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2722570507253406094333041562302465102397409339999762477529437630781629049413909463887314076539105444127617998595201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2722570507253406094333041562302465102397409339999762477529437630781629049413909463887314076539105444127617998595201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26811071611384351017796655575816248059527934502401620773953972505089045030026145273297498219649 : Int) * 2722570507253406094333041562302465102397409339999762477529437630781629049413909463887314076539105444127617998595201 = (26811071611384351017796655575816248059527934502401620773953972505089045030026145273297498219649 : Int) * 2722570507253406094333041562302465102397409339999762477529437630781629049413909463887314076539105444127617998595201 := rfl
  have hBridge19 : (q11EdgeS003G003082P01LogP4 * (q11EdgeS003G003082P01LogY ^ 2)) = q11EdgeS003G003082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P01LogY ^ 2) 4 q11EdgeS003G003082P01LogP4 q11EdgeS003G003082P01LogP5 q11EdgeS003G003082P01LogP4_exact hBridge19
theorem q11EdgeS003G003082P01LogP6_exact : (q11EdgeS003G003082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G003082P01LogP6 := by
  have hBridge1 : q11EdgeS003G003082P01LogP6 = N3.frac (206052082032956907364903445473313743274340125737834088682205044927129536924956998392071625731383260665026258149121) (209881888243359205457608080507269025709853931978198060439385700603861101697632207135632028468551699931399738829668242259235149303504183041) := rfl
  have hBridge2 : q11EdgeS003G003082P01LogP5 = N3.frac (26811071611384351017796655575816248059527934502401620773953972505089045030026145273297498219649) (2722570507253406094333041562302465102397409339999762477529437630781629049413909463887314076539105444127617998595201) := rfl
  have hBridge3 : q11EdgeS003G003082P01LogY = N3.frac (2772243777) (277650150721) := rfl
  have hInt4 : (277650150721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (277650150721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77089606195394016819841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2772243777 : Int) * (2772243777 : Int) * (77089606195394016819841 : Int) = (7685335559115225729 : Int) * 277650150721 * 277650150721 := rfl
  have hBridge8 : (q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogY) = N3.frac (7685335559115225729) (77089606195394016819841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P01LogY ^ 2) = (q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogY) := pow_two q11EdgeS003G003082P01LogY
  have hBridge10 : (q11EdgeS003G003082P01LogY ^ 2) = N3.frac (7685335559115225729) (77089606195394016819841) := hBridge9.trans hBridge8
  have hInt11 : (2722570507253406094333041562302465102397409339999762477529437630781629049413909463887314076539105444127617998595201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77089606195394016819841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (209881888243359205457608080507269025709853931978198060439385700603861101697632207135632028468551699931399738829668242259235149303504183041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26811071611384351017796655575816248059527934502401620773953972505089045030026145273297498219649 : Int) * (7685335559115225729 : Int) * (209881888243359205457608080507269025709853931978198060439385700603861101697632207135632028468551699931399738829668242259235149303504183041 : Int) = (206052082032956907364903445473313743274340125737834088682205044927129536924956998392071625731383260665026258149121 : Int) * 2722570507253406094333041562302465102397409339999762477529437630781629049413909463887314076539105444127617998595201 * 77089606195394016819841 := rfl
  have hBridge15 : (q11EdgeS003G003082P01LogP5 * (q11EdgeS003G003082P01LogY ^ 2)) = N3.frac (206052082032956907364903445473313743274340125737834088682205044927129536924956998392071625731383260665026258149121) (209881888243359205457608080507269025709853931978198060439385700603861101697632207135632028468551699931399738829668242259235149303504183041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (209881888243359205457608080507269025709853931978198060439385700603861101697632207135632028468551699931399738829668242259235149303504183041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (209881888243359205457608080507269025709853931978198060439385700603861101697632207135632028468551699931399738829668242259235149303504183041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (206052082032956907364903445473313743274340125737834088682205044927129536924956998392071625731383260665026258149121 : Int) * 209881888243359205457608080507269025709853931978198060439385700603861101697632207135632028468551699931399738829668242259235149303504183041 = (206052082032956907364903445473313743274340125737834088682205044927129536924956998392071625731383260665026258149121 : Int) * 209881888243359205457608080507269025709853931978198060439385700603861101697632207135632028468551699931399738829668242259235149303504183041 := rfl
  have hBridge19 : (q11EdgeS003G003082P01LogP5 * (q11EdgeS003G003082P01LogY ^ 2)) = q11EdgeS003G003082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P01LogY ^ 2) 5 q11EdgeS003G003082P01LogP5 q11EdgeS003G003082P01LogP6 q11EdgeS003G003082P01LogP5_exact hBridge19
def q11EdgeS003G003082P01LogPositive : QI := ⟨((1546204010065 : Rat) / 1099511627776), ((1546204010067 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G003082P01LogPositive_exact : logPos q11EdgeS003G003082P01LogArgument q11EdgeS003G003082P01LogK = q11EdgeS003G003082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G003082P01LogArgument q11EdgeS003G003082P01LogK q11EdgeS003G003082P01LogDown q11EdgeS003G003082P01LogUp q11EdgeS003G003082P01LogY q11EdgeS003G003082P01LogH0 q11EdgeS003G003082P01LogP6 q11EdgeS003G003082P01LogPositive
    q11EdgeS003G003082P01LogDown_exact q11EdgeS003G003082P01LogUp_exact q11EdgeS003G003082P01LogY_exact q11EdgeS003G003082P01LogH0_exact q11EdgeS003G003082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P01LogDown = N3.frac (140211197249) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G003082P01LogUp = N3.frac (1121689577993) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G003082P01LogY = N3.frac (2772243777) (277650150721) := rfl
  have hBridge7 : q11EdgeS003G003082P01LogH0 = N3.frac (1048224479954221828605308702308289903548406221830873167332867494466540012834536064691232018897108877484468669253011212) (1048189645292561346318221001486449064423002595899908553848833487850927184024355143596615919467555595989132929459152385) := rfl
  have hBridge8 : q11EdgeS003G003082P01LogP6 = N3.frac (206052082032956907364903445473313743274340125737834088682205044927129536924956998392071625731383260665026258149121) (209881888243359205457608080507269025709853931978198060439385700603861101697632207135632028468551699931399738829668242259235149303504183041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (140211197249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140211197248 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G003082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (277650150721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 277650150720 rfl
  have hInt15 : (0 : Int) * 277650150721 ≤ (2772243777 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2772243777 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G003082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (277650150721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1048189645292561346318221001486449064423002595899908553848833487850927184024355143596615919467555595989132929459152385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (291030012999671185945392739491300147776136109650983866606245762551842055023958308954432008065714809295829740942437920708156619585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2772243777 : Int) * (1048224479954221828605308702308289903548406221830873167332867494466540012834536064691232018897108877484468669253011212 : Int) * (291030012999671185945392739491300147776136109650983866606245762551842055023958308954432008065714809295829740942437920708156619585 : Int) = (2905933791452152709228627639138102220623999366738719684614821599100447485302042736022337390850656488897773682488131570978227724 : Int) * 277650150721 * 1048189645292561346318221001486449064423002595899908553848833487850927184024355143596615919467555595989132929459152385 := rfl
  have hBridge21 : (q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogH0) = N3.frac (2905933791452152709228627639138102220623999366738719684614821599100447485302042736022337390850656488897773682488131570978227724) (291030012999671185945392739491300147776136109650983866606245762551842055023958308954432008065714809295829740942437920708156619585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (291030012999671185945392739491300147776136109650983866606245762551842055023958308954432008065714809295829740942437920708156619585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (291030012999671185945392739491300147776136109650983866606245762551842055023958308954432008065714809295829740942437920708156619585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (2905933791452152709228627639138102220623999366738719684614821599100447485302042736022337390850656488897773682488131570978227724 : Int) * (291030012999671185945392739491300147776136109650983866606245762551842055023958308954432008065714809295829740942437920708156619585 : Int) = (5811867582904305418457255278276204441247998733477439369229643198200894970604085472044674781701312977795547364976263141956455448 : Int) * 1 * 291030012999671185945392739491300147776136109650983866606245762551842055023958308954432008065714809295829740942437920708156619585 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogH0)) = N3.frac (5811867582904305418457255278276204441247998733477439369229643198200894970604085472044674781701312977795547364976263141956455448) (291030012999671185945392739491300147776136109650983866606245762551842055023958308954432008065714809295829740942437920708156619585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (277650150721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (209881888243359205457608080507269025709853931978198060439385700603861101697632207135632028468551699931399738829668242259235149303504183041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (58273737904376761322647689328990747124435768228641173166985307257314215600896691280032124393888342294533902846557423609703780758298874594787622122561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2772243777 : Int) * (206052082032956907364903445473313743274340125737834088682205044927129536924956998392071625731383260665026258149121 : Int) * (58273737904376761322647689328990747124435768228641173166985307257314215600896691280032124393888342294533902846557423609703780758298874594787622122561 : Int) = (571226602153758295351519044919252844360865017358108085807709066437240277213103754785019570572100317980587925695496230270017 : Int) * 277650150721 * 209881888243359205457608080507269025709853931978198060439385700603861101697632207135632028468551699931399738829668242259235149303504183041 := rfl
  have hBridge31 : (q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogP6) = N3.frac (571226602153758295351519044919252844360865017358108085807709066437240277213103754785019570572100317980587925695496230270017) (58273737904376761322647689328990747124435768228641173166985307257314215600896691280032124393888342294533902846557423609703780758298874594787622122561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (277650150721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (277650150721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (77089606195394016819841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (2772243777 : Int) * (2772243777 : Int) * (77089606195394016819841 : Int) = (7685335559115225729 : Int) * 277650150721 * 277650150721 := rfl
  have hBridge36 : (q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogY) = N3.frac (7685335559115225729) (77089606195394016819841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G003082P01LogY ^ 2) = (q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogY) := pow_two q11EdgeS003G003082P01LogY
  have hBridge38 : (q11EdgeS003G003082P01LogY ^ 2) = N3.frac (7685335559115225729) (77089606195394016819841) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (77089606195394016819841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (77089606195394016819841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 77089606195394016819841 - (7685335559115225729 : Int) * 1) * (77089606195394016819841 : Int) = (77081920859834901594112 : Int) * 1 * 77089606195394016819841 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G003082P01LogY ^ 2)) = N3.frac (77081920859834901594112) (77089606195394016819841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (58273737904376761322647689328990747124435768228641173166985307257314215600896691280032124393888342294533902846557423609703780758298874594787622122561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (77089606195394016819841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (58267928389291888233385189083686347734748897876007900589319327902088164469077547232526088035106913477680540638954094040138252467165657249681770545152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (77081920859834901594112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (571226602153758295351519044919252844360865017358108085807709066437240277213103754785019570572100317980587925695496230270017 : Int) * 77089606195394016819841 * (58267928389291888233385189083686347734748897876007900589319327902088164469077547232526088035106913477680540638954094040138252467165657249681770545152 : Int) = (571226602153758295351519044919252844360865017358108085807709066437240277213103754785019570572100317980587925695496230270017 : Int) * 58273737904376761322647689328990747124435768228641173166985307257314215600896691280032124393888342294533902846557423609703780758298874594787622122561 * (77081920859834901594112 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogP6) / ((1 : Rat) - (q11EdgeS003G003082P01LogY ^ 2))) = N3.frac (571226602153758295351519044919252844360865017358108085807709066437240277213103754785019570572100317980587925695496230270017) (58267928389291888233385189083686347734748897876007900589319327902088164469077547232526088035106913477680540638954094040138252467165657249681770545152) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (58267928389291888233385189083686347734748897876007900589319327902088164469077547232526088035106913477680540638954094040138252467165657249681770545152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (29133964194645944116692594541843173867374448938003950294659663951044082234538773616263044017553456738840270319477047020069126233582828624840885272576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (571226602153758295351519044919252844360865017358108085807709066437240277213103754785019570572100317980587925695496230270017 : Int) * (29133964194645944116692594541843173867374448938003950294659663951044082234538773616263044017553456738840270319477047020069126233582828624840885272576 : Int) = (571226602153758295351519044919252844360865017358108085807709066437240277213103754785019570572100317980587925695496230270017 : Int) * 1 * 58267928389291888233385189083686347734748897876007900589319327902088164469077547232526088035106913477680540638954094040138252467165657249681770545152 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogP6) / ((1 : Rat) - (q11EdgeS003G003082P01LogY ^ 2)))) = N3.frac (571226602153758295351519044919252844360865017358108085807709066437240277213103754785019570572100317980587925695496230270017) (29133964194645944116692594541843173867374448938003950294659663951044082234538773616263044017553456738840270319477047020069126233582828624840885272576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G003082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G003082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G003082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G003082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1121689577993 : Int) * 137438953472 - (140211197249 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS003G003082P01LogUp - q11EdgeS003G003082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1121689577992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (140211197249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1121689577992 : Int) = (1 : Int) * 1099511627776 * (140211197249 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G003082P01LogUp - q11EdgeS003G003082P01LogDown) / q11EdgeS003G003082P01LogDown) = N3.frac (1) (1121689577992) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (291030012999671185945392739491300147776136109650983866606245762551842055023958308954432008065714809295829740942437920708156619585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (29133964194645944116692594541843173867374448938003950294659663951044082234538773616263044017553456738840270319477047020069126233582828624840885272576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (11216576214938688484926648898609621938939162841131520863443970621151971660297427842261271946758080844453504072998663102726613599929389020563740829941760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((5811867582904305418457255278276204441247998733477439369229643198200894970604085472044674781701312977795547364976263141956455448 : Int) * 29133964194645944116692594541843173867374448938003950294659663951044082234538773616263044017553456738840270319477047020069126233582828624840885272576 - (571226602153758295351519044919252844360865017358108085807709066437240277213103754785019570572100317980587925695496230270017 : Int) * 291030012999671185945392739491300147776136109650983866606245762551842055023958308954432008065714809295829740942437920708156619585) * (11216576214938688484926648898609621938939162841131520863443970621151971660297427842261271946758080844453504072998663102726613599929389020563740829941760 : Int) = (223994958536634814572810625151290417974430031073905197942775075042511664215716040511810278050355126614128926808610949779617809694226419351963499604543 : Int) * 291030012999671185945392739491300147776136109650983866606245762551842055023958308954432008065714809295829740942437920708156619585 * 29133964194645944116692594541843173867374448938003950294659663951044082234538773616263044017553456738840270319477047020069126233582828624840885272576 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogP6) / ((1 : Rat) - (q11EdgeS003G003082P01LogY ^ 2))))) = N3.frac (223994958536634814572810625151290417974430031073905197942775075042511664215716040511810278050355126614128926808610949779617809694226419351963499604543) (11216576214938688484926648898609621938939162841131520863443970621151971660297427842261271946758080844453504072998663102726613599929389020563740829941760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G003082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (11216576214938688484926648898609621938939162841131520863443970621151971660297427842261271946758080844453504072998663102726613599929389020563740829941760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1069696065420025681011834039555513566869655880082275472969433843722531477002852234102370447803314289517736823367945013306294784539164449745534976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((223994958536634814572810625151290417974430031073905197942775075042511664215716040511810278050355126614128926808610949779617809694226419351963499604543 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 11216576214938688484926648898609621938939162841131520863443970621151971660297427842261271946758080844453504072998663102726613599929389020563740829941760) * (1069696065420025681011834039555513566869655880082275472969433843722531477002852234102370447803314289517736823367945013306294784539164449745534976000000000000000000000 : Int) = (1504275447500002373272894120192229830724699964164874136427894425553992933957469281516580402282308584601490970843212305973037261709482634921219387206762016874224697359 : Int) * 11216576214938688484926648898609621938939162841131520863443970621151971660297427842261271946758080844453504072998663102726613599929389020563740829941760 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogP6) / ((1 : Rat) - (q11EdgeS003G003082P01LogY ^ 2))))) + ((q11EdgeS003G003082P01LogK : Rat) * L2.lo)) = N3.frac (1504275447500002373272894120192229830724699964164874136427894425553992933957469281516580402282308584601490970843212305973037261709482634921219387206762016874224697359) (1069696065420025681011834039555513566869655880082275472969433843722531477002852234102370447803314289517736823367945013306294784539164449745534976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (291030012999671185945392739491300147776136109650983866606245762551842055023958308954432008065714809295829740942437920708156619585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (29133964194645944116692594541843173867374448938003950294659663951044082234538773616263044017553456738840270319477047020069126233582828624840885272576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (11216576214938688484926648898609621938939162841131520863443970621151971660297427842261271946758080844453504072998663102726613599929389020563740829941760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((5811867582904305418457255278276204441247998733477439369229643198200894970604085472044674781701312977795547364976263141956455448 : Int) * 29133964194645944116692594541843173867374448938003950294659663951044082234538773616263044017553456738840270319477047020069126233582828624840885272576 + (571226602153758295351519044919252844360865017358108085807709066437240277213103754785019570572100317980587925695496230270017 : Int) * 291030012999671185945392739491300147776136109650983866606245762551842055023958308954432008065714809295829740942437920708156619585) * (11216576214938688484926648898609621938939162841131520863443970621151971660297427842261271946758080844453504072998663102726613599929389020563740829941760 : Int) = (223994958536634814572811064995774076368317451743569785767465232908575029958942112447791434725368580704020111273680290296862654746929204884060807517633 : Int) * 291030012999671185945392739491300147776136109650983866606245762551842055023958308954432008065714809295829740942437920708156619585 * 29133964194645944116692594541843173867374448938003950294659663951044082234538773616263044017553456738840270319477047020069126233582828624840885272576 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogP6) / ((1 : Rat) - (q11EdgeS003G003082P01LogY ^ 2))))) = N3.frac (223994958536634814572811064995774076368317451743569785767465232908575029958942112447791434725368580704020111273680290296862654746929204884060807517633) (11216576214938688484926648898609621938939162841131520863443970621151971660297427842261271946758080844453504072998663102726613599929389020563740829941760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (11216576214938688484926648898609621938939162841131520863443970621151971660297427842261271946758080844453504072998663102726613599929389020563740829941760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1121689577992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (11216576214938688484926648898609621938939162841131520863443970621151971660297427842261271946758080844453504072998663102726613599929389020563740829941760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((223994958536634814572811064995774076368317451743569785767465232908575029958942112447791434725368580704020111273680290296862654746929204884060807517633 : Int) * 1121689577992 + (1 : Int) * 11216576214938688484926648898609621938939162841131520863443970621151971660297427842261271946758080844453504072998663102726613599929389020563740829941760) * (11216576214938688484926648898609621938939162841131520863443970621151971660297427842261271946758080844453504072998663102726613599929389020563740829941760 : Int) = (223994958546634529676715405814886049632245306233317559529030398358954646434932057494874102192782576135202937871988014509118039450543395616568712254913 : Int) * 11216576214938688484926648898609621938939162841131520863443970621151971660297427842261271946758080844453504072998663102726613599929389020563740829941760 * 1121689577992 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogP6) / ((1 : Rat) - (q11EdgeS003G003082P01LogY ^ 2))))) + ((q11EdgeS003G003082P01LogUp - q11EdgeS003G003082P01LogDown) / q11EdgeS003G003082P01LogDown)) = N3.frac (223994958546634529676715405814886049632245306233317559529030398358954646434932057494874102192782576135202937871988014509118039450543395616568712254913) (11216576214938688484926648898609621938939162841131520863443970621151971660297427842261271946758080844453504072998663102726613599929389020563740829941760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G003082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (11216576214938688484926648898609621938939162841131520863443970621151971660297427842261271946758080844453504072998663102726613599929389020563740829941760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1069696065420025681011834039555513566869655880082275472969433843722531477002852234102370447803314289517736823367945013306294784539164449745534976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((223994958546634529676715405814886049632245306233317559529030398358954646434932057494874102192782576135202937871988014509118039450543395616568712254913 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 11216576214938688484926648898609621938939162841131520863443970621151971660297427842261271946758080844453504072998663102726613599929389020563740829941760) * (1069696065420025681011834039555513566869655880082275472969433843722531477002852234102370447803314289517736823367945013306294784539164449745534976000000000000000000000 : Int) = (1504275447500956020421630876812014472813367697639284346604756536550115868675229745061937893533588635375645305384236821737121814274324315683515915055027548227329048561 : Int) * 11216576214938688484926648898609621938939162841131520863443970621151971660297427842261271946758080844453504072998663102726613599929389020563740829941760 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogP6) / ((1 : Rat) - (q11EdgeS003G003082P01LogY ^ 2))))) + ((q11EdgeS003G003082P01LogUp - q11EdgeS003G003082P01LogDown) / q11EdgeS003G003082P01LogDown)) + ((q11EdgeS003G003082P01LogK : Rat) * L2.hi)) = N3.frac (1504275447500956020421630876812014472813367697639284346604756536550115868675229745061937893533588635375645305384236821737121814274324315683515915055027548227329048561) (1069696065420025681011834039555513566869655880082275472969433843722531477002852234102370447803314289517736823367945013306294784539164449745534976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1069696065420025681011834039555513566869655880082275472969433843722531477002852234102370447803314289517736823367945013306294784539164449745534976000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1546204010065 : Int) * 1069696065420025681011834039555513566869655880082275472969433843722531477002852234102370447803314289517736823367945013306294784539164449745534976000000000000000000000 ≤ (1504275447500002373272894120192229830724699964164874136427894425553992933957469281516580402282308584601490970843212305973037261709482634921219387206762016874224697359 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1002152665362652070055103932846344378308531750663375556642524456981663462083175930967692492482874393555739268555987227443733096000121230602601607627576451175058243584 rfl
  have hInt114 : (1504275447500002373272894120192229830724699964164874136427894425553992933957469281516580402282308584601490970843212305973037261709482634921219387206762016874224697359 : Int) * 1099511627776 < ((1546204010065 : Int)+1) * 1069696065420025681011834039555513566869655880082275472969433843722531477002852234102370447803314289517736823367945013306294784539164449745534976000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67543400057373610956730106709169188561124129418899916326909386740868014919676303134677955320439895961997554811957785862561688539043219142933368372423548824941756415 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogP6) / ((1 : Rat) - (q11EdgeS003G003082P01LogY ^ 2))))) + ((q11EdgeS003G003082P01LogK : Rat) * L2.lo))) = N3.frac (1546204010065) 1099511627776 := root129_rdn_cert (1546204010065 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1069696065420025681011834039555513566869655880082275472969433843722531477002852234102370447803314289517736823367945013306294784539164449745534976000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1546204010067 : Int)-1) * 1069696065420025681011834039555513566869655880082275472969433843722531477002852234102370447803314289517736823367945013306294784539164449745534976000000000000000000000 < (1504275447500956020421630876812014472813367697639284346604756536550115868675229745061937893533588635375645305384236821737121814274324315683515915055027548227329048561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 981002728774118842185425242767450967096170103697040596919807389790122395092646910395929715005921425085929623678821003203150514145356643296415747952905472074460430335 rfl
  have hInt118 : (1504275447500956020421630876812014472813367697639284346604756536550115868675229745061937893533588635375645305384236821737121814274324315683515915055027548227329048561 : Int) * 1099511627776 ≤ (1546204010067 : Int) * 1069696065420025681011834039555513566869655880082275472969433843722531477002852234102370447803314289517736823367945013306294784539164449745534976000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88693336645906838826408796788062599773485776385234876049626453932409081910205323706440732797392864431807199689124010103144270393807806449119228047094527925539569664 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogP6) / ((1 : Rat) - (q11EdgeS003G003082P01LogY ^ 2))))) + ((q11EdgeS003G003082P01LogUp - q11EdgeS003G003082P01LogDown) / q11EdgeS003G003082P01LogDown)) + ((q11EdgeS003G003082P01LogK : Rat) * L2.hi))) = N3.frac (1546204010067) 1099511627776 := root129_rup_cert (1546204010067 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G003082P01LogPositive.lo = N3.frac (1546204010065) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G003082P01LogPositive.hi = N3.frac (1546204010067) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1546204010065 : Int) * 1099511627776 = (1546204010065 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogP6) / ((1 : Rat) - (q11EdgeS003G003082P01LogY ^ 2))))) + ((q11EdgeS003G003082P01LogK : Rat) * L2.lo))) = q11EdgeS003G003082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1546204010067 : Int) * 1099511627776 = (1546204010067 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G003082P01LogY * q11EdgeS003G003082P01LogP6) / ((1 : Rat) - (q11EdgeS003G003082P01LogY ^ 2))))) + ((q11EdgeS003G003082P01LogUp - q11EdgeS003G003082P01LogDown) / q11EdgeS003G003082P01LogDown)) + ((q11EdgeS003G003082P01LogK : Rat) * L2.hi))) = q11EdgeS003G003082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G003082P01LogValue : QI := ⟨((1546204010065 : Rat) / 1099511627776), ((1546204010067 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G003082P01LogValue_exact : logI q11EdgeS003G003082P01LogArgument = q11EdgeS003G003082P01LogValue := by
  refine q11LogI082_exact q11EdgeS003G003082P01LogArgument q11EdgeS003G003082P01LogK q11EdgeS003G003082P01LogPositive q11EdgeS003G003082P01LogValue q11EdgeS003G003082P01LogK_exact q11EdgeS003G003082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P01LogArgument = N3.frac (101432704145777911291655631924915291548209) (24856796352842689605820228368793506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24856796352842689605820228368793506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24856796352842689605820228368793506249999 rfl
  have hInt7 : (0 : Int) * 24856796352842689605820228368793506250000 < (101432704145777911291655631924915291548209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101432704145777911291655631924915291548208 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G003082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G003082P01LogPositive.lo = N3.frac (1546204010065) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G003082P01LogPositive.hi = N3.frac (1546204010067) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G003082P01LogValue.lo = N3.frac (1546204010065) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G003082P01LogValue.hi = N3.frac (1546204010067) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1546204010065 : Int) * 1099511627776 = (1546204010065 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G003082P01LogPositive.lo = q11EdgeS003G003082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1546204010067 : Int) * 1099511627776 = (1546204010067 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G003082P01LogPositive.hi = q11EdgeS003G003082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G003082P01AtanMagnitude : Rat := ((316665516873157559047 : Rat) / 33994919756250000000)
def q11EdgeS003G003082P01AtanReduced : Rat := ((33994919756250000000 : Rat) / 316665516873157559047)
def q11EdgeS003G003082P01AtanRatio : Rat := ((33994919756250000000 : Rat) / 316665516873157559047)
def q11EdgeS003G003082P01AtanDown : Rat := ((59017808327 : Rat) / 549755813888)
def q11EdgeS003G003082P01AtanUp : Rat := ((118035616655 : Rat) / 1099511627776)
def q11EdgeS003G003082P01AtanIndex : Nat := 0
theorem q11EdgeS003G003082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G003082P01AtanArgument = q11EdgeS003G003082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G003082P01AtanArgument = N3.frac (316665516873157559047) (33994919756250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (33994919756250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33994919756249999999 rfl
  have hInt5 : (0 : Int) * 33994919756250000000 ≤ (316665516873157559047 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 316665516873157559047 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G003082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G003082P01AtanMagnitude = N3.frac (316665516873157559047) (33994919756250000000) := rfl
  have hInt8 : (33994919756250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33994919756250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (316665516873157559047 : Int) * 33994919756250000000 = (316665516873157559047 : Int) * 33994919756250000000 := rfl
  have hBridge11 : q11EdgeS003G003082P01AtanArgument = q11EdgeS003G003082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G003082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G003082P01AtanMagnitude = q11EdgeS003G003082P01AtanReduced := by
  have hBridge1 : q11EdgeS003G003082P01AtanMagnitude = N3.frac (316665516873157559047) (33994919756250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (33994919756250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33994919756249999999 rfl
  have hInt5 : (1 : Int) * 33994919756250000000 < (316665516873157559047 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282670597116907559046 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G003082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (33994919756250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (316665516873157559047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (316665516873157559047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 33994919756250000000 * (316665516873157559047 : Int) = (33994919756250000000 : Int) * 1 * (316665516873157559047 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G003082P01AtanMagnitude) = N3.frac (33994919756250000000) (316665516873157559047) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G003082P01AtanReduced = N3.frac (33994919756250000000) (316665516873157559047) := rfl
  have hInt14 : (316665516873157559047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (316665516873157559047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (33994919756250000000 : Int) * 316665516873157559047 = (33994919756250000000 : Int) * 316665516873157559047 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G003082P01AtanMagnitude) = q11EdgeS003G003082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G003082P01AtanIndex_exact : atIdx q11EdgeS003G003082P01AtanReduced = q11EdgeS003G003082P01AtanIndex := by
  have hBridge1 : q11EdgeS003G003082P01AtanReduced = N3.frac (33994919756250000000) (316665516873157559047) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (316665516873157559047 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 316665516873157559046 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (33994919756250000000 : Int) * 8 < (1 : Int) * 316665516873157559047 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44706158823157559046 rfl
  have hBridge13 : q11EdgeS003G003082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G003082P01AtanIndex]
theorem q11EdgeS003G003082P01AtanRatio_exact : (q11EdgeS003G003082P01AtanReduced - (q11EdgeS003G003082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G003082P01AtanReduced * ((q11EdgeS003G003082P01AtanIndex : Rat) / 4)) = q11EdgeS003G003082P01AtanRatio := by
  have hBridge1 : q11EdgeS003G003082P01AtanReduced = N3.frac (33994919756250000000) (316665516873157559047) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G003082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G003082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G003082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G003082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (316665516873157559047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (316665516873157559047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((33994919756250000000 : Int) * 1 - (0 : Int) * 316665516873157559047) * (316665516873157559047 : Int) = (33994919756250000000 : Int) * 316665516873157559047 * 1 := rfl
  have hBridge16 : (q11EdgeS003G003082P01AtanReduced - ((q11EdgeS003G003082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (33994919756250000000) (316665516873157559047) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (316665516873157559047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33994919756250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 316665516873157559047 * 1 := rfl
  have hBridge22 : (q11EdgeS003G003082P01AtanReduced * ((q11EdgeS003G003082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G003082P01AtanReduced * ((q11EdgeS003G003082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (316665516873157559047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (316665516873157559047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (33994919756250000000 : Int) * 1 * (316665516873157559047 : Int) = (33994919756250000000 : Int) * 316665516873157559047 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G003082P01AtanReduced - ((q11EdgeS003G003082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G003082P01AtanReduced * ((q11EdgeS003G003082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (33994919756250000000) (316665516873157559047) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G003082P01AtanRatio = N3.frac (33994919756250000000) (316665516873157559047) := rfl
  have hInt35 : (316665516873157559047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (316665516873157559047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (33994919756250000000 : Int) * 316665516873157559047 = (33994919756250000000 : Int) * 316665516873157559047 := rfl
  have hBridge38 : ((q11EdgeS003G003082P01AtanReduced - ((q11EdgeS003G003082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G003082P01AtanReduced * ((q11EdgeS003G003082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G003082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G003082P01AtanDown_exact : rdn q11EdgeS003G003082P01AtanRatio = q11EdgeS003G003082P01AtanDown := by
  have hBridge1 : q11EdgeS003G003082P01AtanRatio = N3.frac (33994919756250000000) (316665516873157559047) := rfl
  have hInt2 : 0 < (316665516873157559047 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (118035616654 : Int) * 316665516873157559047 ≤ (33994919756250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128144267385938431262 rfl
  have hInt4 : (33994919756250000000 : Int) * 1099511627776 < ((118035616654 : Int)+1) * 316665516873157559047 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 188521249487219127784 rfl
  have hBridge5 : (rdn q11EdgeS003G003082P01AtanRatio) = N3.frac (118035616654) 1099511627776 := root129_rdn_cert (118035616654 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G003082P01AtanDown = N3.frac (59017808327) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (118035616654 : Int) * 549755813888 = (59017808327 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G003082P01AtanRatio) = q11EdgeS003G003082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G003082P01AtanUp_exact : rup q11EdgeS003G003082P01AtanRatio = q11EdgeS003G003082P01AtanUp := by
  have hBridge1 : q11EdgeS003G003082P01AtanRatio = N3.frac (33994919756250000000) (316665516873157559047) := rfl
  have hInt2 : 0 < (316665516873157559047 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((118035616655 : Int)-1) * 316665516873157559047 < (33994919756250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128144267385938431261 rfl
  have hInt4 : (33994919756250000000 : Int) * 1099511627776 ≤ (118035616655 : Int) * 316665516873157559047 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188521249487219127785 rfl
  have hBridge5 : (rup q11EdgeS003G003082P01AtanRatio) = N3.frac (118035616655) 1099511627776 := root129_rup_cert (118035616655 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G003082P01AtanUp = N3.frac (118035616655) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (118035616655 : Int) * 1099511627776 = (118035616655 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G003082P01AtanRatio) = q11EdgeS003G003082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G003082P01AtanH0 : Rat := ((8704452549237908768696326614457087855605112247751329190758817616988955148678091557484910564270451388796692993266301050357 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G003082P01AtanH1 : Rat := ((9570878989030598638941600897788414491698594319016660256101084742289295260590933984773081184867707 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G003082P01AtanH2 : Rat := ((18975550066758146058616071019588356888890585608513495926923806251925513237 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G003082P01AtanH3 : Rat := ((8962747573964440953483859388834833786932668067295 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G003082P01AtanH4 : Rat := ((3293198088642727635591623 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G003082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G003082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G003082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G003082P01AtanP1 : Rat := ((3483101699722510538929 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G003082P01AtanP2 : Rat := ((12131997450609841972900032559605474024467041 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G003082P01AtanP3 : Rat := ((42256980941248305178254986349068672482003716429638851324907939089 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G003082P01AtanP4 : Rat := ((147185362141603705020624235468011771788588836292592394217554501839080152963504095295681 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G003082P01AtanP5 : Rat := ((512661585049693118865421231126002221896825826278250907775795746057450431780544922269133498822400052916065649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G003082P01AtanP6 : Rat := ((1785652438269022499851206787043168372890055573064781656000911267858251811728893752362907085852082181385657815517062361061334149921 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G003082P01AtanH6_exact : hsum (-q11EdgeS003G003082P01AtanDown ^ 2) 6 0 = q11EdgeS003G003082P01AtanH6 := by
  have hBridge1 : q11EdgeS003G003082P01AtanDown = N3.frac (59017808327) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59017808327 : Int) * (59017808327 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3483101699722510538929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G003082P01AtanDown * q11EdgeS003G003082P01AtanDown) = N3.frac (3483101699722510538929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P01AtanDown ^ 2) = (q11EdgeS003G003082P01AtanDown * q11EdgeS003G003082P01AtanDown) := pow_two q11EdgeS003G003082P01AtanDown
  have hBridge8 : (q11EdgeS003G003082P01AtanDown ^ 2) = N3.frac (3483101699722510538929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P01AtanDown ^ 2)) = N3.frac (-3483101699722510538929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3483101699722510538929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G003082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G003082P01AtanH5_exact : hsum (-q11EdgeS003G003082P01AtanDown ^ 2) 5 1 = q11EdgeS003G003082P01AtanH5 := by
  have hBridge1 : q11EdgeS003G003082P01AtanDown = N3.frac (59017808327) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59017808327 : Int) * (59017808327 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3483101699722510538929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G003082P01AtanDown * q11EdgeS003G003082P01AtanDown) = N3.frac (3483101699722510538929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P01AtanDown ^ 2) = (q11EdgeS003G003082P01AtanDown * q11EdgeS003G003082P01AtanDown) := pow_two q11EdgeS003G003082P01AtanDown
  have hBridge8 : (q11EdgeS003G003082P01AtanDown ^ 2) = N3.frac (3483101699722510538929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P01AtanDown ^ 2)) = N3.frac (-3483101699722510538929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3483101699722510538929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3483101699722510538929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P01AtanDown ^ 2)) * q11EdgeS003G003082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G003082P01AtanDown ^ 2)) * q11EdgeS003G003082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G003082P01AtanDown ^ 2)) * q11EdgeS003G003082P01AtanH6)) = q11EdgeS003G003082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P01AtanDown ^ 2) 5 0 q11EdgeS003G003082P01AtanH6 q11EdgeS003G003082P01AtanH5 q11EdgeS003G003082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a4382d22ef91ea92 : q11EdgeS003G003082P01AtanH4 = N3.frac (3293198088642727635591623) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G003082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P01AtanH4_exact : hsum (-q11EdgeS003G003082P01AtanDown ^ 2) 4 2 = q11EdgeS003G003082P01AtanH4 := by
  have hBridge1 : q11EdgeS003G003082P01AtanDown = N3.frac (59017808327) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59017808327 : Int) * (59017808327 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3483101699722510538929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G003082P01AtanDown * q11EdgeS003G003082P01AtanDown) = N3.frac (3483101699722510538929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P01AtanDown ^ 2) = (q11EdgeS003G003082P01AtanDown * q11EdgeS003G003082P01AtanDown) := pow_two q11EdgeS003G003082P01AtanDown
  have hBridge8 : (q11EdgeS003G003082P01AtanDown ^ 2) = N3.frac (3483101699722510538929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P01AtanDown ^ 2)) = N3.frac (-3483101699722510538929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3483101699722510538929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P01AtanH4 = N3.frac (3293198088642727635591623) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a4382d22ef91ea92
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3483101699722510538929 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3483101699722510538929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P01AtanDown ^ 2)) * q11EdgeS003G003082P01AtanH5) = N3.frac (-3483101699722510538929) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3483101699722510538929 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3293198088642727635591623 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G003082P01AtanDown ^ 2)) * q11EdgeS003G003082P01AtanH5)) = N3.frac (3293198088642727635591623) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3293198088642727635591623 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3293198088642727635591623 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G003082P01AtanDown ^ 2)) * q11EdgeS003G003082P01AtanH5)) = q11EdgeS003G003082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P01AtanDown ^ 2) 4 1 q11EdgeS003G003082P01AtanH5 q11EdgeS003G003082P01AtanH4 q11EdgeS003G003082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f40e2b35ff38bd91 : q11EdgeS003G003082P01AtanH3 = N3.frac (8962747573964440953483859388834833786932668067295) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G003082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P01AtanH3_exact : hsum (-q11EdgeS003G003082P01AtanDown ^ 2) 3 3 = q11EdgeS003G003082P01AtanH3 := by
  have hBridge1 : q11EdgeS003G003082P01AtanDown = N3.frac (59017808327) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59017808327 : Int) * (59017808327 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3483101699722510538929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G003082P01AtanDown * q11EdgeS003G003082P01AtanDown) = N3.frac (3483101699722510538929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P01AtanDown ^ 2) = (q11EdgeS003G003082P01AtanDown * q11EdgeS003G003082P01AtanDown) := pow_two q11EdgeS003G003082P01AtanDown
  have hBridge8 : (q11EdgeS003G003082P01AtanDown ^ 2) = N3.frac (3483101699722510538929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P01AtanDown ^ 2)) = N3.frac (-3483101699722510538929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3483101699722510538929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P01AtanH3 = N3.frac (8962747573964440953483859388834833786932668067295) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f40e2b35ff38bd91
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P01AtanH4 = N3.frac (3293198088642727635591623) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a4382d22ef91ea92
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3483101699722510538929 : Int) * (3293198088642727635591623 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-11470543860074407557348644799595342455487791767 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P01AtanDown ^ 2)) * q11EdgeS003G003082P01AtanH4) = N3.frac (-11470543860074407557348644799595342455487791767) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-11470543860074407557348644799595342455487791767 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8962747573964440953483859388834833786932668067295 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G003082P01AtanDown ^ 2)) * q11EdgeS003G003082P01AtanH4)) = N3.frac (8962747573964440953483859388834833786932668067295) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8962747573964440953483859388834833786932668067295 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8962747573964440953483859388834833786932668067295 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G003082P01AtanDown ^ 2)) * q11EdgeS003G003082P01AtanH4)) = q11EdgeS003G003082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P01AtanDown ^ 2) 3 2 q11EdgeS003G003082P01AtanH4 q11EdgeS003G003082P01AtanH3 q11EdgeS003G003082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_47489da6214c6242 : q11EdgeS003G003082P01AtanH2 = N3.frac (18975550066758146058616071019588356888890585608513495926923806251925513237) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G003082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P01AtanH2_exact : hsum (-q11EdgeS003G003082P01AtanDown ^ 2) 2 4 = q11EdgeS003G003082P01AtanH2 := by
  have hBridge1 : q11EdgeS003G003082P01AtanDown = N3.frac (59017808327) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59017808327 : Int) * (59017808327 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3483101699722510538929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G003082P01AtanDown * q11EdgeS003G003082P01AtanDown) = N3.frac (3483101699722510538929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P01AtanDown ^ 2) = (q11EdgeS003G003082P01AtanDown * q11EdgeS003G003082P01AtanDown) := pow_two q11EdgeS003G003082P01AtanDown
  have hBridge8 : (q11EdgeS003G003082P01AtanDown ^ 2) = N3.frac (3483101699722510538929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P01AtanDown ^ 2)) = N3.frac (-3483101699722510538929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3483101699722510538929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P01AtanH2 = N3.frac (18975550066758146058616071019588356888890585608513495926923806251925513237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_47489da6214c6242
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P01AtanH3 = N3.frac (8962747573964440953483859388834833786932668067295) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f40e2b35ff38bd91
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3483101699722510538929 : Int) * (8962747573964440953483859388834833786932668067295 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-31218161309059352030614446128711533060777692468563120797342179289227055 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P01AtanDown ^ 2)) * q11EdgeS003G003082P01AtanH3) = N3.frac (-31218161309059352030614446128711533060777692468563120797342179289227055) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-31218161309059352030614446128711533060777692468563120797342179289227055 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18975550066758146058616071019588356888890585608513495926923806251925513237 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G003082P01AtanDown ^ 2)) * q11EdgeS003G003082P01AtanH3)) = N3.frac (18975550066758146058616071019588356888890585608513495926923806251925513237) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18975550066758146058616071019588356888890585608513495926923806251925513237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18975550066758146058616071019588356888890585608513495926923806251925513237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G003082P01AtanDown ^ 2)) * q11EdgeS003G003082P01AtanH3)) = q11EdgeS003G003082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P01AtanDown ^ 2) 2 3 q11EdgeS003G003082P01AtanH3 q11EdgeS003G003082P01AtanH2 q11EdgeS003G003082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_39780d07bc132daa : q11EdgeS003G003082P01AtanH1 = N3.frac (9570878989030598638941600897788414491698594319016660256101084742289295260590933984773081184867707) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G003082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P01AtanH1_exact : hsum (-q11EdgeS003G003082P01AtanDown ^ 2) 1 5 = q11EdgeS003G003082P01AtanH1 := by
  have hBridge1 : q11EdgeS003G003082P01AtanDown = N3.frac (59017808327) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59017808327 : Int) * (59017808327 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3483101699722510538929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G003082P01AtanDown * q11EdgeS003G003082P01AtanDown) = N3.frac (3483101699722510538929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P01AtanDown ^ 2) = (q11EdgeS003G003082P01AtanDown * q11EdgeS003G003082P01AtanDown) := pow_two q11EdgeS003G003082P01AtanDown
  have hBridge8 : (q11EdgeS003G003082P01AtanDown ^ 2) = N3.frac (3483101699722510538929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P01AtanDown ^ 2)) = N3.frac (-3483101699722510538929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3483101699722510538929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P01AtanH1 = N3.frac (9570878989030598638941600897788414491698594319016660256101084742289295260590933984773081184867707) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_39780d07bc132daa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P01AtanH2 = N3.frac (18975550066758146058616071019588356888890585608513495926923806251925513237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_47489da6214c6242
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3483101699722510538929 : Int) * (18975550066758146058616071019588356888890585608513495926923806251925513237 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-66093770690694896864063440593744462856576475209644233308419386752360142833440371775829793303173 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P01AtanDown ^ 2)) * q11EdgeS003G003082P01AtanH2) = N3.frac (-66093770690694896864063440593744462856576475209644233308419386752360142833440371775829793303173) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-66093770690694896864063440593744462856576475209644233308419386752360142833440371775829793303173 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9570878989030598638941600897788414491698594319016660256101084742289295260590933984773081184867707 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G003082P01AtanDown ^ 2)) * q11EdgeS003G003082P01AtanH2)) = N3.frac (9570878989030598638941600897788414491698594319016660256101084742289295260590933984773081184867707) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9570878989030598638941600897788414491698594319016660256101084742289295260590933984773081184867707 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9570878989030598638941600897788414491698594319016660256101084742289295260590933984773081184867707 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G003082P01AtanDown ^ 2)) * q11EdgeS003G003082P01AtanH2)) = q11EdgeS003G003082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P01AtanDown ^ 2) 1 4 q11EdgeS003G003082P01AtanH2 q11EdgeS003G003082P01AtanH1 q11EdgeS003G003082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7f4679399a3714cd : q11EdgeS003G003082P01AtanH0 = N3.frac (8704452549237908768696326614457087855605112247751329190758817616988955148678091557484910564270451388796692993266301050357) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G003082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P01AtanH0_exact : hsum (-q11EdgeS003G003082P01AtanDown ^ 2) 0 6 = q11EdgeS003G003082P01AtanH0 := by
  have hBridge1 : q11EdgeS003G003082P01AtanDown = N3.frac (59017808327) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59017808327 : Int) * (59017808327 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3483101699722510538929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G003082P01AtanDown * q11EdgeS003G003082P01AtanDown) = N3.frac (3483101699722510538929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P01AtanDown ^ 2) = (q11EdgeS003G003082P01AtanDown * q11EdgeS003G003082P01AtanDown) := pow_two q11EdgeS003G003082P01AtanDown
  have hBridge8 : (q11EdgeS003G003082P01AtanDown ^ 2) = N3.frac (3483101699722510538929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P01AtanDown ^ 2)) = N3.frac (-3483101699722510538929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3483101699722510538929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P01AtanH0 = N3.frac (8704452549237908768696326614457087855605112247751329190758817616988955148678091557484910564270451388796692993266301050357) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7f4679399a3714cd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P01AtanH1 = N3.frac (9570878989030598638941600897788414491698594319016660256101084742289295260590933984773081184867707) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_39780d07bc132daa
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3483101699722510538929 : Int) * (9570878989030598638941600897788414491698594319016660256101084742289295260590933984773081184867707 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-33336344874530941418673318150759941809370732867088262325395928336576111369129867702317120412827503708584829864138465803 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P01AtanDown ^ 2)) * q11EdgeS003G003082P01AtanH1) = N3.frac (-33336344874530941418673318150759941809370732867088262325395928336576111369129867702317120412827503708584829864138465803) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-33336344874530941418673318150759941809370732867088262325395928336576111369129867702317120412827503708584829864138465803 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8704452549237908768696326614457087855605112247751329190758817616988955148678091557484910564270451388796692993266301050357 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G003082P01AtanDown ^ 2)) * q11EdgeS003G003082P01AtanH1)) = N3.frac (8704452549237908768696326614457087855605112247751329190758817616988955148678091557484910564270451388796692993266301050357) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8704452549237908768696326614457087855605112247751329190758817616988955148678091557484910564270451388796692993266301050357 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8704452549237908768696326614457087855605112247751329190758817616988955148678091557484910564270451388796692993266301050357 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G003082P01AtanDown ^ 2)) * q11EdgeS003G003082P01AtanH1)) = q11EdgeS003G003082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P01AtanDown ^ 2) 0 5 q11EdgeS003G003082P01AtanH1 q11EdgeS003G003082P01AtanH0 q11EdgeS003G003082P01AtanH1_exact hBridge33
theorem q11EdgeS003G003082P01AtanP0_exact : (q11EdgeS003G003082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G003082P01AtanP0 := by
  have hBridge1 : q11EdgeS003G003082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G003082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a158aeba3720073c : q11EdgeS003G003082P01AtanP1 = N3.frac (3483101699722510538929) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G003082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P01AtanP1_exact : (q11EdgeS003G003082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G003082P01AtanP1 := by
  have hBridge1 : q11EdgeS003G003082P01AtanP1 = N3.frac (3483101699722510538929) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a158aeba3720073c
  have hBridge2 : q11EdgeS003G003082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G003082P01AtanDown = N3.frac (59017808327) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59017808327 : Int) * (59017808327 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3483101699722510538929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G003082P01AtanDown * q11EdgeS003G003082P01AtanDown) = N3.frac (3483101699722510538929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P01AtanDown ^ 2) = (q11EdgeS003G003082P01AtanDown * q11EdgeS003G003082P01AtanDown) := pow_two q11EdgeS003G003082P01AtanDown
  have hBridge10 : (q11EdgeS003G003082P01AtanDown ^ 2) = N3.frac (3483101699722510538929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3483101699722510538929 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3483101699722510538929 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P01AtanP0 * (q11EdgeS003G003082P01AtanDown ^ 2)) = N3.frac (3483101699722510538929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3483101699722510538929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3483101699722510538929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P01AtanP0 * (q11EdgeS003G003082P01AtanDown ^ 2)) = q11EdgeS003G003082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P01AtanDown ^ 2) 0 q11EdgeS003G003082P01AtanP0 q11EdgeS003G003082P01AtanP1 q11EdgeS003G003082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_68ea8085c2dc4f14 : q11EdgeS003G003082P01AtanP2 = N3.frac (12131997450609841972900032559605474024467041) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G003082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P01AtanP2_exact : (q11EdgeS003G003082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G003082P01AtanP2 := by
  have hBridge1 : q11EdgeS003G003082P01AtanP2 = N3.frac (12131997450609841972900032559605474024467041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_68ea8085c2dc4f14
  have hBridge2 : q11EdgeS003G003082P01AtanP1 = N3.frac (3483101699722510538929) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a158aeba3720073c
  have hBridge3 : q11EdgeS003G003082P01AtanDown = N3.frac (59017808327) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59017808327 : Int) * (59017808327 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3483101699722510538929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G003082P01AtanDown * q11EdgeS003G003082P01AtanDown) = N3.frac (3483101699722510538929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P01AtanDown ^ 2) = (q11EdgeS003G003082P01AtanDown * q11EdgeS003G003082P01AtanDown) := pow_two q11EdgeS003G003082P01AtanDown
  have hBridge10 : (q11EdgeS003G003082P01AtanDown ^ 2) = N3.frac (3483101699722510538929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3483101699722510538929 : Int) * (3483101699722510538929 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (12131997450609841972900032559605474024467041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P01AtanP1 * (q11EdgeS003G003082P01AtanDown ^ 2)) = N3.frac (12131997450609841972900032559605474024467041) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12131997450609841972900032559605474024467041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (12131997450609841972900032559605474024467041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P01AtanP1 * (q11EdgeS003G003082P01AtanDown ^ 2)) = q11EdgeS003G003082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P01AtanDown ^ 2) 1 q11EdgeS003G003082P01AtanP1 q11EdgeS003G003082P01AtanP2 q11EdgeS003G003082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d3d64e03af1f5501 : q11EdgeS003G003082P01AtanP3 = N3.frac (42256980941248305178254986349068672482003716429638851324907939089) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G003082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P01AtanP3_exact : (q11EdgeS003G003082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G003082P01AtanP3 := by
  have hBridge1 : q11EdgeS003G003082P01AtanP3 = N3.frac (42256980941248305178254986349068672482003716429638851324907939089) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d3d64e03af1f5501
  have hBridge2 : q11EdgeS003G003082P01AtanP2 = N3.frac (12131997450609841972900032559605474024467041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_68ea8085c2dc4f14
  have hBridge3 : q11EdgeS003G003082P01AtanDown = N3.frac (59017808327) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59017808327 : Int) * (59017808327 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3483101699722510538929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G003082P01AtanDown * q11EdgeS003G003082P01AtanDown) = N3.frac (3483101699722510538929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P01AtanDown ^ 2) = (q11EdgeS003G003082P01AtanDown * q11EdgeS003G003082P01AtanDown) := pow_two q11EdgeS003G003082P01AtanDown
  have hBridge10 : (q11EdgeS003G003082P01AtanDown ^ 2) = N3.frac (3483101699722510538929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12131997450609841972900032559605474024467041 : Int) * (3483101699722510538929 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (42256980941248305178254986349068672482003716429638851324907939089 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P01AtanP2 * (q11EdgeS003G003082P01AtanDown ^ 2)) = N3.frac (42256980941248305178254986349068672482003716429638851324907939089) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42256980941248305178254986349068672482003716429638851324907939089 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (42256980941248305178254986349068672482003716429638851324907939089 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P01AtanP2 * (q11EdgeS003G003082P01AtanDown ^ 2)) = q11EdgeS003G003082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P01AtanDown ^ 2) 2 q11EdgeS003G003082P01AtanP2 q11EdgeS003G003082P01AtanP3 q11EdgeS003G003082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d7801594354b43a3 : q11EdgeS003G003082P01AtanP4 = N3.frac (147185362141603705020624235468011771788588836292592394217554501839080152963504095295681) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G003082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P01AtanP4_exact : (q11EdgeS003G003082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G003082P01AtanP4 := by
  have hBridge1 : q11EdgeS003G003082P01AtanP4 = N3.frac (147185362141603705020624235468011771788588836292592394217554501839080152963504095295681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d7801594354b43a3
  have hBridge2 : q11EdgeS003G003082P01AtanP3 = N3.frac (42256980941248305178254986349068672482003716429638851324907939089) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d3d64e03af1f5501
  have hBridge3 : q11EdgeS003G003082P01AtanDown = N3.frac (59017808327) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59017808327 : Int) * (59017808327 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3483101699722510538929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G003082P01AtanDown * q11EdgeS003G003082P01AtanDown) = N3.frac (3483101699722510538929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P01AtanDown ^ 2) = (q11EdgeS003G003082P01AtanDown * q11EdgeS003G003082P01AtanDown) := pow_two q11EdgeS003G003082P01AtanDown
  have hBridge10 : (q11EdgeS003G003082P01AtanDown ^ 2) = N3.frac (3483101699722510538929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42256980941248305178254986349068672482003716429638851324907939089 : Int) * (3483101699722510538929 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (147185362141603705020624235468011771788588836292592394217554501839080152963504095295681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P01AtanP3 * (q11EdgeS003G003082P01AtanDown ^ 2)) = N3.frac (147185362141603705020624235468011771788588836292592394217554501839080152963504095295681) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (147185362141603705020624235468011771788588836292592394217554501839080152963504095295681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (147185362141603705020624235468011771788588836292592394217554501839080152963504095295681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P01AtanP3 * (q11EdgeS003G003082P01AtanDown ^ 2)) = q11EdgeS003G003082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P01AtanDown ^ 2) 3 q11EdgeS003G003082P01AtanP3 q11EdgeS003G003082P01AtanP4 q11EdgeS003G003082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a351cd00fe9b81ce : q11EdgeS003G003082P01AtanP5 = N3.frac (512661585049693118865421231126002221896825826278250907775795746057450431780544922269133498822400052916065649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G003082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P01AtanP5_exact : (q11EdgeS003G003082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G003082P01AtanP5 := by
  have hBridge1 : q11EdgeS003G003082P01AtanP5 = N3.frac (512661585049693118865421231126002221896825826278250907775795746057450431780544922269133498822400052916065649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a351cd00fe9b81ce
  have hBridge2 : q11EdgeS003G003082P01AtanP4 = N3.frac (147185362141603705020624235468011771788588836292592394217554501839080152963504095295681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d7801594354b43a3
  have hBridge3 : q11EdgeS003G003082P01AtanDown = N3.frac (59017808327) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59017808327 : Int) * (59017808327 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3483101699722510538929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G003082P01AtanDown * q11EdgeS003G003082P01AtanDown) = N3.frac (3483101699722510538929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P01AtanDown ^ 2) = (q11EdgeS003G003082P01AtanDown * q11EdgeS003G003082P01AtanDown) := pow_two q11EdgeS003G003082P01AtanDown
  have hBridge10 : (q11EdgeS003G003082P01AtanDown ^ 2) = N3.frac (3483101699722510538929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (147185362141603705020624235468011771788588836292592394217554501839080152963504095295681 : Int) * (3483101699722510538929 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (512661585049693118865421231126002221896825826278250907775795746057450431780544922269133498822400052916065649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P01AtanP4 * (q11EdgeS003G003082P01AtanDown ^ 2)) = N3.frac (512661585049693118865421231126002221896825826278250907775795746057450431780544922269133498822400052916065649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (512661585049693118865421231126002221896825826278250907775795746057450431780544922269133498822400052916065649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (512661585049693118865421231126002221896825826278250907775795746057450431780544922269133498822400052916065649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P01AtanP4 * (q11EdgeS003G003082P01AtanDown ^ 2)) = q11EdgeS003G003082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P01AtanDown ^ 2) 4 q11EdgeS003G003082P01AtanP4 q11EdgeS003G003082P01AtanP5 q11EdgeS003G003082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0006d07e6281b0e3 : q11EdgeS003G003082P01AtanP6 = N3.frac (1785652438269022499851206787043168372890055573064781656000911267858251811728893752362907085852082181385657815517062361061334149921) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G003082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P01AtanP6_exact : (q11EdgeS003G003082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G003082P01AtanP6 := by
  have hBridge1 : q11EdgeS003G003082P01AtanP6 = N3.frac (1785652438269022499851206787043168372890055573064781656000911267858251811728893752362907085852082181385657815517062361061334149921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0006d07e6281b0e3
  have hBridge2 : q11EdgeS003G003082P01AtanP5 = N3.frac (512661585049693118865421231126002221896825826278250907775795746057450431780544922269133498822400052916065649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a351cd00fe9b81ce
  have hBridge3 : q11EdgeS003G003082P01AtanDown = N3.frac (59017808327) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59017808327 : Int) * (59017808327 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3483101699722510538929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G003082P01AtanDown * q11EdgeS003G003082P01AtanDown) = N3.frac (3483101699722510538929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P01AtanDown ^ 2) = (q11EdgeS003G003082P01AtanDown * q11EdgeS003G003082P01AtanDown) := pow_two q11EdgeS003G003082P01AtanDown
  have hBridge10 : (q11EdgeS003G003082P01AtanDown ^ 2) = N3.frac (3483101699722510538929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (512661585049693118865421231126002221896825826278250907775795746057450431780544922269133498822400052916065649 : Int) * (3483101699722510538929 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1785652438269022499851206787043168372890055573064781656000911267858251811728893752362907085852082181385657815517062361061334149921 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P01AtanP5 * (q11EdgeS003G003082P01AtanDown ^ 2)) = N3.frac (1785652438269022499851206787043168372890055573064781656000911267858251811728893752362907085852082181385657815517062361061334149921) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1785652438269022499851206787043168372890055573064781656000911267858251811728893752362907085852082181385657815517062361061334149921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1785652438269022499851206787043168372890055573064781656000911267858251811728893752362907085852082181385657815517062361061334149921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P01AtanP5 * (q11EdgeS003G003082P01AtanDown ^ 2)) = q11EdgeS003G003082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P01AtanDown ^ 2) 5 q11EdgeS003G003082P01AtanP5 q11EdgeS003G003082P01AtanP6 q11EdgeS003G003082P01AtanP5_exact hBridge19
def q11EdgeS003G003082P01AtanSeries : QI := ⟨((2018401470157078247626115611297280632269648723901171116232336571101074219930162597187064936629080089032563456075002061212012326475691547585312673584241083553 : Rat) / (45045 * 2 ^ 507)), ((2018401470174973992934670631614315693004493720396928702172443801986231320020501598069775017420682483183222784377194496047055214838580592402623347686228982623 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G003082P01AtanShifted : QI := ⟨((2018401470157078247626115611297280632269648723901171116232336571101074219930162597187064936629080089032563456075002061212012326475691547585312673584241083553 : Rat) / (45045 * 2 ^ 507)), ((2018401470174973992934670631614315693004493720396928702172443801986231320020501598069775017420682483183222784377194496047055214838580592402623347686228982623 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G003082P01AtanPositive : QI := ⟨((526965254635895959423651298752849470746329885128706689680555678866476414438932733865151225960448709997553320940018796249352229708669214052552594765594447057355131096976221 : Rat) / (859165191650390625 * 2 ^ 507)), ((526965254636237293678925555334612764117093305989524810186451872582566109535776356284037027328807197621883424721525095470404673602145045057504476108434602084539728063837347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS003G003082P01AtanValue : QI := ⟨((1609523538099 : Rat) / 1099511627776), ((1609523538101 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_56423bae7252b1c8 : q11EdgeS003G003082P01AtanSeries.lo = N3.frac (2018401470157078247626115611297280632269648723901171116232336571101074219930162597187064936629080089032563456075002061212012326475691547585312673584241083553) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G003082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0468d2e51b6fa91b : q11EdgeS003G003082P01AtanSeries.hi = N3.frac (2018401470174973992934670631614315693004493720396928702172443801986231320020501598069775017420682483183222784377194496047055214838580592402623347686228982623) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G003082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P01AtanSeries_exact : atser q11EdgeS003G003082P01AtanRatio = q11EdgeS003G003082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G003082P01AtanRatio q11EdgeS003G003082P01AtanDown q11EdgeS003G003082P01AtanUp q11EdgeS003G003082P01AtanH0 q11EdgeS003G003082P01AtanP6 q11EdgeS003G003082P01AtanSeries
    q11EdgeS003G003082P01AtanDown_exact q11EdgeS003G003082P01AtanUp_exact q11EdgeS003G003082P01AtanH0_exact q11EdgeS003G003082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P01AtanDown = N3.frac (59017808327) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G003082P01AtanUp = N3.frac (118035616655) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G003082P01AtanH0 = N3.frac (8704452549237908768696326614457087855605112247751329190758817616988955148678091557484910564270451388796692993266301050357) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7f4679399a3714cd
  have hBridge7 : q11EdgeS003G003082P01AtanP6 = N3.frac (1785652438269022499851206787043168372890055573064781656000911267858251811728893752362907085852082181385657815517062361061334149921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0006d07e6281b0e3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (59017808327 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59017808327 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G003082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (59017808327 : Int) * (8704452549237908768696326614457087855605112247751329190758817616988955148678091557484910564270451388796692993266301050357 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (513717712142389429633232381801017238228701967239108082939683917804605053840683394963801353876850914653774182248054457058248200922739 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G003082P01AtanDown * q11EdgeS003G003082P01AtanH0) = N3.frac (513717712142389429633232381801017238228701967239108082939683917804605053840683394963801353876850914653774182248054457058248200922739) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (59017808327 : Int) * (1785652438269022499851206787043168372890055573064781656000911267858251811728893752362907085852082181385657815517062361061334149921 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (105385293340401369557868908177355218106013762855515427727967430543792861229916341964701853737328319654870800222995512823223887150937060192167 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G003082P01AtanDown * q11EdgeS003G003082P01AtanP6) = N3.frac (105385293340401369557868908177355218106013762855515427727967430543792861229916341964701853737328319654870800222995512823223887150937060192167) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (105385293340401369557868908177355218106013762855515427727967430543792861229916341964701853737328319654870800222995512823223887150937060192167 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (105385293340401369557868908177355218106013762855515427727967430543792861229916341964701853737328319654870800222995512823223887150937060192167 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G003082P01AtanDown * q11EdgeS003G003082P01AtanP6) / (13 : Rat)) = N3.frac (105385293340401369557868908177355218106013762855515427727967430543792861229916341964701853737328319654870800222995512823223887150937060192167) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((513717712142389429633232381801017238228701967239108082939683917804605053840683394963801353876850914653774182248054457058248200922739 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (105385293340401369557868908177355218106013762855515427727967430543792861229916341964701853737328319654870800222995512823223887150937060192167 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2018401470157078247626115611297280632269648723901171116232336571101074219930162597187064936629080089032563456075002061212012326475691547585312673584241083553 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G003082P01AtanDown * q11EdgeS003G003082P01AtanH0) - ((q11EdgeS003G003082P01AtanDown * q11EdgeS003G003082P01AtanP6) / (13 : Rat))) = N3.frac (2018401470157078247626115611297280632269648723901171116232336571101074219930162597187064936629080089032563456075002061212012326475691547585312673584241083553) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((513717712142389429633232381801017238228701967239108082939683917804605053840683394963801353876850914653774182248054457058248200922739 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (105385293340401369557868908177355218106013762855515427727967430543792861229916341964701853737328319654870800222995512823223887150937060192167 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2018401470157808567708964592788316663803317795562645791608925293015229034223831081715388256878895472878963141330210315857557685379556489123268667411372800863 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G003082P01AtanDown * q11EdgeS003G003082P01AtanH0) + ((q11EdgeS003G003082P01AtanDown * q11EdgeS003G003082P01AtanP6) / (13 : Rat))) = N3.frac (2018401470157808567708964592788316663803317795562645791608925293015229034223831081715388256878895472878963141330210315857557685379556489123268667411372800863) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((118035616655 : Int) * 549755813888 - (59017808327 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G003082P01AtanUp - q11EdgeS003G003082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2018401470157808567708964592788316663803317795562645791608925293015229034223831081715388256878895472878963141330210315857557685379556489123268667411372800863 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2018401470174973992934670631614315693004493720396928702172443801986231320020501598069775017420682483183222784377194496047055214838580592402623347686228982623 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G003082P01AtanDown * q11EdgeS003G003082P01AtanH0) + ((q11EdgeS003G003082P01AtanDown * q11EdgeS003G003082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G003082P01AtanUp - q11EdgeS003G003082P01AtanDown)) = N3.frac (2018401470174973992934670631614315693004493720396928702172443801986231320020501598069775017420682483183222784377194496047055214838580592402623347686228982623) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G003082P01AtanSeries.lo = N3.frac (2018401470157078247626115611297280632269648723901171116232336571101074219930162597187064936629080089032563456075002061212012326475691547585312673584241083553) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_56423bae7252b1c8
  have hBridge52 : q11EdgeS003G003082P01AtanSeries.hi = N3.frac (2018401470174973992934670631614315693004493720396928702172443801986231320020501598069775017420682483183222784377194496047055214838580592402623347686228982623) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0468d2e51b6fa91b
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2018401470157078247626115611297280632269648723901171116232336571101074219930162597187064936629080089032563456075002061212012326475691547585312673584241083553 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2018401470157078247626115611297280632269648723901171116232336571101074219930162597187064936629080089032563456075002061212012326475691547585312673584241083553 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G003082P01AtanDown * q11EdgeS003G003082P01AtanH0) - ((q11EdgeS003G003082P01AtanDown * q11EdgeS003G003082P01AtanP6) / (13 : Rat))) = q11EdgeS003G003082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2018401470174973992934670631614315693004493720396928702172443801986231320020501598069775017420682483183222784377194496047055214838580592402623347686228982623 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2018401470174973992934670631614315693004493720396928702172443801986231320020501598069775017420682483183222784377194496047055214838580592402623347686228982623 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G003082P01AtanDown * q11EdgeS003G003082P01AtanH0) + ((q11EdgeS003G003082P01AtanDown * q11EdgeS003G003082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G003082P01AtanUp - q11EdgeS003G003082P01AtanDown)) = q11EdgeS003G003082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_381d53064c20b5a7 : q11EdgeS003G003082P01AtanShifted.lo = N3.frac (2018401470157078247626115611297280632269648723901171116232336571101074219930162597187064936629080089032563456075002061212012326475691547585312673584241083553) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G003082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2f3dd4fd3f879272 : q11EdgeS003G003082P01AtanShifted.hi = N3.frac (2018401470174973992934670631614315693004493720396928702172443801986231320020501598069775017420682483183222784377194496047055214838580592402623347686228982623) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G003082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P01AtanShifted_exact : atanS q11EdgeS003G003082P01AtanReduced = q11EdgeS003G003082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G003082P01AtanReduced q11EdgeS003G003082P01AtanRatio q11EdgeS003G003082P01AtanIndex q11EdgeS003G003082P01AtanSeries q11EdgeS003G003082P01AtanShifted
    q11EdgeS003G003082P01AtanIndex_exact q11EdgeS003G003082P01AtanRatio_exact q11EdgeS003G003082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P01AtanSeries.lo = N3.frac (2018401470157078247626115611297280632269648723901171116232336571101074219930162597187064936629080089032563456075002061212012326475691547585312673584241083553) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_56423bae7252b1c8
  have hBridge5 : q11EdgeS003G003082P01AtanSeries.hi = N3.frac (2018401470174973992934670631614315693004493720396928702172443801986231320020501598069775017420682483183222784377194496047055214838580592402623347686228982623) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0468d2e51b6fa91b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (2018401470157078247626115611297280632269648723901171116232336571101074219930162597187064936629080089032563456075002061212012326475691547585312673584241083553 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2018401470157078247626115611297280632269648723901171116232336571101074219930162597187064936629080089032563456075002061212012326475691547585312673584241083553 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G003082P01AtanSeries.lo) = N3.frac (2018401470157078247626115611297280632269648723901171116232336571101074219930162597187064936629080089032563456075002061212012326475691547585312673584241083553) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (2018401470174973992934670631614315693004493720396928702172443801986231320020501598069775017420682483183222784377194496047055214838580592402623347686228982623 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2018401470174973992934670631614315693004493720396928702172443801986231320020501598069775017420682483183222784377194496047055214838580592402623347686228982623 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G003082P01AtanSeries.hi) = N3.frac (2018401470174973992934670631614315693004493720396928702172443801986231320020501598069775017420682483183222784377194496047055214838580592402623347686228982623) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G003082P01AtanShifted.lo = N3.frac (2018401470157078247626115611297280632269648723901171116232336571101074219930162597187064936629080089032563456075002061212012326475691547585312673584241083553) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_381d53064c20b5a7
  have hBridge17 : q11EdgeS003G003082P01AtanShifted.hi = N3.frac (2018401470174973992934670631614315693004493720396928702172443801986231320020501598069775017420682483183222784377194496047055214838580592402623347686228982623) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2f3dd4fd3f879272
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2018401470157078247626115611297280632269648723901171116232336571101074219930162597187064936629080089032563456075002061212012326475691547585312673584241083553 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2018401470157078247626115611297280632269648723901171116232336571101074219930162597187064936629080089032563456075002061212012326475691547585312673584241083553 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G003082P01AtanSeries.lo) = q11EdgeS003G003082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2018401470174973992934670631614315693004493720396928702172443801986231320020501598069775017420682483183222784377194496047055214838580592402623347686228982623 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2018401470174973992934670631614315693004493720396928702172443801986231320020501598069775017420682483183222784377194496047055214838580592402623347686228982623 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G003082P01AtanSeries.hi) = q11EdgeS003G003082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G003082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_87f82032e530ee0b : q11EdgeS003G003082P01AtanPositive.lo = N3.frac (526965254635895959423651298752849470746329885128706689680555678866476414438932733865151225960448709997553320940018796249352229708669214052552594765594447057355131096976221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G003082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ee56696d910ba471 : q11EdgeS003G003082P01AtanPositive.hi = N3.frac (526965254636237293678925555334612764117093305989524810186451872582566109535776356284037027328807197621883424721525095470404673602145045057504476108434602084539728063837347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G003082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P01AtanPositive_exact : atanP q11EdgeS003G003082P01AtanMagnitude = q11EdgeS003G003082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G003082P01AtanMagnitude q11EdgeS003G003082P01AtanReduced q11EdgeS003G003082P01AtanShifted q11EdgeS003G003082P01AtanPositive
    q11EdgeS003G003082P01AtanReduced_exact q11EdgeS003G003082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P01AtanMagnitude = N3.frac (316665516873157559047) (33994919756250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (33994919756250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33994919756249999999 rfl
  have hInt7 : (1 : Int) * 33994919756250000000 < (316665516873157559047 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282670597116907559046 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G003082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G003082P01AtanShifted.lo = N3.frac (2018401470157078247626115611297280632269648723901171116232336571101074219930162597187064936629080089032563456075002061212012326475691547585312673584241083553) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_381d53064c20b5a7
  have hBridge24 : q11EdgeS003G003082P01AtanShifted.hi = N3.frac (2018401470174973992934670631614315693004493720396928702172443801986231320020501598069775017420682483183222784377194496047055214838580592402623347686228982623) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2f3dd4fd3f879272
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (2018401470174973992934670631614315693004493720396928702172443801986231320020501598069775017420682483183222784377194496047055214838580592402623347686228982623 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (526965254635895959423651298752849470746329885128706689680555678866476414438932733865151225960448709997553320940018796249352229708669214052552594765594447057355131096976221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G003082P01AtanShifted.hi) = N3.frac (526965254635895959423651298752849470746329885128706689680555678866476414438932733865151225960448709997553320940018796249352229708669214052552594765594447057355131096976221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (2018401470157078247626115611297280632269648723901171116232336571101074219930162597187064936629080089032563456075002061212012326475691547585312673584241083553 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (526965254636237293678925555334612764117093305989524810186451872582566109535776356284037027328807197621883424721525095470404673602145045057504476108434602084539728063837347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G003082P01AtanShifted.lo) = N3.frac (526965254636237293678925555334612764117093305989524810186451872582566109535776356284037027328807197621883424721525095470404673602145045057504476108434602084539728063837347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G003082P01AtanPositive.lo = N3.frac (526965254635895959423651298752849470746329885128706689680555678866476414438932733865151225960448709997553320940018796249352229708669214052552594765594447057355131096976221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_87f82032e530ee0b
  have hBridge46 : q11EdgeS003G003082P01AtanPositive.hi = N3.frac (526965254636237293678925555334612764117093305989524810186451872582566109535776356284037027328807197621883424721525095470404673602145045057504476108434602084539728063837347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ee56696d910ba471
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (526965254635895959423651298752849470746329885128706689680555678866476414438932733865151225960448709997553320940018796249352229708669214052552594765594447057355131096976221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (526965254635895959423651298752849470746329885128706689680555678866476414438932733865151225960448709997553320940018796249352229708669214052552594765594447057355131096976221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G003082P01AtanShifted.hi) = q11EdgeS003G003082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (526965254636237293678925555334612764117093305989524810186451872582566109535776356284037027328807197621883424721525095470404673602145045057504476108434602084539728063837347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (526965254636237293678925555334612764117093305989524810186451872582566109535776356284037027328807197621883424721525095470404673602145045057504476108434602084539728063837347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G003082P01AtanShifted.lo) = q11EdgeS003G003082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G003082P01AtanValue_exact : atanI q11EdgeS003G003082P01AtanArgument = q11EdgeS003G003082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G003082P01AtanArgument q11EdgeS003G003082P01AtanMagnitude q11EdgeS003G003082P01AtanPositive q11EdgeS003G003082P01AtanValue
    q11EdgeS003G003082P01AtanMagnitude_exact q11EdgeS003G003082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P01AtanArgument = N3.frac (316665516873157559047) (33994919756250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (33994919756250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33994919756249999999 rfl
  have hInt7 : (0 : Int) * 33994919756250000000 ≤ (316665516873157559047 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 316665516873157559047 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G003082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G003082P01AtanPositive.lo = N3.frac (526965254635895959423651298752849470746329885128706689680555678866476414438932733865151225960448709997553320940018796249352229708669214052552594765594447057355131096976221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_87f82032e530ee0b
  have hBridge10 : q11EdgeS003G003082P01AtanPositive.hi = N3.frac (526965254636237293678925555334612764117093305989524810186451872582566109535776356284037027328807197621883424721525095470404673602145045057504476108434602084539728063837347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ee56696d910ba471
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1609523538099 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (526965254635895959423651298752849470746329885128706689680555678866476414438932733865151225960448709997553320940018796249352229708669214052552594765594447057355131096976221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 47245078529468086878252905302218657445599953934022008765714068219515384294290429445609283889470376384650414969733031754840926417521752604551867597548625742201263275114496 rfl
  have hInt13 : (526965254635895959423651298752849470746329885128706689680555678866476414438932733865151225960448709997553320940018796249352229708669214052552594765594447057355131096976221 : Int) * 1099511627776 < ((1609523538099 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 312739979899930620481962255570826273735060790607017672489839788411076282842058606991687838446516812968039259557918197245672235987530511873200045305926574257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS003G003082P01AtanPositive.lo) = N3.frac (1609523538099) 1099511627776 := root129_rdn_cert (1609523538099 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1609523538101 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (526965254636237293678925555334612764117093305989524810186451872582566109535776356284037027328807197621883424721525095470404673602145045057504476108434602084539728063837347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 62561002732375947040878074843892484741226025907830885970563269138980962671395379786361070486226777394964842179175235932849858781402459946583531609999167210190240871350271 rfl
  have hInt17 : (526965254636237293678925555334612764117093305989524810186451872582566109535776356284037027328807197621883424721525095470404673602145045057504476108434602084539728063837347 : Int) * 1099511627776 ≤ (1609523538101 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 297424055697022760319337086029152446439434718633208795284990587491610704464953656650936051849760411957724832348475993067663303623649804531168381293476032789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS003G003082P01AtanPositive.hi) = N3.frac (1609523538101) 1099511627776 := root129_rup_cert (1609523538101 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G003082P01AtanValue.lo = N3.frac (1609523538099) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G003082P01AtanValue.hi = N3.frac (1609523538101) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1609523538099 : Int) * 1099511627776 = (1609523538099 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G003082P01AtanPositive.lo) = q11EdgeS003G003082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1609523538101 : Int) * 1099511627776 = (1609523538101 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G003082P01AtanPositive.hi) = q11EdgeS003G003082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G003082P01 : EV := ⟨⟨((-154277972259 : Rat) / 549755813888), ((-154277972257 : Rat) / 549755813888)⟩, ⟨((1546204010065 : Rat) / 2199023255552), ((1546204010067 : Rat) / 2199023255552)⟩, ⟨((1609523538099 : Rat) / 1099511627776), ((1609523538101 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G003082P01AtU_exact : edge q11EdgeS003G003082P01U q11EdgeS003G003082Y = q11EdgeS003G003082P01 := by
  refine q11Edge082_exact q11EdgeS003G003082P01U q11EdgeS003G003082Y q11EdgeS003G003082P01LogArgument q11EdgeS003G003082P01AtanArgument q11EdgeS003G003082P01LogValue q11EdgeS003G003082P01AtanValue q11EdgeS003G003082P01
    q11EdgeS003G003082P01LogArgument_exact q11EdgeS003G003082P01AtanArgument_exact q11EdgeS003G003082P01LogValue_exact q11EdgeS003G003082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P01U = N3.frac (316665516873157559047) (157660382952860702500) := rfl
  have hBridge5 : q11EdgeS003G003082Y = N3.frac (13597967902500000) (63064153181144281) := rfl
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
  have hInt17 : 0 < (157660382952860702500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157660382952860702499 rfl
  have hInt18 : (0 : Int) * 157660382952860702500 ≤ (316665516873157559047 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 316665516873157559047 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G003082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63064153181144281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63064153181144280 rfl
  have hInt22 : (0 : Int) * 63064153181144281 ≤ (13597967902500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13597967902500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G003082P01LogValue.lo = N3.frac (1546204010065) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G003082P01LogValue.hi = N3.frac (1546204010067) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1546204010065 : Int) * (2199023255552 : Int) = (1546204010065 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P01LogValue.lo) = N3.frac (1546204010065) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1546204010067 : Int) * (2199023255552 : Int) = (1546204010067 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P01LogValue.hi) = N3.frac (1546204010067) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G003082P01AtanValue.lo = N3.frac (1609523538099) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G003082P01AtanValue.hi = N3.frac (1609523538101) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1546204010065 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-652819245487 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P01LogValue.lo) - (1 : Rat)) = N3.frac (-652819245487) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (157660382952860702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (346698848592574784963115745280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (316665516873157559047 : Int) * (-652819245487 : Int) * (346698848592574784963115745280000 : Int) = (-206725343796885585180333190770889 : Int) * 157660382952860702500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P01LogValue.lo) - (1 : Rat))) = N3.frac (-206725343796885585180333190770889) (346698848592574784963115745280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2166867803703592406019473408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (13597967902500000 : Int) * (1609523538099 : Int) * (2166867803703592406019473408 : Int) = (683945294043388683354609375 : Int) * 63064153181144281 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G003082Y * q11EdgeS003G003082P01AtanValue.lo) = N3.frac (683945294043388683354609375) (2166867803703592406019473408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (346698848592574784963115745280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2166867803703592406019473408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (346698848592574784963115745280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-206725343796885585180333190770889 : Int) * 2166867803703592406019473408 + (683945294043388683354609375 : Int) * 346698848592574784963115745280000) * (346698848592574784963115745280000 : Int) = (-97294096749943395843595690770889 : Int) * 346698848592574784963115745280000 * 2166867803703592406019473408 := rfl
  have hBridge57 : ((q11EdgeS003G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P01AtanValue.lo)) = N3.frac (-97294096749943395843595690770889) (346698848592574784963115745280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1546204010067 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-652819245485 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P01LogValue.hi) - (1 : Rat)) = N3.frac (-652819245485) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (157660382952860702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (69339769718514956992623149056000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (316665516873157559047 : Int) * (-652819245485 : Int) * (69339769718514956992623149056000 : Int) = (-41345068759250450829317375130559 : Int) * 157660382952860702500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P01LogValue.hi) - (1 : Rat))) = N3.frac (-41345068759250450829317375130559) (69339769718514956992623149056000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2166867803703592406019473408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (13597967902500000 : Int) * (1609523538101 : Int) * (2166867803703592406019473408 : Int) = (683945294044238556348515625 : Int) * 63064153181144281 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G003082Y * q11EdgeS003G003082P01AtanValue.hi) = N3.frac (683945294044238556348515625) (2166867803703592406019473408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (69339769718514956992623149056000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2166867803703592406019473408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (69339769718514956992623149056000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-41345068759250450829317375130559 : Int) * 2166867803703592406019473408 + (683945294044238556348515625 : Int) * 69339769718514956992623149056000) * (69339769718514956992623149056000 : Int) = (-19458819349834817026164875130559 : Int) * 69339769718514956992623149056000 * 2166867803703592406019473408 := rfl
  have hBridge77 : ((q11EdgeS003G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P01AtanValue.hi)) = N3.frac (-19458819349834817026164875130559) (69339769718514956992623149056000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (346698848592574784963115745280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-308555944518 : Int) * 346698848592574784963115745280000 ≤ (-97294096749943395843595690770889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 259093335991911912708595710427136 rfl
  have hInt80 : (-97294096749943395843595690770889 : Int) * 1099511627776 < ((-308555944518 : Int)+1) * 346698848592574784963115745280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87605512600662872254520034852863 rfl
  have hBridge81 : (rdn ((q11EdgeS003G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P01AtanValue.lo))) = N3.frac (-308555944518) 1099511627776 := root129_rdn_cert (-308555944518 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (69339769718514956992623149056000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-308555944514 : Int)-1) * 69339769718514956992623149056000 < (-19458819349834817026164875130559 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12972572855778207071004017033215 rfl
  have hInt84 : (-19458819349834817026164875130559 : Int) * 1099511627776 ≤ (-308555944514 : Int) * 69339769718514956992623149056000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56367196862736749921619132022784 rfl
  have hBridge85 : (rup ((q11EdgeS003G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P01AtanValue.hi))) = N3.frac (-308555944514) 1099511627776 := root129_rup_cert (-308555944514 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G003082P01.g.lo = N3.frac (-154277972259) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-308555944518 : Int) * 549755813888 = (-154277972259 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P01AtanValue.lo))) = q11EdgeS003G003082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G003082P01.g.hi = N3.frac (-154277972257) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-308555944514 : Int) * 549755813888 = (-154277972257 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G003082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P01AtanValue.hi))) = q11EdgeS003G003082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G003082P01.l.lo = N3.frac (1546204010065) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1546204010065 : Int) * 2199023255552 = (1546204010065 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P01LogValue.lo) = q11EdgeS003G003082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G003082P01.l.hi = N3.frac (1546204010067) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1546204010067 : Int) * 2199023255552 = (1546204010067 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P01LogValue.hi) = q11EdgeS003G003082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G003082P01.a.lo = N3.frac (1609523538099) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1609523538099 : Int) * 1099511627776 = (1609523538099 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G003082P01AtanValue.lo = q11EdgeS003G003082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G003082P01.a.hi = N3.frac (1609523538101) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1609523538101 : Int) * 1099511627776 = (1609523538101 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G003082P01AtanValue.hi = q11EdgeS003G003082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G003082P01_exact : edge (q11EdgeS003G003082X - pinnedEdge 1) q11EdgeS003G003082Y = q11EdgeS003G003082P01 := by
  rw [q11EdgeS003G003082P01U_exact]
  exact q11EdgeS003G003082P01AtU_exact

end Li2Lean.P0.Q11Data
end
