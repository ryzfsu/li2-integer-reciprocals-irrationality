/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G019.Coordinates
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
def q11EdgeS003G019082F03U : Rat := ((7458471932152166102181 : Rat) / 1272530280062142845000)
def q11EdgeS003G019082F03LogArgument : Rat := ((55776492364794019945091444490036958532956761 : Rat) / 1619333313675035703899554933184694025000000)
def q11EdgeS003G019082F03AtanArgument : Rat := ((2486157310717388700727 : Rat) / 128101002725000000000)
theorem q11EdgeS003G019082F03U_exact : q11EdgeS003G019082X + frequencyEdge 3 = q11EdgeS003G019082F03U := by
  have hBridge1 : q11EdgeS003G019082X = N3.frac (3004615951934666144681) (1272530280062142845000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3004615951934666144681 : Int) * 2 + (7 : Int) * 1272530280062142845000) * (1272530280062142845000 : Int) = (7458471932152166102181 : Int) * 1272530280062142845000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G019082X + frequencyEdge 3) = N3.frac (7458471932152166102181) (1272530280062142845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G019082F03U = N3.frac (7458471932152166102181) (1272530280062142845000) := rfl
  have hInt9 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7458471932152166102181 : Int) * 1272530280062142845000 = (7458471932152166102181 : Int) * 1272530280062142845000 := rfl
  have hBridge12 : (q11EdgeS003G019082X + frequencyEdge 3) = q11EdgeS003G019082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G019082F03LogArgument_exact : q11EdgeS003G019082F03U ^ 2 + q11EdgeS003G019082Y ^ 2 = q11EdgeS003G019082F03LogArgument := by
  have hBridge1 : q11EdgeS003G019082F03U = N3.frac (7458471932152166102181) (1272530280062142845000) := rfl
  have hInt2 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7458471932152166102181 : Int) * (7458471932152166102181 : Int) * (1619333313675035703899554933184694025000000 : Int) = (55628803562701665828260819490036958532956761 : Int) * 1272530280062142845000 * 1272530280062142845000 := rfl
  have hBridge6 : (q11EdgeS003G019082F03U * q11EdgeS003G019082F03U) = N3.frac (55628803562701665828260819490036958532956761) (1619333313675035703899554933184694025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F03U ^ 2) = (q11EdgeS003G019082F03U * q11EdgeS003G019082F03U) := pow_two q11EdgeS003G019082F03U
  have hBridge8 : (q11EdgeS003G019082F03U ^ 2) = N3.frac (55628803562701665828260819490036958532956761) (1619333313675035703899554933184694025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082Y = N3.frac (76860601635000000) (254506056012428569) := rfl
  have hInt10 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64773332547001428155982197327387761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (76860601635000000 : Int) * (76860601635000000 : Int) * (64773332547001428155982197327387761 : Int) = (5907552083694164673225000000000000 : Int) * 254506056012428569 * 254506056012428569 := rfl
  have hBridge14 : (q11EdgeS003G019082Y * q11EdgeS003G019082Y) = N3.frac (5907552083694164673225000000000000) (64773332547001428155982197327387761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G019082Y ^ 2) = (q11EdgeS003G019082Y * q11EdgeS003G019082Y) := pow_two q11EdgeS003G019082Y
  have hBridge16 : (q11EdgeS003G019082Y ^ 2) = N3.frac (5907552083694164673225000000000000) (64773332547001428155982197327387761) := hBridge15.trans hBridge14
  have hInt17 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64773332547001428155982197327387761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((55628803562701665828260819490036958532956761 : Int) * 64773332547001428155982197327387761 + (5907552083694164673225000000000000 : Int) * 1619333313675035703899554933184694025000000) * (1619333313675035703899554933184694025000000 : Int) = (55776492364794019945091444490036958532956761 : Int) * 1619333313675035703899554933184694025000000 * 64773332547001428155982197327387761 := rfl
  have hBridge21 : ((q11EdgeS003G019082F03U ^ 2) + (q11EdgeS003G019082Y ^ 2)) = N3.frac (55776492364794019945091444490036958532956761) (1619333313675035703899554933184694025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G019082F03LogArgument = N3.frac (55776492364794019945091444490036958532956761) (1619333313675035703899554933184694025000000) := rfl
  have hInt23 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55776492364794019945091444490036958532956761 : Int) * 1619333313675035703899554933184694025000000 = (55776492364794019945091444490036958532956761 : Int) * 1619333313675035703899554933184694025000000 := rfl
  have hBridge26 : ((q11EdgeS003G019082F03U ^ 2) + (q11EdgeS003G019082Y ^ 2)) = q11EdgeS003G019082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G019082F03AtanArgument_exact : q11EdgeS003G019082F03U / q11EdgeS003G019082Y = q11EdgeS003G019082F03AtanArgument := by
  have hBridge1 : q11EdgeS003G019082F03U = N3.frac (7458471932152166102181) (1272530280062142845000) := rfl
  have hBridge2 : q11EdgeS003G019082Y = N3.frac (76860601635000000) (254506056012428569) := rfl
  have hInt3 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (128101002725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (76860601635000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7458471932152166102181 : Int) * 254506056012428569 * (128101002725000000000 : Int) = (2486157310717388700727 : Int) * 1272530280062142845000 * (76860601635000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G019082F03U / q11EdgeS003G019082Y) = N3.frac (2486157310717388700727) (128101002725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G019082F03AtanArgument = N3.frac (2486157310717388700727) (128101002725000000000) := rfl
  have hInt10 : (128101002725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (128101002725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2486157310717388700727 : Int) * 128101002725000000000 = (2486157310717388700727 : Int) * 128101002725000000000 := rfl
  have hBridge13 : (q11EdgeS003G019082F03U / q11EdgeS003G019082Y) = q11EdgeS003G019082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G019082F03LogK : Int := 5
def q11EdgeS003G019082F03LogDown : Rat := ((591745278305 : Rat) / 549755813888)
def q11EdgeS003G019082F03LogUp : Rat := ((1183490556611 : Rat) / 1099511627776)
def q11EdgeS003G019082F03LogY : Rat := ((41989464417 : Rat) / 1141501092193)
theorem q11EdgeS003G019082F03LogK_exact : logRed q11EdgeS003G019082F03LogArgument = q11EdgeS003G019082F03LogK := by
  have hBridge1 : q11EdgeS003G019082F03LogArgument = N3.frac (55776492364794019945091444490036958532956761) (1619333313675035703899554933184694025000000) := rfl
  have hInt2 : (1619333313675035703899554933184694025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-16788424837600932522597776712039154875159 : Int) * 55776492364794019945091444490036958532956761 + (578262326763495033655426053751670276356324 : Int) * 1619333313675035703899554933184694025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G019082F03LogArgument.num = (55776492364794019945091444490036958532956761 : Int) ∧ q11EdgeS003G019082F03LogArgument.den = (1619333313675035703899554933184694025000000 : Nat) := N3.canonical hInt2 (-16788424837600932522597776712039154875159) (578262326763495033655426053751670276356324) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 55776492364794019945091444490036958532956761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (55776492364794019945091444490036958532956761 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 55776492364794019945091444490036958532956761 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1619333313675035703899554933184694025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1619333313675035703899554933184694025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1619333313675035703899554933184694025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (51818666037601142524785757861910208800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55776492364794019945091444490036958532956761 : Int) * 1 * (51818666037601142524785757861910208800000000 : Int) = (55776492364794019945091444490036958532956761 : Int) * 1619333313675035703899554933184694025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G019082F03LogArgument / pow2z (5 : Int)) = N3.frac (55776492364794019945091444490036958532956761) (51818666037601142524785757861910208800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (51818666037601142524785757861910208800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51818666037601142524785757861910208799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (55776492364794019945091444490036958532956761 : Int) * 3 ≤ (4 : Int) * 51818666037601142524785757861910208800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39945187056022510263868697977529959601129717 rfl
  have hBridge42 : (q11EdgeS003G019082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (51818666037601142524785757861910208800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51818666037601142524785757861910208799999999 rfl
  have hInt45 : (2 : Int) * 51818666037601142524785757861910208800000000 ≤ (55776492364794019945091444490036958532956761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63692145019179774785702817746290457998870283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G019082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G019082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G019082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 55776492364794019945091444490036958532956761 : Int) - (Nat.log2 1619333313675035703899554933184694025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G019082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS003G019082F03LogDown_exact : rdn (q11EdgeS003G019082F03LogArgument / pow2z q11EdgeS003G019082F03LogK) = q11EdgeS003G019082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G019082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G019082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G019082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082F03LogArgument = N3.frac (55776492364794019945091444490036958532956761) (1619333313675035703899554933184694025000000) := rfl
  have hInt10 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (51818666037601142524785757861910208800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55776492364794019945091444490036958532956761 : Int) * 1 * (51818666037601142524785757861910208800000000 : Int) = (55776492364794019945091444490036958532956761 : Int) * 1619333313675035703899554933184694025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082F03LogArgument / pow2z q11EdgeS003G019082F03LogK) = N3.frac (55776492364794019945091444490036958532956761) (51818666037601142524785757861910208800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (51818666037601142524785757861910208800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1183490556610 : Int) * 51818666037601142524785757861910208800000000 ≤ (55776492364794019945091444490036958532956761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22029108947466979418885960418181061334593536 rfl
  have hInt18 : (55776492364794019945091444490036958532956761 : Int) * 1099511627776 < ((1183490556610 : Int)+1) * 51818666037601142524785757861910208800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29789557090134163105899797443729147465406463 rfl
  have hBridge19 : (rdn (q11EdgeS003G019082F03LogArgument / pow2z q11EdgeS003G019082F03LogK)) = N3.frac (1183490556610) 1099511627776 := root129_rdn_cert (1183490556610 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G019082F03LogDown = N3.frac (591745278305) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1183490556610 : Int) * 549755813888 = (591745278305 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G019082F03LogArgument / pow2z q11EdgeS003G019082F03LogK)) = q11EdgeS003G019082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G019082F03LogUp_exact : rup (q11EdgeS003G019082F03LogArgument / pow2z q11EdgeS003G019082F03LogK) = q11EdgeS003G019082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G019082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G019082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G019082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082F03LogArgument = N3.frac (55776492364794019945091444490036958532956761) (1619333313675035703899554933184694025000000) := rfl
  have hInt10 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (51818666037601142524785757861910208800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55776492364794019945091444490036958532956761 : Int) * 1 * (51818666037601142524785757861910208800000000 : Int) = (55776492364794019945091444490036958532956761 : Int) * 1619333313675035703899554933184694025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082F03LogArgument / pow2z q11EdgeS003G019082F03LogK) = N3.frac (55776492364794019945091444490036958532956761) (51818666037601142524785757861910208800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (51818666037601142524785757861910208800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1183490556611 : Int)-1) * 51818666037601142524785757861910208800000000 < (55776492364794019945091444490036958532956761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22029108947466979418885960418181061334593535 rfl
  have hInt18 : (55776492364794019945091444490036958532956761 : Int) * 1099511627776 ≤ (1183490556611 : Int) * 51818666037601142524785757861910208800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29789557090134163105899797443729147465406464 rfl
  have hBridge19 : (rup (q11EdgeS003G019082F03LogArgument / pow2z q11EdgeS003G019082F03LogK)) = N3.frac (1183490556611) 1099511627776 := root129_rup_cert (1183490556611 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G019082F03LogUp = N3.frac (1183490556611) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1183490556611 : Int) * 1099511627776 = (1183490556611 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G019082F03LogArgument / pow2z q11EdgeS003G019082F03LogK)) = q11EdgeS003G019082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G019082F03LogY_exact : logCoordinate q11EdgeS003G019082F03LogDown = q11EdgeS003G019082F03LogY := by
  have hBridge1 : q11EdgeS003G019082F03LogDown = N3.frac (591745278305) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((591745278305 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (41989464417 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G019082F03LogDown - (1 : Rat)) = N3.frac (41989464417) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((591745278305 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1141501092193 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G019082F03LogDown + (1 : Rat)) = N3.frac (1141501092193) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1141501092193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1141501092193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41989464417 : Int) * 549755813888 * (1141501092193 : Int) = (41989464417 : Int) * 549755813888 * (1141501092193 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G019082F03LogDown - (1 : Rat)) / (q11EdgeS003G019082F03LogDown + (1 : Rat))) = N3.frac (41989464417) (1141501092193) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G019082F03LogDown = ((q11EdgeS003G019082F03LogDown - (1 : Rat)) / (q11EdgeS003G019082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G019082F03LogDown = N3.frac (41989464417) (1141501092193) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G019082F03LogY = N3.frac (41989464417) (1141501092193) := rfl
  have hInt23 : (1141501092193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1141501092193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41989464417 : Int) * 1141501092193 = (41989464417 : Int) * 1141501092193 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G019082F03LogDown = q11EdgeS003G019082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G019082F03LogH0 : Rat := ((206691205622964977133126907227269425660567573841878662185308157253785900910336064573167118111878999885580771663241414217364 : Rat) / 206597947742956531631884388043630127563040643076130067407231045476411587004721706882005957518351762896166316554251654168695)
def q11EdgeS003G019082F03LogH1 : Rat := ((158681436356672569986939686457306481919047879573107663259872034461542795798544947255843474710327063 : Rat) / 475657769609670918675951830293302413579441241112473432289158139566462035382418669650901637313120165)
def q11EdgeS003G019082F03LogH2 : Rat := ((24359628245974230171524622237533630936378127754875478829090772597576485024 : Rat) / 121680413717017158984813388074625232941866534632929810141694921433319688695)
def q11EdgeS003G019082F03LogH3 : Rat := ((2670897921144863097067280921089126870247185148113 : Rat) / 18676608303269592147654769203189568878854449104011)
def q11EdgeS003G019082F03LogH4 : Rat := ((14349140214354169323390740 : Rat) / 128999449604303376669375651)
def q11EdgeS003G019082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G019082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G019082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G019082F03LogP1 : Rat := ((1763115122026509149889 : Rat) / 1303024743477811885549249)
def q11EdgeS003G019082F03LogP2 : Rat := ((3108574933518552250082023777943837468712321 : Rat) / 1697873482115417467968615382108142625350404464001)
def q11EdgeS003G019082F03LogP3 : Rat := ((5480775473239109818520573375016052488670870262500111265210082369 : Rat) / 2212371158491221072451152510447731508033936993325996548030816753333085249)
def q11EdgeS003G019082F03LogP4 : Rat := ((9663238117299871541380349056117472603349868183917323272551136957058115522593857207041 : Rat) / 2882774361270732840460314122989711597451159037045293529025200845857345668984355573641828104928001)
def q11EdgeS003G019082F03LogP5 : Rat := ((17037401252354377550929742633130039694474618205405362558793293629097954199720183246914990100774112775168449 : Rat) / 3756326322599209666034261600793275046600738965020546680131473554116574309176758306945562863970032052657569391895484621249)
def q11EdgeS003G019082F03LogP6 : Rat := ((30038899788059388186459252904682564456558296962616044286414209015724302264571809690990518274706158309455250699673708171764652161 : Rat) / 4894586142923787630026814497967770133643045308819851280937642282826727501491069633016151173386988282866954879942688757013433124803698777101392001)
theorem q11EdgeS003G019082F03LogH6_exact : hsum (q11EdgeS003G019082F03LogY ^ 2) 6 0 = q11EdgeS003G019082F03LogH6 := by
  have hBridge1 : q11EdgeS003G019082F03LogY = N3.frac (41989464417) (1141501092193) := rfl
  have hInt2 : (1141501092193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1141501092193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1303024743477811885549249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (41989464417 : Int) * (41989464417 : Int) * (1303024743477811885549249 : Int) = (1763115122026509149889 : Int) * 1141501092193 * 1141501092193 := rfl
  have hBridge6 : (q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogY) = N3.frac (1763115122026509149889) (1303024743477811885549249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F03LogY ^ 2) = (q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogY) := pow_two q11EdgeS003G019082F03LogY
  have hBridge8 : (q11EdgeS003G019082F03LogY ^ 2) = N3.frac (1763115122026509149889) (1303024743477811885549249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G019082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G019082F03LogH5_exact : hsum (q11EdgeS003G019082F03LogY ^ 2) 5 1 = q11EdgeS003G019082F03LogH5 := by
  have hBridge1 : q11EdgeS003G019082F03LogY = N3.frac (41989464417) (1141501092193) := rfl
  have hInt2 : (1141501092193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1141501092193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1303024743477811885549249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (41989464417 : Int) * (41989464417 : Int) * (1303024743477811885549249 : Int) = (1763115122026509149889 : Int) * 1141501092193 * 1141501092193 := rfl
  have hBridge6 : (q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogY) = N3.frac (1763115122026509149889) (1303024743477811885549249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F03LogY ^ 2) = (q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogY) := pow_two q11EdgeS003G019082F03LogY
  have hBridge8 : (q11EdgeS003G019082F03LogY ^ 2) = N3.frac (1763115122026509149889) (1303024743477811885549249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1303024743477811885549249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1763115122026509149889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1303024743477811885549249 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G019082F03LogY ^ 2) * q11EdgeS003G019082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G019082F03LogY ^ 2) * q11EdgeS003G019082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G019082F03LogY ^ 2) * q11EdgeS003G019082F03LogH6)) = q11EdgeS003G019082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082F03LogY ^ 2) 5 0 q11EdgeS003G019082F03LogH6 q11EdgeS003G019082F03LogH5 q11EdgeS003G019082F03LogH6_exact hBridge32
theorem q11EdgeS003G019082F03LogH4_exact : hsum (q11EdgeS003G019082F03LogY ^ 2) 4 2 = q11EdgeS003G019082F03LogH4 := by
  have hBridge1 : q11EdgeS003G019082F03LogY = N3.frac (41989464417) (1141501092193) := rfl
  have hInt2 : (1141501092193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1141501092193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1303024743477811885549249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (41989464417 : Int) * (41989464417 : Int) * (1303024743477811885549249 : Int) = (1763115122026509149889 : Int) * 1141501092193 * 1141501092193 := rfl
  have hBridge6 : (q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogY) = N3.frac (1763115122026509149889) (1303024743477811885549249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F03LogY ^ 2) = (q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogY) := pow_two q11EdgeS003G019082F03LogY
  have hBridge8 : (q11EdgeS003G019082F03LogY ^ 2) = N3.frac (1763115122026509149889) (1303024743477811885549249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082F03LogH4 = N3.frac (14349140214354169323390740) (128999449604303376669375651) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1303024743477811885549249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14333272178255930741041739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1763115122026509149889 : Int) * (1 : Int) * (14333272178255930741041739 : Int) = (1763115122026509149889 : Int) * 1303024743477811885549249 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G019082F03LogY ^ 2) * q11EdgeS003G019082F03LogH5) = N3.frac (1763115122026509149889) (14333272178255930741041739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14333272178255930741041739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (128999449604303376669375651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14333272178255930741041739 + (1763115122026509149889 : Int) * 9) * (128999449604303376669375651 : Int) = (14349140214354169323390740 : Int) * 9 * 14333272178255930741041739 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G019082F03LogY ^ 2) * q11EdgeS003G019082F03LogH5)) = N3.frac (14349140214354169323390740) (128999449604303376669375651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (128999449604303376669375651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (128999449604303376669375651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14349140214354169323390740 : Int) * 128999449604303376669375651 = (14349140214354169323390740 : Int) * 128999449604303376669375651 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G019082F03LogY ^ 2) * q11EdgeS003G019082F03LogH5)) = q11EdgeS003G019082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082F03LogY ^ 2) 4 1 q11EdgeS003G019082F03LogH5 q11EdgeS003G019082F03LogH4 q11EdgeS003G019082F03LogH5_exact hBridge32
theorem q11EdgeS003G019082F03LogH3_exact : hsum (q11EdgeS003G019082F03LogY ^ 2) 3 3 = q11EdgeS003G019082F03LogH3 := by
  have hBridge1 : q11EdgeS003G019082F03LogY = N3.frac (41989464417) (1141501092193) := rfl
  have hInt2 : (1141501092193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1141501092193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1303024743477811885549249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (41989464417 : Int) * (41989464417 : Int) * (1303024743477811885549249 : Int) = (1763115122026509149889 : Int) * 1141501092193 * 1141501092193 := rfl
  have hBridge6 : (q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogY) = N3.frac (1763115122026509149889) (1303024743477811885549249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F03LogY ^ 2) = (q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogY) := pow_two q11EdgeS003G019082F03LogY
  have hBridge8 : (q11EdgeS003G019082F03LogY ^ 2) = N3.frac (1763115122026509149889) (1303024743477811885549249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082F03LogH3 = N3.frac (2670897921144863097067280921089126870247185148113) (18676608303269592147654769203189568878854449104011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082F03LogH4 = N3.frac (14349140214354169323390740) (128999449604303376669375651) := rfl
  have hInt19 : (1303024743477811885549249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (128999449604303376669375651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18676608303269592147654769203189568878854449104011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1763115122026509149889 : Int) * (14349140214354169323390740 : Int) * (18676608303269592147654769203189568878854449104011 : Int) = (2811020677778504545171034919188458982263847540 : Int) * 1303024743477811885549249 * 128999449604303376669375651 := rfl
  have hBridge23 : ((q11EdgeS003G019082F03LogY ^ 2) * q11EdgeS003G019082F03LogH4) = N3.frac (2811020677778504545171034919188458982263847540) (18676608303269592147654769203189568878854449104011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18676608303269592147654769203189568878854449104011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18676608303269592147654769203189568878854449104011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18676608303269592147654769203189568878854449104011 + (2811020677778504545171034919188458982263847540 : Int) * 7) * (18676608303269592147654769203189568878854449104011 : Int) = (2670897921144863097067280921089126870247185148113 : Int) * 7 * 18676608303269592147654769203189568878854449104011 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G019082F03LogY ^ 2) * q11EdgeS003G019082F03LogH4)) = N3.frac (2670897921144863097067280921089126870247185148113) (18676608303269592147654769203189568878854449104011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18676608303269592147654769203189568878854449104011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18676608303269592147654769203189568878854449104011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2670897921144863097067280921089126870247185148113 : Int) * 18676608303269592147654769203189568878854449104011 = (2670897921144863097067280921089126870247185148113 : Int) * 18676608303269592147654769203189568878854449104011 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G019082F03LogY ^ 2) * q11EdgeS003G019082F03LogH4)) = q11EdgeS003G019082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082F03LogY ^ 2) 3 2 q11EdgeS003G019082F03LogH4 q11EdgeS003G019082F03LogH3 q11EdgeS003G019082F03LogH4_exact hBridge32
theorem q11EdgeS003G019082F03LogH2_exact : hsum (q11EdgeS003G019082F03LogY ^ 2) 2 4 = q11EdgeS003G019082F03LogH2 := by
  have hBridge1 : q11EdgeS003G019082F03LogY = N3.frac (41989464417) (1141501092193) := rfl
  have hInt2 : (1141501092193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1141501092193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1303024743477811885549249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (41989464417 : Int) * (41989464417 : Int) * (1303024743477811885549249 : Int) = (1763115122026509149889 : Int) * 1141501092193 * 1141501092193 := rfl
  have hBridge6 : (q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogY) = N3.frac (1763115122026509149889) (1303024743477811885549249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F03LogY ^ 2) = (q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogY) := pow_two q11EdgeS003G019082F03LogY
  have hBridge8 : (q11EdgeS003G019082F03LogY ^ 2) = N3.frac (1763115122026509149889) (1303024743477811885549249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082F03LogH2 = N3.frac (24359628245974230171524622237533630936378127754875478829090772597576485024) (121680413717017158984813388074625232941866534632929810141694921433319688695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082F03LogH3 = N3.frac (2670897921144863097067280921089126870247185148113) (18676608303269592147654769203189568878854449104011) := rfl
  have hInt19 : (1303024743477811885549249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18676608303269592147654769203189568878854449104011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24336082743403431796962677614925046588373306926585962028338984286663937739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1763115122026509149889 : Int) * (2670897921144863097067280921089126870247185148113 : Int) * (24336082743403431796962677614925046588373306926585962028338984286663937739 : Int) = (4709100514159674912388924521716869600964165657903360150357662182509457 : Int) * 1303024743477811885549249 * 18676608303269592147654769203189568878854449104011 := rfl
  have hBridge23 : ((q11EdgeS003G019082F03LogY ^ 2) * q11EdgeS003G019082F03LogH3) = N3.frac (4709100514159674912388924521716869600964165657903360150357662182509457) (24336082743403431796962677614925046588373306926585962028338984286663937739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24336082743403431796962677614925046588373306926585962028338984286663937739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (121680413717017158984813388074625232941866534632929810141694921433319688695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24336082743403431796962677614925046588373306926585962028338984286663937739 + (4709100514159674912388924521716869600964165657903360150357662182509457 : Int) * 5) * (121680413717017158984813388074625232941866534632929810141694921433319688695 : Int) = (24359628245974230171524622237533630936378127754875478829090772597576485024 : Int) * 5 * 24336082743403431796962677614925046588373306926585962028338984286663937739 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G019082F03LogY ^ 2) * q11EdgeS003G019082F03LogH3)) = N3.frac (24359628245974230171524622237533630936378127754875478829090772597576485024) (121680413717017158984813388074625232941866534632929810141694921433319688695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (121680413717017158984813388074625232941866534632929810141694921433319688695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (121680413717017158984813388074625232941866534632929810141694921433319688695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24359628245974230171524622237533630936378127754875478829090772597576485024 : Int) * 121680413717017158984813388074625232941866534632929810141694921433319688695 = (24359628245974230171524622237533630936378127754875478829090772597576485024 : Int) * 121680413717017158984813388074625232941866534632929810141694921433319688695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G019082F03LogY ^ 2) * q11EdgeS003G019082F03LogH3)) = q11EdgeS003G019082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082F03LogY ^ 2) 2 3 q11EdgeS003G019082F03LogH3 q11EdgeS003G019082F03LogH2 q11EdgeS003G019082F03LogH3_exact hBridge32
theorem q11EdgeS003G019082F03LogH1_exact : hsum (q11EdgeS003G019082F03LogY ^ 2) 1 5 = q11EdgeS003G019082F03LogH1 := by
  have hBridge1 : q11EdgeS003G019082F03LogY = N3.frac (41989464417) (1141501092193) := rfl
  have hInt2 : (1141501092193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1141501092193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1303024743477811885549249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (41989464417 : Int) * (41989464417 : Int) * (1303024743477811885549249 : Int) = (1763115122026509149889 : Int) * 1141501092193 * 1141501092193 := rfl
  have hBridge6 : (q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogY) = N3.frac (1763115122026509149889) (1303024743477811885549249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F03LogY ^ 2) = (q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogY) := pow_two q11EdgeS003G019082F03LogY
  have hBridge8 : (q11EdgeS003G019082F03LogY ^ 2) = N3.frac (1763115122026509149889) (1303024743477811885549249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082F03LogH1 = N3.frac (158681436356672569986939686457306481919047879573107663259872034461542795798544947255843474710327063) (475657769609670918675951830293302413579441241112473432289158139566462035382418669650901637313120165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082F03LogH2 = N3.frac (24359628245974230171524622237533630936378127754875478829090772597576485024) (121680413717017158984813388074625232941866534632929810141694921433319688695) := rfl
  have hInt19 : (1303024743477811885549249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (121680413717017158984813388074625232941866534632929810141694921433319688695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (158552589869890306225317276764434137859813747037491144096386046522154011794139556550300545771040055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1763115122026509149889 : Int) * (24359628245974230171524622237533630936378127754875478829090772597576485024 : Int) * (158552589869890306225317276764434137859813747037491144096386046522154011794139556550300545771040055 : Int) = (42948828927421253874136564290781353078044178538839721161995979796261334801796901847642979762336 : Int) * 1303024743477811885549249 * 121680413717017158984813388074625232941866534632929810141694921433319688695 := rfl
  have hBridge23 : ((q11EdgeS003G019082F03LogY ^ 2) * q11EdgeS003G019082F03LogH2) = N3.frac (42948828927421253874136564290781353078044178538839721161995979796261334801796901847642979762336) (158552589869890306225317276764434137859813747037491144096386046522154011794139556550300545771040055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (158552589869890306225317276764434137859813747037491144096386046522154011794139556550300545771040055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (475657769609670918675951830293302413579441241112473432289158139566462035382418669650901637313120165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 158552589869890306225317276764434137859813747037491144096386046522154011794139556550300545771040055 + (42948828927421253874136564290781353078044178538839721161995979796261334801796901847642979762336 : Int) * 3) * (475657769609670918675951830293302413579441241112473432289158139566462035382418669650901637313120165 : Int) = (158681436356672569986939686457306481919047879573107663259872034461542795798544947255843474710327063 : Int) * 3 * 158552589869890306225317276764434137859813747037491144096386046522154011794139556550300545771040055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G019082F03LogY ^ 2) * q11EdgeS003G019082F03LogH2)) = N3.frac (158681436356672569986939686457306481919047879573107663259872034461542795798544947255843474710327063) (475657769609670918675951830293302413579441241112473432289158139566462035382418669650901637313120165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (475657769609670918675951830293302413579441241112473432289158139566462035382418669650901637313120165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (475657769609670918675951830293302413579441241112473432289158139566462035382418669650901637313120165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (158681436356672569986939686457306481919047879573107663259872034461542795798544947255843474710327063 : Int) * 475657769609670918675951830293302413579441241112473432289158139566462035382418669650901637313120165 = (158681436356672569986939686457306481919047879573107663259872034461542795798544947255843474710327063 : Int) * 475657769609670918675951830293302413579441241112473432289158139566462035382418669650901637313120165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G019082F03LogY ^ 2) * q11EdgeS003G019082F03LogH2)) = q11EdgeS003G019082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082F03LogY ^ 2) 1 4 q11EdgeS003G019082F03LogH2 q11EdgeS003G019082F03LogH1 q11EdgeS003G019082F03LogH2_exact hBridge32
theorem q11EdgeS003G019082F03LogH0_exact : hsum (q11EdgeS003G019082F03LogY ^ 2) 0 6 = q11EdgeS003G019082F03LogH0 := by
  have hBridge1 : q11EdgeS003G019082F03LogY = N3.frac (41989464417) (1141501092193) := rfl
  have hInt2 : (1141501092193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1141501092193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1303024743477811885549249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (41989464417 : Int) * (41989464417 : Int) * (1303024743477811885549249 : Int) = (1763115122026509149889 : Int) * 1141501092193 * 1141501092193 := rfl
  have hBridge6 : (q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogY) = N3.frac (1763115122026509149889) (1303024743477811885549249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F03LogY ^ 2) = (q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogY) := pow_two q11EdgeS003G019082F03LogY
  have hBridge8 : (q11EdgeS003G019082F03LogY ^ 2) = N3.frac (1763115122026509149889) (1303024743477811885549249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082F03LogH0 = N3.frac (206691205622964977133126907227269425660567573841878662185308157253785900910336064573167118111878999885580771663241414217364) (206597947742956531631884388043630127563040643076130067407231045476411587004721706882005957518351762896166316554251654168695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082F03LogH1 = N3.frac (158681436356672569986939686457306481919047879573107663259872034461542795798544947255843474710327063) (475657769609670918675951830293302413579441241112473432289158139566462035382418669650901637313120165) := rfl
  have hInt19 : (1303024743477811885549249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (475657769609670918675951830293302413579441241112473432289158139566462035382418669650901637313120165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (206597947742956531631884388043630127563040643076130067407231045476411587004721706882005957518351762896166316554251654168695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1763115122026509149889 : Int) * (158681436356672569986939686457306481919047879573107663259872034461542795798544947255843474710327063 : Int) * (206597947742956531631884388043630127563040643076130067407231045476411587004721706882005957518351762896166316554251654168695 : Int) = (93257880008445501242519183639298097526930765748594778077111777374313905614357691161160593527236989414455108989760048669 : Int) * 1303024743477811885549249 * 475657769609670918675951830293302413579441241112473432289158139566462035382418669650901637313120165 := rfl
  have hBridge23 : ((q11EdgeS003G019082F03LogY ^ 2) * q11EdgeS003G019082F03LogH1) = N3.frac (93257880008445501242519183639298097526930765748594778077111777374313905614357691161160593527236989414455108989760048669) (206597947742956531631884388043630127563040643076130067407231045476411587004721706882005957518351762896166316554251654168695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (206597947742956531631884388043630127563040643076130067407231045476411587004721706882005957518351762896166316554251654168695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (206597947742956531631884388043630127563040643076130067407231045476411587004721706882005957518351762896166316554251654168695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 206597947742956531631884388043630127563040643076130067407231045476411587004721706882005957518351762896166316554251654168695 + (93257880008445501242519183639298097526930765748594778077111777374313905614357691161160593527236989414455108989760048669 : Int) * 1) * (206597947742956531631884388043630127563040643076130067407231045476411587004721706882005957518351762896166316554251654168695 : Int) = (206691205622964977133126907227269425660567573841878662185308157253785900910336064573167118111878999885580771663241414217364 : Int) * 1 * 206597947742956531631884388043630127563040643076130067407231045476411587004721706882005957518351762896166316554251654168695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G019082F03LogY ^ 2) * q11EdgeS003G019082F03LogH1)) = N3.frac (206691205622964977133126907227269425660567573841878662185308157253785900910336064573167118111878999885580771663241414217364) (206597947742956531631884388043630127563040643076130067407231045476411587004721706882005957518351762896166316554251654168695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (206597947742956531631884388043630127563040643076130067407231045476411587004721706882005957518351762896166316554251654168695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (206597947742956531631884388043630127563040643076130067407231045476411587004721706882005957518351762896166316554251654168695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (206691205622964977133126907227269425660567573841878662185308157253785900910336064573167118111878999885580771663241414217364 : Int) * 206597947742956531631884388043630127563040643076130067407231045476411587004721706882005957518351762896166316554251654168695 = (206691205622964977133126907227269425660567573841878662185308157253785900910336064573167118111878999885580771663241414217364 : Int) * 206597947742956531631884388043630127563040643076130067407231045476411587004721706882005957518351762896166316554251654168695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G019082F03LogY ^ 2) * q11EdgeS003G019082F03LogH1)) = q11EdgeS003G019082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082F03LogY ^ 2) 0 5 q11EdgeS003G019082F03LogH1 q11EdgeS003G019082F03LogH0 q11EdgeS003G019082F03LogH1_exact hBridge32
theorem q11EdgeS003G019082F03LogP0_exact : (q11EdgeS003G019082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G019082F03LogP0 := by
  have hBridge1 : q11EdgeS003G019082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G019082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G019082F03LogP1_exact : (q11EdgeS003G019082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G019082F03LogP1 := by
  have hBridge1 : q11EdgeS003G019082F03LogP1 = N3.frac (1763115122026509149889) (1303024743477811885549249) := rfl
  have hBridge2 : q11EdgeS003G019082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G019082F03LogY = N3.frac (41989464417) (1141501092193) := rfl
  have hInt4 : (1141501092193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1141501092193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1303024743477811885549249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (41989464417 : Int) * (41989464417 : Int) * (1303024743477811885549249 : Int) = (1763115122026509149889 : Int) * 1141501092193 * 1141501092193 := rfl
  have hBridge8 : (q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogY) = N3.frac (1763115122026509149889) (1303024743477811885549249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F03LogY ^ 2) = (q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogY) := pow_two q11EdgeS003G019082F03LogY
  have hBridge10 : (q11EdgeS003G019082F03LogY ^ 2) = N3.frac (1763115122026509149889) (1303024743477811885549249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1303024743477811885549249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1303024743477811885549249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1763115122026509149889 : Int) * (1303024743477811885549249 : Int) = (1763115122026509149889 : Int) * 1 * 1303024743477811885549249 := rfl
  have hBridge15 : (q11EdgeS003G019082F03LogP0 * (q11EdgeS003G019082F03LogY ^ 2)) = N3.frac (1763115122026509149889) (1303024743477811885549249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1303024743477811885549249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1303024743477811885549249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1763115122026509149889 : Int) * 1303024743477811885549249 = (1763115122026509149889 : Int) * 1303024743477811885549249 := rfl
  have hBridge19 : (q11EdgeS003G019082F03LogP0 * (q11EdgeS003G019082F03LogY ^ 2)) = q11EdgeS003G019082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F03LogY ^ 2) 0 q11EdgeS003G019082F03LogP0 q11EdgeS003G019082F03LogP1 q11EdgeS003G019082F03LogP0_exact hBridge19
theorem q11EdgeS003G019082F03LogP2_exact : (q11EdgeS003G019082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G019082F03LogP2 := by
  have hBridge1 : q11EdgeS003G019082F03LogP2 = N3.frac (3108574933518552250082023777943837468712321) (1697873482115417467968615382108142625350404464001) := rfl
  have hBridge2 : q11EdgeS003G019082F03LogP1 = N3.frac (1763115122026509149889) (1303024743477811885549249) := rfl
  have hBridge3 : q11EdgeS003G019082F03LogY = N3.frac (41989464417) (1141501092193) := rfl
  have hInt4 : (1141501092193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1141501092193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1303024743477811885549249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (41989464417 : Int) * (41989464417 : Int) * (1303024743477811885549249 : Int) = (1763115122026509149889 : Int) * 1141501092193 * 1141501092193 := rfl
  have hBridge8 : (q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogY) = N3.frac (1763115122026509149889) (1303024743477811885549249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F03LogY ^ 2) = (q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogY) := pow_two q11EdgeS003G019082F03LogY
  have hBridge10 : (q11EdgeS003G019082F03LogY ^ 2) = N3.frac (1763115122026509149889) (1303024743477811885549249) := hBridge9.trans hBridge8
  have hInt11 : (1303024743477811885549249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1303024743477811885549249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1697873482115417467968615382108142625350404464001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1763115122026509149889 : Int) * (1763115122026509149889 : Int) * (1697873482115417467968615382108142625350404464001 : Int) = (3108574933518552250082023777943837468712321 : Int) * 1303024743477811885549249 * 1303024743477811885549249 := rfl
  have hBridge15 : (q11EdgeS003G019082F03LogP1 * (q11EdgeS003G019082F03LogY ^ 2)) = N3.frac (3108574933518552250082023777943837468712321) (1697873482115417467968615382108142625350404464001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1697873482115417467968615382108142625350404464001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1697873482115417467968615382108142625350404464001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3108574933518552250082023777943837468712321 : Int) * 1697873482115417467968615382108142625350404464001 = (3108574933518552250082023777943837468712321 : Int) * 1697873482115417467968615382108142625350404464001 := rfl
  have hBridge19 : (q11EdgeS003G019082F03LogP1 * (q11EdgeS003G019082F03LogY ^ 2)) = q11EdgeS003G019082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F03LogY ^ 2) 1 q11EdgeS003G019082F03LogP1 q11EdgeS003G019082F03LogP2 q11EdgeS003G019082F03LogP1_exact hBridge19
theorem q11EdgeS003G019082F03LogP3_exact : (q11EdgeS003G019082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G019082F03LogP3 := by
  have hBridge1 : q11EdgeS003G019082F03LogP3 = N3.frac (5480775473239109818520573375016052488670870262500111265210082369) (2212371158491221072451152510447731508033936993325996548030816753333085249) := rfl
  have hBridge2 : q11EdgeS003G019082F03LogP2 = N3.frac (3108574933518552250082023777943837468712321) (1697873482115417467968615382108142625350404464001) := rfl
  have hBridge3 : q11EdgeS003G019082F03LogY = N3.frac (41989464417) (1141501092193) := rfl
  have hInt4 : (1141501092193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1141501092193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1303024743477811885549249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (41989464417 : Int) * (41989464417 : Int) * (1303024743477811885549249 : Int) = (1763115122026509149889 : Int) * 1141501092193 * 1141501092193 := rfl
  have hBridge8 : (q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogY) = N3.frac (1763115122026509149889) (1303024743477811885549249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F03LogY ^ 2) = (q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogY) := pow_two q11EdgeS003G019082F03LogY
  have hBridge10 : (q11EdgeS003G019082F03LogY ^ 2) = N3.frac (1763115122026509149889) (1303024743477811885549249) := hBridge9.trans hBridge8
  have hInt11 : (1697873482115417467968615382108142625350404464001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1303024743477811885549249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2212371158491221072451152510447731508033936993325996548030816753333085249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3108574933518552250082023777943837468712321 : Int) * (1763115122026509149889 : Int) * (2212371158491221072451152510447731508033936993325996548030816753333085249 : Int) = (5480775473239109818520573375016052488670870262500111265210082369 : Int) * 1697873482115417467968615382108142625350404464001 * 1303024743477811885549249 := rfl
  have hBridge15 : (q11EdgeS003G019082F03LogP2 * (q11EdgeS003G019082F03LogY ^ 2)) = N3.frac (5480775473239109818520573375016052488670870262500111265210082369) (2212371158491221072451152510447731508033936993325996548030816753333085249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2212371158491221072451152510447731508033936993325996548030816753333085249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2212371158491221072451152510447731508033936993325996548030816753333085249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5480775473239109818520573375016052488670870262500111265210082369 : Int) * 2212371158491221072451152510447731508033936993325996548030816753333085249 = (5480775473239109818520573375016052488670870262500111265210082369 : Int) * 2212371158491221072451152510447731508033936993325996548030816753333085249 := rfl
  have hBridge19 : (q11EdgeS003G019082F03LogP2 * (q11EdgeS003G019082F03LogY ^ 2)) = q11EdgeS003G019082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F03LogY ^ 2) 2 q11EdgeS003G019082F03LogP2 q11EdgeS003G019082F03LogP3 q11EdgeS003G019082F03LogP2_exact hBridge19
theorem q11EdgeS003G019082F03LogP4_exact : (q11EdgeS003G019082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G019082F03LogP4 := by
  have hBridge1 : q11EdgeS003G019082F03LogP4 = N3.frac (9663238117299871541380349056117472603349868183917323272551136957058115522593857207041) (2882774361270732840460314122989711597451159037045293529025200845857345668984355573641828104928001) := rfl
  have hBridge2 : q11EdgeS003G019082F03LogP3 = N3.frac (5480775473239109818520573375016052488670870262500111265210082369) (2212371158491221072451152510447731508033936993325996548030816753333085249) := rfl
  have hBridge3 : q11EdgeS003G019082F03LogY = N3.frac (41989464417) (1141501092193) := rfl
  have hInt4 : (1141501092193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1141501092193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1303024743477811885549249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (41989464417 : Int) * (41989464417 : Int) * (1303024743477811885549249 : Int) = (1763115122026509149889 : Int) * 1141501092193 * 1141501092193 := rfl
  have hBridge8 : (q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogY) = N3.frac (1763115122026509149889) (1303024743477811885549249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F03LogY ^ 2) = (q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogY) := pow_two q11EdgeS003G019082F03LogY
  have hBridge10 : (q11EdgeS003G019082F03LogY ^ 2) = N3.frac (1763115122026509149889) (1303024743477811885549249) := hBridge9.trans hBridge8
  have hInt11 : (2212371158491221072451152510447731508033936993325996548030816753333085249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1303024743477811885549249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2882774361270732840460314122989711597451159037045293529025200845857345668984355573641828104928001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5480775473239109818520573375016052488670870262500111265210082369 : Int) * (1763115122026509149889 : Int) * (2882774361270732840460314122989711597451159037045293529025200845857345668984355573641828104928001 : Int) = (9663238117299871541380349056117472603349868183917323272551136957058115522593857207041 : Int) * 2212371158491221072451152510447731508033936993325996548030816753333085249 * 1303024743477811885549249 := rfl
  have hBridge15 : (q11EdgeS003G019082F03LogP3 * (q11EdgeS003G019082F03LogY ^ 2)) = N3.frac (9663238117299871541380349056117472603349868183917323272551136957058115522593857207041) (2882774361270732840460314122989711597451159037045293529025200845857345668984355573641828104928001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2882774361270732840460314122989711597451159037045293529025200845857345668984355573641828104928001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2882774361270732840460314122989711597451159037045293529025200845857345668984355573641828104928001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9663238117299871541380349056117472603349868183917323272551136957058115522593857207041 : Int) * 2882774361270732840460314122989711597451159037045293529025200845857345668984355573641828104928001 = (9663238117299871541380349056117472603349868183917323272551136957058115522593857207041 : Int) * 2882774361270732840460314122989711597451159037045293529025200845857345668984355573641828104928001 := rfl
  have hBridge19 : (q11EdgeS003G019082F03LogP3 * (q11EdgeS003G019082F03LogY ^ 2)) = q11EdgeS003G019082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F03LogY ^ 2) 3 q11EdgeS003G019082F03LogP3 q11EdgeS003G019082F03LogP4 q11EdgeS003G019082F03LogP3_exact hBridge19
theorem q11EdgeS003G019082F03LogP5_exact : (q11EdgeS003G019082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G019082F03LogP5 := by
  have hBridge1 : q11EdgeS003G019082F03LogP5 = N3.frac (17037401252354377550929742633130039694474618205405362558793293629097954199720183246914990100774112775168449) (3756326322599209666034261600793275046600738965020546680131473554116574309176758306945562863970032052657569391895484621249) := rfl
  have hBridge2 : q11EdgeS003G019082F03LogP4 = N3.frac (9663238117299871541380349056117472603349868183917323272551136957058115522593857207041) (2882774361270732840460314122989711597451159037045293529025200845857345668984355573641828104928001) := rfl
  have hBridge3 : q11EdgeS003G019082F03LogY = N3.frac (41989464417) (1141501092193) := rfl
  have hInt4 : (1141501092193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1141501092193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1303024743477811885549249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (41989464417 : Int) * (41989464417 : Int) * (1303024743477811885549249 : Int) = (1763115122026509149889 : Int) * 1141501092193 * 1141501092193 := rfl
  have hBridge8 : (q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogY) = N3.frac (1763115122026509149889) (1303024743477811885549249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F03LogY ^ 2) = (q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogY) := pow_two q11EdgeS003G019082F03LogY
  have hBridge10 : (q11EdgeS003G019082F03LogY ^ 2) = N3.frac (1763115122026509149889) (1303024743477811885549249) := hBridge9.trans hBridge8
  have hInt11 : (2882774361270732840460314122989711597451159037045293529025200845857345668984355573641828104928001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1303024743477811885549249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3756326322599209666034261600793275046600738965020546680131473554116574309176758306945562863970032052657569391895484621249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9663238117299871541380349056117472603349868183917323272551136957058115522593857207041 : Int) * (1763115122026509149889 : Int) * (3756326322599209666034261600793275046600738965020546680131473554116574309176758306945562863970032052657569391895484621249 : Int) = (17037401252354377550929742633130039694474618205405362558793293629097954199720183246914990100774112775168449 : Int) * 2882774361270732840460314122989711597451159037045293529025200845857345668984355573641828104928001 * 1303024743477811885549249 := rfl
  have hBridge15 : (q11EdgeS003G019082F03LogP4 * (q11EdgeS003G019082F03LogY ^ 2)) = N3.frac (17037401252354377550929742633130039694474618205405362558793293629097954199720183246914990100774112775168449) (3756326322599209666034261600793275046600738965020546680131473554116574309176758306945562863970032052657569391895484621249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3756326322599209666034261600793275046600738965020546680131473554116574309176758306945562863970032052657569391895484621249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3756326322599209666034261600793275046600738965020546680131473554116574309176758306945562863970032052657569391895484621249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17037401252354377550929742633130039694474618205405362558793293629097954199720183246914990100774112775168449 : Int) * 3756326322599209666034261600793275046600738965020546680131473554116574309176758306945562863970032052657569391895484621249 = (17037401252354377550929742633130039694474618205405362558793293629097954199720183246914990100774112775168449 : Int) * 3756326322599209666034261600793275046600738965020546680131473554116574309176758306945562863970032052657569391895484621249 := rfl
  have hBridge19 : (q11EdgeS003G019082F03LogP4 * (q11EdgeS003G019082F03LogY ^ 2)) = q11EdgeS003G019082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F03LogY ^ 2) 4 q11EdgeS003G019082F03LogP4 q11EdgeS003G019082F03LogP5 q11EdgeS003G019082F03LogP4_exact hBridge19
theorem q11EdgeS003G019082F03LogP6_exact : (q11EdgeS003G019082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G019082F03LogP6 := by
  have hBridge1 : q11EdgeS003G019082F03LogP6 = N3.frac (30038899788059388186459252904682564456558296962616044286414209015724302264571809690990518274706158309455250699673708171764652161) (4894586142923787630026814497967770133643045308819851280937642282826727501491069633016151173386988282866954879942688757013433124803698777101392001) := rfl
  have hBridge2 : q11EdgeS003G019082F03LogP5 = N3.frac (17037401252354377550929742633130039694474618205405362558793293629097954199720183246914990100774112775168449) (3756326322599209666034261600793275046600738965020546680131473554116574309176758306945562863970032052657569391895484621249) := rfl
  have hBridge3 : q11EdgeS003G019082F03LogY = N3.frac (41989464417) (1141501092193) := rfl
  have hInt4 : (1141501092193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1141501092193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1303024743477811885549249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (41989464417 : Int) * (41989464417 : Int) * (1303024743477811885549249 : Int) = (1763115122026509149889 : Int) * 1141501092193 * 1141501092193 := rfl
  have hBridge8 : (q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogY) = N3.frac (1763115122026509149889) (1303024743477811885549249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F03LogY ^ 2) = (q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogY) := pow_two q11EdgeS003G019082F03LogY
  have hBridge10 : (q11EdgeS003G019082F03LogY ^ 2) = N3.frac (1763115122026509149889) (1303024743477811885549249) := hBridge9.trans hBridge8
  have hInt11 : (3756326322599209666034261600793275046600738965020546680131473554116574309176758306945562863970032052657569391895484621249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1303024743477811885549249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4894586142923787630026814497967770133643045308819851280937642282826727501491069633016151173386988282866954879942688757013433124803698777101392001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17037401252354377550929742633130039694474618205405362558793293629097954199720183246914990100774112775168449 : Int) * (1763115122026509149889 : Int) * (4894586142923787630026814497967770133643045308819851280937642282826727501491069633016151173386988282866954879942688757013433124803698777101392001 : Int) = (30038899788059388186459252904682564456558296962616044286414209015724302264571809690990518274706158309455250699673708171764652161 : Int) * 3756326322599209666034261600793275046600738965020546680131473554116574309176758306945562863970032052657569391895484621249 * 1303024743477811885549249 := rfl
  have hBridge15 : (q11EdgeS003G019082F03LogP5 * (q11EdgeS003G019082F03LogY ^ 2)) = N3.frac (30038899788059388186459252904682564456558296962616044286414209015724302264571809690990518274706158309455250699673708171764652161) (4894586142923787630026814497967770133643045308819851280937642282826727501491069633016151173386988282866954879942688757013433124803698777101392001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4894586142923787630026814497967770133643045308819851280937642282826727501491069633016151173386988282866954879942688757013433124803698777101392001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4894586142923787630026814497967770133643045308819851280937642282826727501491069633016151173386988282866954879942688757013433124803698777101392001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30038899788059388186459252904682564456558296962616044286414209015724302264571809690990518274706158309455250699673708171764652161 : Int) * 4894586142923787630026814497967770133643045308819851280937642282826727501491069633016151173386988282866954879942688757013433124803698777101392001 = (30038899788059388186459252904682564456558296962616044286414209015724302264571809690990518274706158309455250699673708171764652161 : Int) * 4894586142923787630026814497967770133643045308819851280937642282826727501491069633016151173386988282866954879942688757013433124803698777101392001 := rfl
  have hBridge19 : (q11EdgeS003G019082F03LogP5 * (q11EdgeS003G019082F03LogY ^ 2)) = q11EdgeS003G019082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F03LogY ^ 2) 5 q11EdgeS003G019082F03LogP5 q11EdgeS003G019082F03LogP6 q11EdgeS003G019082F03LogP5_exact hBridge19
def q11EdgeS003G019082F03LogPositive : QI := ⟨((486442906177 : Rat) / 137438953472), ((1945771624709 : Rat) / 549755813888)⟩
theorem q11EdgeS003G019082F03LogPositive_exact : logPos q11EdgeS003G019082F03LogArgument q11EdgeS003G019082F03LogK = q11EdgeS003G019082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G019082F03LogArgument q11EdgeS003G019082F03LogK q11EdgeS003G019082F03LogDown q11EdgeS003G019082F03LogUp q11EdgeS003G019082F03LogY q11EdgeS003G019082F03LogH0 q11EdgeS003G019082F03LogP6 q11EdgeS003G019082F03LogPositive
    q11EdgeS003G019082F03LogDown_exact q11EdgeS003G019082F03LogUp_exact q11EdgeS003G019082F03LogY_exact q11EdgeS003G019082F03LogH0_exact q11EdgeS003G019082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082F03LogDown = N3.frac (591745278305) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G019082F03LogUp = N3.frac (1183490556611) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G019082F03LogY = N3.frac (41989464417) (1141501092193) := rfl
  have hBridge7 : q11EdgeS003G019082F03LogH0 = N3.frac (206691205622964977133126907227269425660567573841878662185308157253785900910336064573167118111878999885580771663241414217364) (206597947742956531631884388043630127563040643076130067407231045476411587004721706882005957518351762896166316554251654168695) := rfl
  have hBridge8 : q11EdgeS003G019082F03LogP6 = N3.frac (30038899788059388186459252904682564456558296962616044286414209015724302264571809690990518274706158309455250699673708171764652161) (4894586142923787630026814497967770133643045308819851280937642282826727501491069633016151173386988282866954879942688757013433124803698777101392001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (591745278305 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 591745278304 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G019082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1141501092193 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1141501092192 rfl
  have hInt15 : (0 : Int) * 1141501092193 ≤ (41989464417 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41989464417 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G019082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1141501092193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (206597947742956531631884388043630127563040643076130067407231045476411587004721706882005957518351762896166316554251654168695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (235831782993417220080719181574509221149730807531451555193080950117221078584290273853825005085931297187140823199256039571342263969498135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41989464417 : Int) * (206691205622964977133126907227269425660567573841878662185308157253785900910336064573167118111878999885580771663241414217364 : Int) * (235831782993417220080719181574509221149730807531451555193080950117221078584290273853825005085931297187140823199256039571342263969498135 : Int) = (8678853023812318225368650942964689680846428861857584070261560329187683524810844090906814998953179490705140883133077269160763581536788 : Int) * 1141501092193 * 206597947742956531631884388043630127563040643076130067407231045476411587004721706882005957518351762896166316554251654168695 := rfl
  have hBridge21 : (q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogH0) = N3.frac (8678853023812318225368650942964689680846428861857584070261560329187683524810844090906814998953179490705140883133077269160763581536788) (235831782993417220080719181574509221149730807531451555193080950117221078584290273853825005085931297187140823199256039571342263969498135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (235831782993417220080719181574509221149730807531451555193080950117221078584290273853825005085931297187140823199256039571342263969498135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (235831782993417220080719181574509221149730807531451555193080950117221078584290273853825005085931297187140823199256039571342263969498135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (8678853023812318225368650942964689680846428861857584070261560329187683524810844090906814998953179490705140883133077269160763581536788 : Int) * (235831782993417220080719181574509221149730807531451555193080950117221078584290273853825005085931297187140823199256039571342263969498135 : Int) = (17357706047624636450737301885929379361692857723715168140523120658375367049621688181813629997906358981410281766266154538321527163073576 : Int) * 1 * 235831782993417220080719181574509221149730807531451555193080950117221078584290273853825005085931297187140823199256039571342263969498135 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogH0)) = N3.frac (17357706047624636450737301885929379361692857723715168140523120658375367049621688181813629997906358981410281766266154538321527163073576) (235831782993417220080719181574509221149730807531451555193080950117221078584290273853825005085931297187140823199256039571342263969498135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1141501092193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4894586142923787630026814497967770133643045308819851280937642282826727501491069633016151173386988282866954879942688757013433124803698777101392001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5587175427980226778035991751306816586466301794016445213070148746973047250324046022123752257230445639947522624762630405375895500735987032787417427842133748193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41989464417 : Int) * (30038899788059388186459252904682564456558296962616044286414209015724302264571809690990518274706158309455250699673708171764652161 : Int) * (5587175427980226778035991751306816586466301794016445213070148746973047250324046022123752257230445639947522624762630405375895500735987032787417427842133748193 : Int) = (1261317313776548521738120961061572432928963552597885570797685585988956183420390522761142132580162465465640123907763522788753986012691655137 : Int) * 1141501092193 * 4894586142923787630026814497967770133643045308819851280937642282826727501491069633016151173386988282866954879942688757013433124803698777101392001 := rfl
  have hBridge31 : (q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogP6) = N3.frac (1261317313776548521738120961061572432928963552597885570797685585988956183420390522761142132580162465465640123907763522788753986012691655137) (5587175427980226778035991751306816586466301794016445213070148746973047250324046022123752257230445639947522624762630405375895500735987032787417427842133748193) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1141501092193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1141501092193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1303024743477811885549249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (41989464417 : Int) * (41989464417 : Int) * (1303024743477811885549249 : Int) = (1763115122026509149889 : Int) * 1141501092193 * 1141501092193 := rfl
  have hBridge36 : (q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogY) = N3.frac (1763115122026509149889) (1303024743477811885549249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G019082F03LogY ^ 2) = (q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogY) := pow_two q11EdgeS003G019082F03LogY
  have hBridge38 : (q11EdgeS003G019082F03LogY ^ 2) = N3.frac (1763115122026509149889) (1303024743477811885549249) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1303024743477811885549249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1303024743477811885549249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1303024743477811885549249 - (1763115122026509149889 : Int) * 1) * (1303024743477811885549249 : Int) = (1301261628355785376399360 : Int) * 1 * 1303024743477811885549249 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G019082F03LogY ^ 2)) = N3.frac (1301261628355785376399360) (1303024743477811885549249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (5587175427980226778035991751306816586466301794016445213070148746973047250324046022123752257230445639947522624762630405375895500735987032787417427842133748193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1303024743477811885549249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5579615453746587359358473920982145414411741636108208038698145275840680783132928195229906052088645489324622203137022644236193612184921157588257691475137003520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1301261628355785376399360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1261317313776548521738120961061572432928963552597885570797685585988956183420390522761142132580162465465640123907763522788753986012691655137 : Int) * 1303024743477811885549249 * (5579615453746587359358473920982145414411741636108208038698145275840680783132928195229906052088645489324622203137022644236193612184921157588257691475137003520 : Int) = (1261317313776548521738120961061572432928963552597885570797685585988956183420390522761142132580162465465640123907763522788753986012691655137 : Int) * 5587175427980226778035991751306816586466301794016445213070148746973047250324046022123752257230445639947522624762630405375895500735987032787417427842133748193 * (1301261628355785376399360 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogP6) / ((1 : Rat) - (q11EdgeS003G019082F03LogY ^ 2))) = N3.frac (1261317313776548521738120961061572432928963552597885570797685585988956183420390522761142132580162465465640123907763522788753986012691655137) (5579615453746587359358473920982145414411741636108208038698145275840680783132928195229906052088645489324622203137022644236193612184921157588257691475137003520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5579615453746587359358473920982145414411741636108208038698145275840680783132928195229906052088645489324622203137022644236193612184921157588257691475137003520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2789807726873293679679236960491072707205870818054104019349072637920340391566464097614953026044322744662311101568511322118096806092460578794128845737568501760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1261317313776548521738120961061572432928963552597885570797685585988956183420390522761142132580162465465640123907763522788753986012691655137 : Int) * (2789807726873293679679236960491072707205870818054104019349072637920340391566464097614953026044322744662311101568511322118096806092460578794128845737568501760 : Int) = (1261317313776548521738120961061572432928963552597885570797685585988956183420390522761142132580162465465640123907763522788753986012691655137 : Int) * 1 * 5579615453746587359358473920982145414411741636108208038698145275840680783132928195229906052088645489324622203137022644236193612184921157588257691475137003520 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogP6) / ((1 : Rat) - (q11EdgeS003G019082F03LogY ^ 2)))) = N3.frac (1261317313776548521738120961061572432928963552597885570797685585988956183420390522761142132580162465465640123907763522788753986012691655137) (2789807726873293679679236960491072707205870818054104019349072637920340391566464097614953026044322744662311101568511322118096806092460578794128845737568501760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS003G019082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G019082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G019082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G019082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1183490556611 : Int) * 549755813888 - (591745278305 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G019082F03LogUp - q11EdgeS003G019082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1183490556610 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (591745278305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1183490556610 : Int) = (1 : Int) * 1099511627776 * (591745278305 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G019082F03LogUp - q11EdgeS003G019082F03LogDown) / q11EdgeS003G019082F03LogDown) = N3.frac (1) (1183490556610) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (235831782993417220080719181574509221149730807531451555193080950117221078584290273853825005085931297187140823199256039571342263969498135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2789807726873293679679236960491072707205870818054104019349072637920340391566464097614953026044322744662311101568511322118096806092460578794128845737568501760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (30687884995606230476471606565401799779264578998595144212839799017123744307231105073764483286487550191285422117253624543299064867017066366735417303113253519360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((17357706047624636450737301885929379361692857723715168140523120658375367049621688181813629997906358981410281766266154538321527163073576 : Int) * 2789807726873293679679236960491072707205870818054104019349072637920340391566464097614953026044322744662311101568511322118096806092460578794128845737568501760 - (1261317313776548521738120961061572432928963552597885570797685585988956183420390522761142132580162465465640123907763522788753986012691655137 : Int) * 235831782993417220080719181574509221149730807531451555193080950117221078584290273853825005085931297187140823199256039571342263969498135) * (30687884995606230476471606565401799779264578998595144212839799017123744307231105073764483286487550191285422117253624543299064867017066366735417303113253519360 : Int) = (2258691683605309780163323741065984833171008538757229660427702284811267804307562126980643355988054387899581482224825816590840322848023790981122017927355724629 : Int) * 235831782993417220080719181574509221149730807531451555193080950117221078584290273853825005085931297187140823199256039571342263969498135 * 2789807726873293679679236960491072707205870818054104019349072637920340391566464097614953026044322744662311101568511322118096806092460578794128845737568501760 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogP6) / ((1 : Rat) - (q11EdgeS003G019082F03LogY ^ 2))))) = N3.frac (2258691683605309780163323741065984833171008538757229660427702284811267804307562126980643355988054387899581482224825816590840322848023790981122017927355724629) (30687884995606230476471606565401799779264578998595144212839799017123744307231105073764483286487550191285422117253624543299064867017066366735417303113253519360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G019082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (30687884995606230476471606565401799779264578998595144212839799017123744307231105073764483286487550191285422117253624543299064867017066366735417303113253519360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (585324954902767762689048892314945216737071590396788486725612621633982549805280782199182191591025356126507227273056498399716660824147536596973749220147200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2258691683605309780163323741065984833171008538757229660427702284811267804307562126980643355988054387899581482224825816590840322848023790981122017927355724629 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 30687884995606230476471606565401799779264578998595144212839799017123744307231105073764483286487550191285422117253624543299064867017066366735417303113253519360) * (585324954902767762689048892314945216737071590396788486725612621633982549805280782199182191591025356126507227273056498399716660824147536596973749220147200000000000000000000 : Int) = (2071662835957848573727327117798981583331591276058567151354347703172747307143712425522783821720073757230306964789064177006887323660078002271685590544024971052134115609321537 : Int) * 30687884995606230476471606565401799779264578998595144212839799017123744307231105073764483286487550191285422117253624543299064867017066366735417303113253519360 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogP6) / ((1 : Rat) - (q11EdgeS003G019082F03LogY ^ 2))))) + ((q11EdgeS003G019082F03LogK : Rat) * L2.lo)) = N3.frac (2071662835957848573727327117798981583331591276058567151354347703172747307143712425522783821720073757230306964789064177006887323660078002271685590544024971052134115609321537) (585324954902767762689048892314945216737071590396788486725612621633982549805280782199182191591025356126507227273056498399716660824147536596973749220147200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (235831782993417220080719181574509221149730807531451555193080950117221078584290273853825005085931297187140823199256039571342263969498135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2789807726873293679679236960491072707205870818054104019349072637920340391566464097614953026044322744662311101568511322118096806092460578794128845737568501760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (30687884995606230476471606565401799779264578998595144212839799017123744307231105073764483286487550191285422117253624543299064867017066366735417303113253519360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((17357706047624636450737301885929379361692857723715168140523120658375367049621688181813629997906358981410281766266154538321527163073576 : Int) * 2789807726873293679679236960491072707205870818054104019349072637920340391566464097614953026044322744662311101568511322118096806092460578794128845737568501760 + (1261317313776548521738120961061572432928963552597885570797685585988956183420390522761142132580162465465640123907763522788753986012691655137 : Int) * 235831782993417220080719181574509221149730807531451555193080950117221078584290273853825005085931297187140823199256039571342263969498135) * (30687884995606230476471606565401799779264578998595144212839799017123744307231105073764483286487550191285422117253624543299064867017066366735417303113253519360 : Int) = (2258691683605309807912304644150052311409669682111823184864900441964750361856645018737679391236645888644708398988400056834923048818821292333709710206572137643 : Int) * 235831782993417220080719181574509221149730807531451555193080950117221078584290273853825005085931297187140823199256039571342263969498135 * 2789807726873293679679236960491072707205870818054104019349072637920340391566464097614953026044322744662311101568511322118096806092460578794128845737568501760 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogP6) / ((1 : Rat) - (q11EdgeS003G019082F03LogY ^ 2))))) = N3.frac (2258691683605309807912304644150052311409669682111823184864900441964750361856645018737679391236645888644708398988400056834923048818821292333709710206572137643) (30687884995606230476471606565401799779264578998595144212839799017123744307231105073764483286487550191285422117253624543299064867017066366735417303113253519360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (30687884995606230476471606565401799779264578998595144212839799017123744307231105073764483286487550191285422117253624543299064867017066366735417303113253519360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1183490556610 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (30687884995606230476471606565401799779264578998595144212839799017123744307231105073764483286487550191285422117253624543299064867017066366735417303113253519360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2258691683605309807912304644150052311409669682111823184864900441964750361856645018737679391236645888644708398988400056834923048818821292333709710206572137643 : Int) * 1183490556610 + (1 : Int) * 30687884995606230476471606565401799779264578998595144212839799017123744307231105073764483286487550191285422117253624543299064867017066366735417303113253519360) * (30687884995606230476471606565401799779264578998595144212839799017123744307231105073764483286487550191285422117253624543299064867017066366735417303113253519360 : Int) = (2258691683631239786672345500304418349554243196149289433506212567941393476000237259350066532499316283047296778921113698496038512024949852527542507169336757419 : Int) * 30687884995606230476471606565401799779264578998595144212839799017123744307231105073764483286487550191285422117253624543299064867017066366735417303113253519360 * 1183490556610 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogP6) / ((1 : Rat) - (q11EdgeS003G019082F03LogY ^ 2))))) + ((q11EdgeS003G019082F03LogUp - q11EdgeS003G019082F03LogDown) / q11EdgeS003G019082F03LogDown)) = N3.frac (2258691683631239786672345500304418349554243196149289433506212567941393476000237259350066532499316283047296778921113698496038512024949852527542507169336757419) (30687884995606230476471606565401799779264578998595144212839799017123744307231105073764483286487550191285422117253624543299064867017066366735417303113253519360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G019082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (30687884995606230476471606565401799779264578998595144212839799017123744307231105073764483286487550191285422117253624543299064867017066366735417303113253519360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (585324954902767762689048892314945216737071590396788486725612621633982549805280782199182191591025356126507227273056498399716660824147536596973749220147200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2258691683631239786672345500304418349554243196149289433506212567941393476000237259350066532499316283047296778921113698496038512024949852527542507169336757419 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 30687884995606230476471606565401799779264578998595144212839799017123744307231105073764483286487550191285422117253624543299064867017066366735417303113253519360) * (585324954902767762689048892314945216737071590396788486725612621633982549805280782199182191591025356126507227273056498399716660824147536596973749220147200000000000000000000 : Int) = (2071662835958343149354891761357797819231813914955872997987778816952255924406683810094909102063080223533494100735885878683477772035077891345303827344735007608829616679641023 : Int) * 30687884995606230476471606565401799779264578998595144212839799017123744307231105073764483286487550191285422117253624543299064867017066366735417303113253519360 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogP6) / ((1 : Rat) - (q11EdgeS003G019082F03LogY ^ 2))))) + ((q11EdgeS003G019082F03LogUp - q11EdgeS003G019082F03LogDown) / q11EdgeS003G019082F03LogDown)) + ((q11EdgeS003G019082F03LogK : Rat) * L2.hi)) = N3.frac (2071662835958343149354891761357797819231813914955872997987778816952255924406683810094909102063080223533494100735885878683477772035077891345303827344735007608829616679641023) (585324954902767762689048892314945216737071590396788486725612621633982549805280782199182191591025356126507227273056498399716660824147536596973749220147200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (585324954902767762689048892314945216737071590396788486725612621633982549805280782199182191591025356126507227273056498399716660824147536596973749220147200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3891543249416 : Int) * 585324954902767762689048892314945216737071590396788486725612621633982549805280782199182191591025356126507227273056498399716660824147536596973749220147200000000000000000000 ≤ (2071662835957848573727327117798981583331591276058567151354347703172747307143712425522783821720073757230306964789064177006887323660078002271685590544024971052134115609321537 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 468029874899694466987363842953747302538897692774282503383280121220448914529571192457395703278521782575167255984294523196269258092246622120798690489225612267293225844211712 rfl
  have hInt114 : (2071662835957848573727327117798981583331591276058567151354347703172747307143712425522783821720073757230306964789064177006887323660078002271685590544024971052134115609321537 : Int) * 1099511627776 < ((3891543249416 : Int)+1) * 585324954902767762689048892314945216737071590396788486725612621633982549805280782199182191591025356126507227273056498399716660824147536596973749220147200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117295080003073295701685049361197914198173897622505983342332500413533635275709589741786488312503573551339971288761975203447402731900914476175058730921587732706774155788287 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogP6) / ((1 : Rat) - (q11EdgeS003G019082F03LogY ^ 2))))) + ((q11EdgeS003G019082F03LogK : Rat) * L2.lo))) = N3.frac (3891543249416) 1099511627776 := root129_rdn_cert (3891543249416 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (585324954902767762689048892314945216737071590396788486725612621633982549805280782199182191591025356126507227273056498399716660824147536596973749220147200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3891543249418 : Int)-1) * 585324954902767762689048892314945216737071590396788486725612621633982549805280782199182191591025356126507227273056498399716660824147536596973749220147200000000000000000000 < (2071662835958343149354891761357797819231813914955872997987778816952255924406683810094909102063080223533494100735885878683477772035077891345303827344735007608829616679641023 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 426496573318864678317588080949804500584831235223147508329850819815107266130250675997588894398477408081992212781470231286374696421523328271543748301814905670221518075854847 rfl
  have hInt118 : (2071662835958343149354891761357797819231813914955872997987778816952255924406683810094909102063080223533494100735885878683477772035077891345303827344735007608829616679641023 : Int) * 1099511627776 ≤ (3891543249418 : Int) * 585324954902767762689048892314945216737071590396788486725612621633982549805280782199182191591025356126507227273056498399716660824147536596973749220147200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 158828381583903084371460811365140716152240355173640978395761801818875283675030106201593297192547948044515014491586267113341964402624208325430000918332294329778481924145152 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogP6) / ((1 : Rat) - (q11EdgeS003G019082F03LogY ^ 2))))) + ((q11EdgeS003G019082F03LogUp - q11EdgeS003G019082F03LogDown) / q11EdgeS003G019082F03LogDown)) + ((q11EdgeS003G019082F03LogK : Rat) * L2.hi))) = N3.frac (3891543249418) 1099511627776 := root129_rup_cert (3891543249418 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G019082F03LogPositive.lo = N3.frac (486442906177) (137438953472) := rfl
  have hBridge121 : q11EdgeS003G019082F03LogPositive.hi = N3.frac (1945771624709) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3891543249416 : Int) * 137438953472 = (486442906177 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogP6) / ((1 : Rat) - (q11EdgeS003G019082F03LogY ^ 2))))) + ((q11EdgeS003G019082F03LogK : Rat) * L2.lo))) = q11EdgeS003G019082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3891543249418 : Int) * 549755813888 = (1945771624709 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G019082F03LogY * q11EdgeS003G019082F03LogP6) / ((1 : Rat) - (q11EdgeS003G019082F03LogY ^ 2))))) + ((q11EdgeS003G019082F03LogUp - q11EdgeS003G019082F03LogDown) / q11EdgeS003G019082F03LogDown)) + ((q11EdgeS003G019082F03LogK : Rat) * L2.hi))) = q11EdgeS003G019082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G019082F03LogValue : QI := ⟨((486442906177 : Rat) / 137438953472), ((1945771624709 : Rat) / 549755813888)⟩
theorem q11EdgeS003G019082F03LogValue_exact : logI q11EdgeS003G019082F03LogArgument = q11EdgeS003G019082F03LogValue := by
  refine q11LogI082_exact q11EdgeS003G019082F03LogArgument q11EdgeS003G019082F03LogK q11EdgeS003G019082F03LogPositive q11EdgeS003G019082F03LogValue q11EdgeS003G019082F03LogK_exact q11EdgeS003G019082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082F03LogArgument = N3.frac (55776492364794019945091444490036958532956761) (1619333313675035703899554933184694025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1619333313675035703899554933184694025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1619333313675035703899554933184694024999999 rfl
  have hInt7 : (0 : Int) * 1619333313675035703899554933184694025000000 < (55776492364794019945091444490036958532956761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55776492364794019945091444490036958532956760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G019082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G019082F03LogPositive.lo = N3.frac (486442906177) (137438953472) := rfl
  have hBridge10 : q11EdgeS003G019082F03LogPositive.hi = N3.frac (1945771624709) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G019082F03LogValue.lo = N3.frac (486442906177) (137438953472) := rfl
  have hBridge12 : q11EdgeS003G019082F03LogValue.hi = N3.frac (1945771624709) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (486442906177 : Int) * 137438953472 = (486442906177 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS003G019082F03LogPositive.lo = q11EdgeS003G019082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1945771624709 : Int) * 549755813888 = (1945771624709 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G019082F03LogPositive.hi = q11EdgeS003G019082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G019082F03AtanMagnitude : Rat := ((2486157310717388700727 : Rat) / 128101002725000000000)
def q11EdgeS003G019082F03AtanReduced : Rat := ((128101002725000000000 : Rat) / 2486157310717388700727)
def q11EdgeS003G019082F03AtanRatio : Rat := ((128101002725000000000 : Rat) / 2486157310717388700727)
def q11EdgeS003G019082F03AtanDown : Rat := ((28326554683 : Rat) / 549755813888)
def q11EdgeS003G019082F03AtanUp : Rat := ((56653109367 : Rat) / 1099511627776)
def q11EdgeS003G019082F03AtanIndex : Nat := 0
theorem q11EdgeS003G019082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G019082F03AtanArgument = q11EdgeS003G019082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G019082F03AtanArgument = N3.frac (2486157310717388700727) (128101002725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (128101002725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128101002724999999999 rfl
  have hInt5 : (0 : Int) * 128101002725000000000 ≤ (2486157310717388700727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2486157310717388700727 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G019082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G019082F03AtanMagnitude = N3.frac (2486157310717388700727) (128101002725000000000) := rfl
  have hInt8 : (128101002725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (128101002725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2486157310717388700727 : Int) * 128101002725000000000 = (2486157310717388700727 : Int) * 128101002725000000000 := rfl
  have hBridge11 : q11EdgeS003G019082F03AtanArgument = q11EdgeS003G019082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G019082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G019082F03AtanMagnitude = q11EdgeS003G019082F03AtanReduced := by
  have hBridge1 : q11EdgeS003G019082F03AtanMagnitude = N3.frac (2486157310717388700727) (128101002725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (128101002725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128101002724999999999 rfl
  have hInt5 : (1 : Int) * 128101002725000000000 < (2486157310717388700727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2358056307992388700726 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G019082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (128101002725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2486157310717388700727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2486157310717388700727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 128101002725000000000 * (2486157310717388700727 : Int) = (128101002725000000000 : Int) * 1 * (2486157310717388700727 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G019082F03AtanMagnitude) = N3.frac (128101002725000000000) (2486157310717388700727) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G019082F03AtanReduced = N3.frac (128101002725000000000) (2486157310717388700727) := rfl
  have hInt14 : (2486157310717388700727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2486157310717388700727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (128101002725000000000 : Int) * 2486157310717388700727 = (128101002725000000000 : Int) * 2486157310717388700727 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G019082F03AtanMagnitude) = q11EdgeS003G019082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G019082F03AtanIndex_exact : atIdx q11EdgeS003G019082F03AtanReduced = q11EdgeS003G019082F03AtanIndex := by
  have hBridge1 : q11EdgeS003G019082F03AtanReduced = N3.frac (128101002725000000000) (2486157310717388700727) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2486157310717388700727 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2486157310717388700726 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (128101002725000000000 : Int) * 8 < (1 : Int) * 2486157310717388700727 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1461349288917388700726 rfl
  have hBridge13 : q11EdgeS003G019082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G019082F03AtanIndex]
theorem q11EdgeS003G019082F03AtanRatio_exact : (q11EdgeS003G019082F03AtanReduced - (q11EdgeS003G019082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G019082F03AtanReduced * ((q11EdgeS003G019082F03AtanIndex : Rat) / 4)) = q11EdgeS003G019082F03AtanRatio := by
  have hBridge1 : q11EdgeS003G019082F03AtanReduced = N3.frac (128101002725000000000) (2486157310717388700727) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G019082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G019082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G019082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G019082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2486157310717388700727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2486157310717388700727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((128101002725000000000 : Int) * 1 - (0 : Int) * 2486157310717388700727) * (2486157310717388700727 : Int) = (128101002725000000000 : Int) * 2486157310717388700727 * 1 := rfl
  have hBridge16 : (q11EdgeS003G019082F03AtanReduced - ((q11EdgeS003G019082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (128101002725000000000) (2486157310717388700727) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2486157310717388700727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (128101002725000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2486157310717388700727 * 1 := rfl
  have hBridge22 : (q11EdgeS003G019082F03AtanReduced * ((q11EdgeS003G019082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G019082F03AtanReduced * ((q11EdgeS003G019082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2486157310717388700727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2486157310717388700727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (128101002725000000000 : Int) * 1 * (2486157310717388700727 : Int) = (128101002725000000000 : Int) * 2486157310717388700727 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G019082F03AtanReduced - ((q11EdgeS003G019082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G019082F03AtanReduced * ((q11EdgeS003G019082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (128101002725000000000) (2486157310717388700727) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G019082F03AtanRatio = N3.frac (128101002725000000000) (2486157310717388700727) := rfl
  have hInt35 : (2486157310717388700727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2486157310717388700727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (128101002725000000000 : Int) * 2486157310717388700727 = (128101002725000000000 : Int) * 2486157310717388700727 := rfl
  have hBridge38 : ((q11EdgeS003G019082F03AtanReduced - ((q11EdgeS003G019082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G019082F03AtanReduced * ((q11EdgeS003G019082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G019082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G019082F03AtanDown_exact : rdn q11EdgeS003G019082F03AtanRatio = q11EdgeS003G019082F03AtanDown := by
  have hBridge1 : q11EdgeS003G019082F03AtanRatio = N3.frac (128101002725000000000) (2486157310717388700727) := rfl
  have hInt2 : 0 < (2486157310717388700727 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (56653109366 : Int) * 2486157310717388700727 ≤ (128101002725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 749895709380625290918 rfl
  have hInt4 : (128101002725000000000 : Int) * 1099511627776 < ((56653109366 : Int)+1) * 2486157310717388700727 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1736261601336763409808 rfl
  have hBridge5 : (rdn q11EdgeS003G019082F03AtanRatio) = N3.frac (56653109366) 1099511627776 := root129_rdn_cert (56653109366 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G019082F03AtanDown = N3.frac (28326554683) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56653109366 : Int) * 549755813888 = (28326554683 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G019082F03AtanRatio) = q11EdgeS003G019082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G019082F03AtanUp_exact : rup q11EdgeS003G019082F03AtanRatio = q11EdgeS003G019082F03AtanUp := by
  have hBridge1 : q11EdgeS003G019082F03AtanRatio = N3.frac (128101002725000000000) (2486157310717388700727) := rfl
  have hInt2 : 0 < (2486157310717388700727 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((56653109367 : Int)-1) * 2486157310717388700727 < (128101002725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 749895709380625290917 rfl
  have hInt4 : (128101002725000000000 : Int) * 1099511627776 ≤ (56653109367 : Int) * 2486157310717388700727 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1736261601336763409809 rfl
  have hBridge5 : (rup q11EdgeS003G019082F03AtanRatio) = N3.frac (56653109367) 1099511627776 := root129_rup_cert (56653109367 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G019082F03AtanUp = N3.frac (56653109367) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56653109367 : Int) * 1099511627776 = (56653109367 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G019082F03AtanRatio) = q11EdgeS003G019082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G019082F03AtanH0 : Rat := ((1247152648886129904333727363627968198359971957608655658488967590891984692946907770370236645580965025331093802837486470331 : Rat) / (495 * 2 ^ 390))
def q11EdgeS003G019082F03AtanH1 : Rat := ((1374521528970051627577100785072897108195390785443684136512820706823572950188888842250104864294541 : Rat) / (495 * 2 ^ 312))
def q11EdgeS003G019082F03AtanH2 : Rat := ((2727919318505794857754922075145323039047831054411680956346591176391661291 : Rat) / (495 * 2 ^ 234))
def q11EdgeS003G019082F03AtanH3 : Rat := ((9024408779243604044430368979978463430686585743055 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G019082F03AtanH4 : Rat := ((3317324460638349327367583 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G019082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G019082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G019082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G019082F03AtanP1 : Rat := ((802393700208989230489 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G019082F03AtanP2 : Rat := ((643835650135073283868119537060384367179121 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G019082F03AtanP3 : Rat := ((516609669638341669097204741889389495212730107961029725417420169 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G019082F03AtanP4 : Rat := ((414524344384852491051975304856860918153220172986758711807285308973576905434898332641 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G019082F03AtanP5 : Rat := ((332611722517667138001358907345451679567826049094424868724175513989873050572920626152344086124591741091449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G019082F03AtanP6 : Rat := ((266885550763836518169909027571221118822074140696269789870458458734426283439212524002729797179484267566538171621286647487988561 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G019082F03AtanH6_exact : hsum (-q11EdgeS003G019082F03AtanDown ^ 2) 6 0 = q11EdgeS003G019082F03AtanH6 := by
  have hBridge1 : q11EdgeS003G019082F03AtanDown = N3.frac (28326554683) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28326554683 : Int) * (28326554683 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (802393700208989230489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G019082F03AtanDown * q11EdgeS003G019082F03AtanDown) = N3.frac (802393700208989230489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F03AtanDown ^ 2) = (q11EdgeS003G019082F03AtanDown * q11EdgeS003G019082F03AtanDown) := pow_two q11EdgeS003G019082F03AtanDown
  have hBridge8 : (q11EdgeS003G019082F03AtanDown ^ 2) = N3.frac (802393700208989230489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082F03AtanDown ^ 2)) = N3.frac (-802393700208989230489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (802393700208989230489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G019082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G019082F03AtanH5_exact : hsum (-q11EdgeS003G019082F03AtanDown ^ 2) 5 1 = q11EdgeS003G019082F03AtanH5 := by
  have hBridge1 : q11EdgeS003G019082F03AtanDown = N3.frac (28326554683) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28326554683 : Int) * (28326554683 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (802393700208989230489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G019082F03AtanDown * q11EdgeS003G019082F03AtanDown) = N3.frac (802393700208989230489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F03AtanDown ^ 2) = (q11EdgeS003G019082F03AtanDown * q11EdgeS003G019082F03AtanDown) := pow_two q11EdgeS003G019082F03AtanDown
  have hBridge8 : (q11EdgeS003G019082F03AtanDown ^ 2) = N3.frac (802393700208989230489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082F03AtanDown ^ 2)) = N3.frac (-802393700208989230489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (802393700208989230489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-802393700208989230489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G019082F03AtanDown ^ 2)) * q11EdgeS003G019082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G019082F03AtanDown ^ 2)) * q11EdgeS003G019082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G019082F03AtanDown ^ 2)) * q11EdgeS003G019082F03AtanH6)) = q11EdgeS003G019082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082F03AtanDown ^ 2) 5 0 q11EdgeS003G019082F03AtanH6 q11EdgeS003G019082F03AtanH5 q11EdgeS003G019082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_030c70bd3caf7c9c : q11EdgeS003G019082F03AtanH4 = N3.frac (3317324460638349327367583) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G019082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F03AtanH4_exact : hsum (-q11EdgeS003G019082F03AtanDown ^ 2) 4 2 = q11EdgeS003G019082F03AtanH4 := by
  have hBridge1 : q11EdgeS003G019082F03AtanDown = N3.frac (28326554683) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28326554683 : Int) * (28326554683 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (802393700208989230489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G019082F03AtanDown * q11EdgeS003G019082F03AtanDown) = N3.frac (802393700208989230489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F03AtanDown ^ 2) = (q11EdgeS003G019082F03AtanDown * q11EdgeS003G019082F03AtanDown) := pow_two q11EdgeS003G019082F03AtanDown
  have hBridge8 : (q11EdgeS003G019082F03AtanDown ^ 2) = N3.frac (802393700208989230489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082F03AtanDown ^ 2)) = N3.frac (-802393700208989230489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (802393700208989230489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082F03AtanH4 = N3.frac (3317324460638349327367583) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_030c70bd3caf7c9c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-802393700208989230489 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-802393700208989230489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G019082F03AtanDown ^ 2)) * q11EdgeS003G019082F03AtanH5) = N3.frac (-802393700208989230489) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-802393700208989230489 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3317324460638349327367583 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G019082F03AtanDown ^ 2)) * q11EdgeS003G019082F03AtanH5)) = N3.frac (3317324460638349327367583) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3317324460638349327367583 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3317324460638349327367583 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G019082F03AtanDown ^ 2)) * q11EdgeS003G019082F03AtanH5)) = q11EdgeS003G019082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082F03AtanDown ^ 2) 4 1 q11EdgeS003G019082F03AtanH5 q11EdgeS003G019082F03AtanH4 q11EdgeS003G019082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ab01fb2194345992 : q11EdgeS003G019082F03AtanH3 = N3.frac (9024408779243604044430368979978463430686585743055) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G019082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F03AtanH3_exact : hsum (-q11EdgeS003G019082F03AtanDown ^ 2) 3 3 = q11EdgeS003G019082F03AtanH3 := by
  have hBridge1 : q11EdgeS003G019082F03AtanDown = N3.frac (28326554683) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28326554683 : Int) * (28326554683 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (802393700208989230489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G019082F03AtanDown * q11EdgeS003G019082F03AtanDown) = N3.frac (802393700208989230489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F03AtanDown ^ 2) = (q11EdgeS003G019082F03AtanDown * q11EdgeS003G019082F03AtanDown) := pow_two q11EdgeS003G019082F03AtanDown
  have hBridge8 : (q11EdgeS003G019082F03AtanDown ^ 2) = N3.frac (802393700208989230489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082F03AtanDown ^ 2)) = N3.frac (-802393700208989230489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (802393700208989230489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082F03AtanH3 = N3.frac (9024408779243604044430368979978463430686585743055) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ab01fb2194345992
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082F03AtanH4 = N3.frac (3317324460638349327367583) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_030c70bd3caf7c9c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-802393700208989230489 : Int) * (3317324460638349327367583 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2661800248765394564990131779076821919213838087 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082F03AtanDown ^ 2)) * q11EdgeS003G019082F03AtanH4) = N3.frac (-2661800248765394564990131779076821919213838087) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2661800248765394564990131779076821919213838087 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9024408779243604044430368979978463430686585743055 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G019082F03AtanDown ^ 2)) * q11EdgeS003G019082F03AtanH4)) = N3.frac (9024408779243604044430368979978463430686585743055) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9024408779243604044430368979978463430686585743055 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9024408779243604044430368979978463430686585743055 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G019082F03AtanDown ^ 2)) * q11EdgeS003G019082F03AtanH4)) = q11EdgeS003G019082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082F03AtanDown ^ 2) 3 2 q11EdgeS003G019082F03AtanH4 q11EdgeS003G019082F03AtanH3 q11EdgeS003G019082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8c4d6b7c19a951a5 : q11EdgeS003G019082F03AtanH2 = N3.frac (2727919318505794857754922075145323039047831054411680956346591176391661291) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G019082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F03AtanH2_exact : hsum (-q11EdgeS003G019082F03AtanDown ^ 2) 2 4 = q11EdgeS003G019082F03AtanH2 := by
  have hBridge1 : q11EdgeS003G019082F03AtanDown = N3.frac (28326554683) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28326554683 : Int) * (28326554683 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (802393700208989230489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G019082F03AtanDown * q11EdgeS003G019082F03AtanDown) = N3.frac (802393700208989230489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F03AtanDown ^ 2) = (q11EdgeS003G019082F03AtanDown * q11EdgeS003G019082F03AtanDown) := pow_two q11EdgeS003G019082F03AtanDown
  have hBridge8 : (q11EdgeS003G019082F03AtanDown ^ 2) = N3.frac (802393700208989230489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082F03AtanDown ^ 2)) = N3.frac (-802393700208989230489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (802393700208989230489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082F03AtanH2 = N3.frac (2727919318505794857754922075145323039047831054411680956346591176391661291) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8c4d6b7c19a951a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082F03AtanH3 = N3.frac (9024408779243604044430368979978463430686585743055) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ab01fb2194345992
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-802393700208989230489 : Int) * (9024408779243604044430368979978463430686585743055 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-1034446964653680413848249263275808024561619713558423899553683246571985 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082F03AtanDown ^ 2)) * q11EdgeS003G019082F03AtanH3) = N3.frac (-1034446964653680413848249263275808024561619713558423899553683246571985) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-1034446964653680413848249263275808024561619713558423899553683246571985 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2727919318505794857754922075145323039047831054411680956346591176391661291 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G019082F03AtanDown ^ 2)) * q11EdgeS003G019082F03AtanH3)) = N3.frac (2727919318505794857754922075145323039047831054411680956346591176391661291) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2727919318505794857754922075145323039047831054411680956346591176391661291 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2727919318505794857754922075145323039047831054411680956346591176391661291 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G019082F03AtanDown ^ 2)) * q11EdgeS003G019082F03AtanH3)) = q11EdgeS003G019082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082F03AtanDown ^ 2) 2 3 q11EdgeS003G019082F03AtanH3 q11EdgeS003G019082F03AtanH2 q11EdgeS003G019082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cdb93be6de96f2ba : q11EdgeS003G019082F03AtanH1 = N3.frac (1374521528970051627577100785072897108195390785443684136512820706823572950188888842250104864294541) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G019082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F03AtanH1_exact : hsum (-q11EdgeS003G019082F03AtanDown ^ 2) 1 5 = q11EdgeS003G019082F03AtanH1 := by
  have hBridge1 : q11EdgeS003G019082F03AtanDown = N3.frac (28326554683) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28326554683 : Int) * (28326554683 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (802393700208989230489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G019082F03AtanDown * q11EdgeS003G019082F03AtanDown) = N3.frac (802393700208989230489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F03AtanDown ^ 2) = (q11EdgeS003G019082F03AtanDown * q11EdgeS003G019082F03AtanDown) := pow_two q11EdgeS003G019082F03AtanDown
  have hBridge8 : (q11EdgeS003G019082F03AtanDown ^ 2) = N3.frac (802393700208989230489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082F03AtanDown ^ 2)) = N3.frac (-802393700208989230489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (802393700208989230489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082F03AtanH1 = N3.frac (1374521528970051627577100785072897108195390785443684136512820706823572950188888842250104864294541) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cdb93be6de96f2ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082F03AtanH2 = N3.frac (2727919318505794857754922075145323039047831054411680956346591176391661291) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8c4d6b7c19a951a5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-802393700208989230489 : Int) * (2727919318505794857754922075145323039047831054411680956346591176391661291 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-2188865275847448966565548981697028169633613731502219117108454468092107443164637256882418301299 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082F03AtanDown ^ 2)) * q11EdgeS003G019082F03AtanH2) = N3.frac (-2188865275847448966565548981697028169633613731502219117108454468092107443164637256882418301299) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-2188865275847448966565548981697028169633613731502219117108454468092107443164637256882418301299 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1374521528970051627577100785072897108195390785443684136512820706823572950188888842250104864294541 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G019082F03AtanDown ^ 2)) * q11EdgeS003G019082F03AtanH2)) = N3.frac (1374521528970051627577100785072897108195390785443684136512820706823572950188888842250104864294541) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1374521528970051627577100785072897108195390785443684136512820706823572950188888842250104864294541 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1374521528970051627577100785072897108195390785443684136512820706823572950188888842250104864294541 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G019082F03AtanDown ^ 2)) * q11EdgeS003G019082F03AtanH2)) = q11EdgeS003G019082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082F03AtanDown ^ 2) 1 4 q11EdgeS003G019082F03AtanH2 q11EdgeS003G019082F03AtanH1 q11EdgeS003G019082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d1607a8a5c3435d4 : q11EdgeS003G019082F03AtanH0 = N3.frac (1247152648886129904333727363627968198359971957608655658488967590891984692946907770370236645580965025331093802837486470331) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G019082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F03AtanH0_exact : hsum (-q11EdgeS003G019082F03AtanDown ^ 2) 0 6 = q11EdgeS003G019082F03AtanH0 := by
  have hBridge1 : q11EdgeS003G019082F03AtanDown = N3.frac (28326554683) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28326554683 : Int) * (28326554683 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (802393700208989230489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G019082F03AtanDown * q11EdgeS003G019082F03AtanDown) = N3.frac (802393700208989230489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F03AtanDown ^ 2) = (q11EdgeS003G019082F03AtanDown * q11EdgeS003G019082F03AtanDown) := pow_two q11EdgeS003G019082F03AtanDown
  have hBridge8 : (q11EdgeS003G019082F03AtanDown ^ 2) = N3.frac (802393700208989230489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082F03AtanDown ^ 2)) = N3.frac (-802393700208989230489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (802393700208989230489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082F03AtanH0 = N3.frac (1247152648886129904333727363627968198359971957608655658488967590891984692946907770370236645580965025331093802837486470331) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d1607a8a5c3435d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082F03AtanH1 = N3.frac (1374521528970051627577100785072897108195390785443684136512820706823572950188888842250104864294541) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cdb93be6de96f2ba
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-802393700208989230489 : Int) * (1374521528970051627577100785072897108195390785443684136512820706823572950188888842250104864294541 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-1102907415647197111272626744581486984954182479689691951634344154519772774123861799367309373789102169660171895433460549 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082F03AtanDown ^ 2)) * q11EdgeS003G019082F03AtanH1) = N3.frac (-1102907415647197111272626744581486984954182479689691951634344154519772774123861799367309373789102169660171895433460549) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-1102907415647197111272626744581486984954182479689691951634344154519772774123861799367309373789102169660171895433460549 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1247152648886129904333727363627968198359971957608655658488967590891984692946907770370236645580965025331093802837486470331 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G019082F03AtanDown ^ 2)) * q11EdgeS003G019082F03AtanH1)) = N3.frac (1247152648886129904333727363627968198359971957608655658488967590891984692946907770370236645580965025331093802837486470331) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1247152648886129904333727363627968198359971957608655658488967590891984692946907770370236645580965025331093802837486470331 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1247152648886129904333727363627968198359971957608655658488967590891984692946907770370236645580965025331093802837486470331 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G019082F03AtanDown ^ 2)) * q11EdgeS003G019082F03AtanH1)) = q11EdgeS003G019082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082F03AtanDown ^ 2) 0 5 q11EdgeS003G019082F03AtanH1 q11EdgeS003G019082F03AtanH0 q11EdgeS003G019082F03AtanH1_exact hBridge33
theorem q11EdgeS003G019082F03AtanP0_exact : (q11EdgeS003G019082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G019082F03AtanP0 := by
  have hBridge1 : q11EdgeS003G019082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G019082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4892a175c42ee9c6 : q11EdgeS003G019082F03AtanP1 = N3.frac (802393700208989230489) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G019082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F03AtanP1_exact : (q11EdgeS003G019082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G019082F03AtanP1 := by
  have hBridge1 : q11EdgeS003G019082F03AtanP1 = N3.frac (802393700208989230489) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4892a175c42ee9c6
  have hBridge2 : q11EdgeS003G019082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G019082F03AtanDown = N3.frac (28326554683) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28326554683 : Int) * (28326554683 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (802393700208989230489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G019082F03AtanDown * q11EdgeS003G019082F03AtanDown) = N3.frac (802393700208989230489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F03AtanDown ^ 2) = (q11EdgeS003G019082F03AtanDown * q11EdgeS003G019082F03AtanDown) := pow_two q11EdgeS003G019082F03AtanDown
  have hBridge10 : (q11EdgeS003G019082F03AtanDown ^ 2) = N3.frac (802393700208989230489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (802393700208989230489 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (802393700208989230489 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082F03AtanP0 * (q11EdgeS003G019082F03AtanDown ^ 2)) = N3.frac (802393700208989230489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (802393700208989230489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (802393700208989230489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082F03AtanP0 * (q11EdgeS003G019082F03AtanDown ^ 2)) = q11EdgeS003G019082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F03AtanDown ^ 2) 0 q11EdgeS003G019082F03AtanP0 q11EdgeS003G019082F03AtanP1 q11EdgeS003G019082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bfd6046bb205eaa0 : q11EdgeS003G019082F03AtanP2 = N3.frac (643835650135073283868119537060384367179121) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G019082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F03AtanP2_exact : (q11EdgeS003G019082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G019082F03AtanP2 := by
  have hBridge1 : q11EdgeS003G019082F03AtanP2 = N3.frac (643835650135073283868119537060384367179121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bfd6046bb205eaa0
  have hBridge2 : q11EdgeS003G019082F03AtanP1 = N3.frac (802393700208989230489) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4892a175c42ee9c6
  have hBridge3 : q11EdgeS003G019082F03AtanDown = N3.frac (28326554683) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28326554683 : Int) * (28326554683 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (802393700208989230489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G019082F03AtanDown * q11EdgeS003G019082F03AtanDown) = N3.frac (802393700208989230489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F03AtanDown ^ 2) = (q11EdgeS003G019082F03AtanDown * q11EdgeS003G019082F03AtanDown) := pow_two q11EdgeS003G019082F03AtanDown
  have hBridge10 : (q11EdgeS003G019082F03AtanDown ^ 2) = N3.frac (802393700208989230489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (802393700208989230489 : Int) * (802393700208989230489 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (643835650135073283868119537060384367179121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082F03AtanP1 * (q11EdgeS003G019082F03AtanDown ^ 2)) = N3.frac (643835650135073283868119537060384367179121) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (643835650135073283868119537060384367179121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (643835650135073283868119537060384367179121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082F03AtanP1 * (q11EdgeS003G019082F03AtanDown ^ 2)) = q11EdgeS003G019082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F03AtanDown ^ 2) 1 q11EdgeS003G019082F03AtanP1 q11EdgeS003G019082F03AtanP2 q11EdgeS003G019082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a5f418210211b57e : q11EdgeS003G019082F03AtanP3 = N3.frac (516609669638341669097204741889389495212730107961029725417420169) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G019082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F03AtanP3_exact : (q11EdgeS003G019082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G019082F03AtanP3 := by
  have hBridge1 : q11EdgeS003G019082F03AtanP3 = N3.frac (516609669638341669097204741889389495212730107961029725417420169) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a5f418210211b57e
  have hBridge2 : q11EdgeS003G019082F03AtanP2 = N3.frac (643835650135073283868119537060384367179121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bfd6046bb205eaa0
  have hBridge3 : q11EdgeS003G019082F03AtanDown = N3.frac (28326554683) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28326554683 : Int) * (28326554683 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (802393700208989230489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G019082F03AtanDown * q11EdgeS003G019082F03AtanDown) = N3.frac (802393700208989230489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F03AtanDown ^ 2) = (q11EdgeS003G019082F03AtanDown * q11EdgeS003G019082F03AtanDown) := pow_two q11EdgeS003G019082F03AtanDown
  have hBridge10 : (q11EdgeS003G019082F03AtanDown ^ 2) = N3.frac (802393700208989230489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (643835650135073283868119537060384367179121 : Int) * (802393700208989230489 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (516609669638341669097204741889389495212730107961029725417420169 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082F03AtanP2 * (q11EdgeS003G019082F03AtanDown ^ 2)) = N3.frac (516609669638341669097204741889389495212730107961029725417420169) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (516609669638341669097204741889389495212730107961029725417420169 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (516609669638341669097204741889389495212730107961029725417420169 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082F03AtanP2 * (q11EdgeS003G019082F03AtanDown ^ 2)) = q11EdgeS003G019082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F03AtanDown ^ 2) 2 q11EdgeS003G019082F03AtanP2 q11EdgeS003G019082F03AtanP3 q11EdgeS003G019082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5aff48c32b9fe66b : q11EdgeS003G019082F03AtanP4 = N3.frac (414524344384852491051975304856860918153220172986758711807285308973576905434898332641) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G019082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F03AtanP4_exact : (q11EdgeS003G019082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G019082F03AtanP4 := by
  have hBridge1 : q11EdgeS003G019082F03AtanP4 = N3.frac (414524344384852491051975304856860918153220172986758711807285308973576905434898332641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5aff48c32b9fe66b
  have hBridge2 : q11EdgeS003G019082F03AtanP3 = N3.frac (516609669638341669097204741889389495212730107961029725417420169) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a5f418210211b57e
  have hBridge3 : q11EdgeS003G019082F03AtanDown = N3.frac (28326554683) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28326554683 : Int) * (28326554683 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (802393700208989230489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G019082F03AtanDown * q11EdgeS003G019082F03AtanDown) = N3.frac (802393700208989230489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F03AtanDown ^ 2) = (q11EdgeS003G019082F03AtanDown * q11EdgeS003G019082F03AtanDown) := pow_two q11EdgeS003G019082F03AtanDown
  have hBridge10 : (q11EdgeS003G019082F03AtanDown ^ 2) = N3.frac (802393700208989230489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (516609669638341669097204741889389495212730107961029725417420169 : Int) * (802393700208989230489 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (414524344384852491051975304856860918153220172986758711807285308973576905434898332641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082F03AtanP3 * (q11EdgeS003G019082F03AtanDown ^ 2)) = N3.frac (414524344384852491051975304856860918153220172986758711807285308973576905434898332641) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (414524344384852491051975304856860918153220172986758711807285308973576905434898332641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (414524344384852491051975304856860918153220172986758711807285308973576905434898332641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082F03AtanP3 * (q11EdgeS003G019082F03AtanDown ^ 2)) = q11EdgeS003G019082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F03AtanDown ^ 2) 3 q11EdgeS003G019082F03AtanP3 q11EdgeS003G019082F03AtanP4 q11EdgeS003G019082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4389c302e6b3e806 : q11EdgeS003G019082F03AtanP5 = N3.frac (332611722517667138001358907345451679567826049094424868724175513989873050572920626152344086124591741091449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G019082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F03AtanP5_exact : (q11EdgeS003G019082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G019082F03AtanP5 := by
  have hBridge1 : q11EdgeS003G019082F03AtanP5 = N3.frac (332611722517667138001358907345451679567826049094424868724175513989873050572920626152344086124591741091449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4389c302e6b3e806
  have hBridge2 : q11EdgeS003G019082F03AtanP4 = N3.frac (414524344384852491051975304856860918153220172986758711807285308973576905434898332641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5aff48c32b9fe66b
  have hBridge3 : q11EdgeS003G019082F03AtanDown = N3.frac (28326554683) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28326554683 : Int) * (28326554683 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (802393700208989230489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G019082F03AtanDown * q11EdgeS003G019082F03AtanDown) = N3.frac (802393700208989230489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F03AtanDown ^ 2) = (q11EdgeS003G019082F03AtanDown * q11EdgeS003G019082F03AtanDown) := pow_two q11EdgeS003G019082F03AtanDown
  have hBridge10 : (q11EdgeS003G019082F03AtanDown ^ 2) = N3.frac (802393700208989230489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (414524344384852491051975304856860918153220172986758711807285308973576905434898332641 : Int) * (802393700208989230489 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (332611722517667138001358907345451679567826049094424868724175513989873050572920626152344086124591741091449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082F03AtanP4 * (q11EdgeS003G019082F03AtanDown ^ 2)) = N3.frac (332611722517667138001358907345451679567826049094424868724175513989873050572920626152344086124591741091449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (332611722517667138001358907345451679567826049094424868724175513989873050572920626152344086124591741091449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (332611722517667138001358907345451679567826049094424868724175513989873050572920626152344086124591741091449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082F03AtanP4 * (q11EdgeS003G019082F03AtanDown ^ 2)) = q11EdgeS003G019082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F03AtanDown ^ 2) 4 q11EdgeS003G019082F03AtanP4 q11EdgeS003G019082F03AtanP5 q11EdgeS003G019082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0ef875dc377d1f3e : q11EdgeS003G019082F03AtanP6 = N3.frac (266885550763836518169909027571221118822074140696269789870458458734426283439212524002729797179484267566538171621286647487988561) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G019082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F03AtanP6_exact : (q11EdgeS003G019082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G019082F03AtanP6 := by
  have hBridge1 : q11EdgeS003G019082F03AtanP6 = N3.frac (266885550763836518169909027571221118822074140696269789870458458734426283439212524002729797179484267566538171621286647487988561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0ef875dc377d1f3e
  have hBridge2 : q11EdgeS003G019082F03AtanP5 = N3.frac (332611722517667138001358907345451679567826049094424868724175513989873050572920626152344086124591741091449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4389c302e6b3e806
  have hBridge3 : q11EdgeS003G019082F03AtanDown = N3.frac (28326554683) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28326554683 : Int) * (28326554683 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (802393700208989230489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G019082F03AtanDown * q11EdgeS003G019082F03AtanDown) = N3.frac (802393700208989230489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F03AtanDown ^ 2) = (q11EdgeS003G019082F03AtanDown * q11EdgeS003G019082F03AtanDown) := pow_two q11EdgeS003G019082F03AtanDown
  have hBridge10 : (q11EdgeS003G019082F03AtanDown ^ 2) = N3.frac (802393700208989230489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (332611722517667138001358907345451679567826049094424868724175513989873050572920626152344086124591741091449 : Int) * (802393700208989230489 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (266885550763836518169909027571221118822074140696269789870458458734426283439212524002729797179484267566538171621286647487988561 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082F03AtanP5 * (q11EdgeS003G019082F03AtanDown ^ 2)) = N3.frac (266885550763836518169909027571221118822074140696269789870458458734426283439212524002729797179484267566538171621286647487988561) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (266885550763836518169909027571221118822074140696269789870458458734426283439212524002729797179484267566538171621286647487988561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (266885550763836518169909027571221118822074140696269789870458458734426283439212524002729797179484267566538171621286647487988561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082F03AtanP5 * (q11EdgeS003G019082F03AtanDown ^ 2)) = q11EdgeS003G019082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F03AtanDown ^ 2) 5 q11EdgeS003G019082F03AtanP5 q11EdgeS003G019082F03AtanP6 q11EdgeS003G019082F03AtanP5_exact hBridge19
def q11EdgeS003G019082F03AtanSeries : QI := ⟨((138802210550460315801869331329521189566452605939383960120636789190101163862187223993168568306814706016323053927879995799186790890315891641387748226843284571 : Rat) / (6435 * 2 ^ 507)), ((138802210552912526889890288926621869042177809715230006890798176017092168322165133773928375647076323576775173316256404078387257370162171984399878665496947621 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS003G019082F03AtanShifted : QI := ⟨((138802210550460315801869331329521189566452605939383960120636789190101163862187223993168568306814706016323053927879995799186790890315891641387748226843284571 : Rat) / (6435 * 2 ^ 507)), ((138802210552912526889890288926621869042177809715230006890798176017092168322165133773928375647076323576775173316256404078387257370162171984399878665496947621 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS003G019082F03AtanPositive : QI := ⟨((78133016146412027582812085345626168773036491758690577768218923694123689867023092484941528820382040691009303839720200490396724685116691257559350361072399943642372941309103 : Rat) / (122737884521484375 * 2 ^ 507)), ((78133016146458799797730261795910366583270323626352260490666326751783120609076809086334788341244136128007354127665211857431840464988769652248080425235841362342606938807121 : Rat) / (122737884521484375 * 2 ^ 507))⟩
def q11EdgeS003G019082F03AtanValue : QI := ⟨((1670505773175 : Rat) / 1099511627776), ((1670505773177 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_83fc40a497f79ab5 : q11EdgeS003G019082F03AtanSeries.lo = N3.frac (138802210550460315801869331329521189566452605939383960120636789190101163862187223993168568306814706016323053927879995799186790890315891641387748226843284571) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G019082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f81ec29e0bce7fd2 : q11EdgeS003G019082F03AtanSeries.hi = N3.frac (138802210552912526889890288926621869042177809715230006890798176017092168322165133773928375647076323576775173316256404078387257370162171984399878665496947621) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G019082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F03AtanSeries_exact : atser q11EdgeS003G019082F03AtanRatio = q11EdgeS003G019082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G019082F03AtanRatio q11EdgeS003G019082F03AtanDown q11EdgeS003G019082F03AtanUp q11EdgeS003G019082F03AtanH0 q11EdgeS003G019082F03AtanP6 q11EdgeS003G019082F03AtanSeries
    q11EdgeS003G019082F03AtanDown_exact q11EdgeS003G019082F03AtanUp_exact q11EdgeS003G019082F03AtanH0_exact q11EdgeS003G019082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082F03AtanDown = N3.frac (28326554683) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G019082F03AtanUp = N3.frac (56653109367) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G019082F03AtanH0 = N3.frac (1247152648886129904333727363627968198359971957608655658488967590891984692946907770370236645580965025331093802837486470331) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d1607a8a5c3435d4
  have hBridge7 : q11EdgeS003G019082F03AtanP6 = N3.frac (266885550763836518169909027571221118822074140696269789870458458734426283439212524002729797179484267566538171621286647487988561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0ef875dc377d1f3e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (28326554683 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28326554683 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G019082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (28326554683 : Int) * (1247152648886129904333727363627968198359971957608655658488967590891984692946907770370236645580965025331093802837486470331 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (35327537706721257775350886847021066439028736575548142424305113615616577151159547373150115496699696093951708786278481064103728610073 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G019082F03AtanDown * q11EdgeS003G019082F03AtanH0) = N3.frac (35327537706721257775350886847021066439028736575548142424305113615616577151159547373150115496699696093951708786278481064103728610073) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (28326554683 : Int) * (266885550763836518169909027571221118822074140696269789870458458734426283439212524002729797179484267566538171621286647487988561 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (7559948147814387550812251154631549699397923693913121896886461017620625092473310867621775641078160270961746859437214986886252558844981163 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G019082F03AtanDown * q11EdgeS003G019082F03AtanP6) = N3.frac (7559948147814387550812251154631549699397923693913121896886461017620625092473310867621775641078160270961746859437214986886252558844981163) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7559948147814387550812251154631549699397923693913121896886461017620625092473310867621775641078160270961746859437214986886252558844981163 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (7559948147814387550812251154631549699397923693913121896886461017620625092473310867621775641078160270961746859437214986886252558844981163 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G019082F03AtanDown * q11EdgeS003G019082F03AtanP6) / (13 : Rat)) = N3.frac (7559948147814387550812251154631549699397923693913121896886461017620625092473310867621775641078160270961746859437214986886252558844981163) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((35327537706721257775350886847021066439028736575548142424305113615616577151159547373150115496699696093951708786278481064103728610073 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (7559948147814387550812251154631549699397923693913121896886461017620625092473310867621775641078160270961746859437214986886252558844981163 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (138802210550460315801869331329521189566452605939383960120636789190101163862187223993168568306814706016323053927879995799186790890315891641387748226843284571 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G019082F03AtanDown * q11EdgeS003G019082F03AtanH0) - ((q11EdgeS003G019082F03AtanDown * q11EdgeS003G019082F03AtanP6) / (13 : Rat))) = N3.frac (138802210550460315801869331329521189566452605939383960120636789190101163862187223993168568306814706016323053927879995799186790890315891641387748226843284571) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((35327537706721257775350886847021066439028736575548142424305113615616577151159547373150115496699696093951708786278481064103728610073 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (7559948147814387550812251154631549699397923693913121896886461017620625092473310867621775641078160270961746859437214986886252558844981163 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (138802210550460323286217997665764864870581249024618162524581246164091841779783631437587409855392464961880938595258664051316181733158728658777781483374635941 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G019082F03AtanDown * q11EdgeS003G019082F03AtanH0) + ((q11EdgeS003G019082F03AtanDown * q11EdgeS003G019082F03AtanP6) / (13 : Rat))) = N3.frac (138802210550460323286217997665764864870581249024618162524581246164091841779783631437587409855392464961880938595258664051316181733158728658777781483374635941) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((56653109367 : Int) * 549755813888 - (28326554683 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G019082F03AtanUp - q11EdgeS003G019082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((138802210550460323286217997665764864870581249024618162524581246164091841779783631437587409855392464961880938595258664051316181733158728658777781483374635941 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (138802210552912526889890288926621869042177809715230006890798176017092168322165133773928375647076323576775173316256404078387257370162171984399878665496947621 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G019082F03AtanDown * q11EdgeS003G019082F03AtanH0) + ((q11EdgeS003G019082F03AtanDown * q11EdgeS003G019082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G019082F03AtanUp - q11EdgeS003G019082F03AtanDown)) = N3.frac (138802210552912526889890288926621869042177809715230006890798176017092168322165133773928375647076323576775173316256404078387257370162171984399878665496947621) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G019082F03AtanSeries.lo = N3.frac (138802210550460315801869331329521189566452605939383960120636789190101163862187223993168568306814706016323053927879995799186790890315891641387748226843284571) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_83fc40a497f79ab5
  have hBridge52 : q11EdgeS003G019082F03AtanSeries.hi = N3.frac (138802210552912526889890288926621869042177809715230006890798176017092168322165133773928375647076323576775173316256404078387257370162171984399878665496947621) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f81ec29e0bce7fd2
  have hInt53 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (138802210550460315801869331329521189566452605939383960120636789190101163862187223993168568306814706016323053927879995799186790890315891641387748226843284571 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (138802210550460315801869331329521189566452605939383960120636789190101163862187223993168568306814706016323053927879995799186790890315891641387748226843284571 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G019082F03AtanDown * q11EdgeS003G019082F03AtanH0) - ((q11EdgeS003G019082F03AtanDown * q11EdgeS003G019082F03AtanP6) / (13 : Rat))) = q11EdgeS003G019082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (138802210552912526889890288926621869042177809715230006890798176017092168322165133773928375647076323576775173316256404078387257370162171984399878665496947621 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (138802210552912526889890288926621869042177809715230006890798176017092168322165133773928375647076323576775173316256404078387257370162171984399878665496947621 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G019082F03AtanDown * q11EdgeS003G019082F03AtanH0) + ((q11EdgeS003G019082F03AtanDown * q11EdgeS003G019082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G019082F03AtanUp - q11EdgeS003G019082F03AtanDown)) = q11EdgeS003G019082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_133812c67f47aa76 : q11EdgeS003G019082F03AtanShifted.lo = N3.frac (138802210550460315801869331329521189566452605939383960120636789190101163862187223993168568306814706016323053927879995799186790890315891641387748226843284571) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G019082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_acbfb0e6e75784f5 : q11EdgeS003G019082F03AtanShifted.hi = N3.frac (138802210552912526889890288926621869042177809715230006890798176017092168322165133773928375647076323576775173316256404078387257370162171984399878665496947621) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G019082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F03AtanShifted_exact : atanS q11EdgeS003G019082F03AtanReduced = q11EdgeS003G019082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G019082F03AtanReduced q11EdgeS003G019082F03AtanRatio q11EdgeS003G019082F03AtanIndex q11EdgeS003G019082F03AtanSeries q11EdgeS003G019082F03AtanShifted
    q11EdgeS003G019082F03AtanIndex_exact q11EdgeS003G019082F03AtanRatio_exact q11EdgeS003G019082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082F03AtanSeries.lo = N3.frac (138802210550460315801869331329521189566452605939383960120636789190101163862187223993168568306814706016323053927879995799186790890315891641387748226843284571) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_83fc40a497f79ab5
  have hBridge5 : q11EdgeS003G019082F03AtanSeries.hi = N3.frac (138802210552912526889890288926621869042177809715230006890798176017092168322165133773928375647076323576775173316256404078387257370162171984399878665496947621) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f81ec29e0bce7fd2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (138802210550460315801869331329521189566452605939383960120636789190101163862187223993168568306814706016323053927879995799186790890315891641387748226843284571 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (138802210550460315801869331329521189566452605939383960120636789190101163862187223993168568306814706016323053927879995799186790890315891641387748226843284571 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G019082F03AtanSeries.lo) = N3.frac (138802210550460315801869331329521189566452605939383960120636789190101163862187223993168568306814706016323053927879995799186790890315891641387748226843284571) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (138802210552912526889890288926621869042177809715230006890798176017092168322165133773928375647076323576775173316256404078387257370162171984399878665496947621 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (138802210552912526889890288926621869042177809715230006890798176017092168322165133773928375647076323576775173316256404078387257370162171984399878665496947621 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G019082F03AtanSeries.hi) = N3.frac (138802210552912526889890288926621869042177809715230006890798176017092168322165133773928375647076323576775173316256404078387257370162171984399878665496947621) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G019082F03AtanShifted.lo = N3.frac (138802210550460315801869331329521189566452605939383960120636789190101163862187223993168568306814706016323053927879995799186790890315891641387748226843284571) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_133812c67f47aa76
  have hBridge17 : q11EdgeS003G019082F03AtanShifted.hi = N3.frac (138802210552912526889890288926621869042177809715230006890798176017092168322165133773928375647076323576775173316256404078387257370162171984399878665496947621) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_acbfb0e6e75784f5
  have hInt18 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (138802210550460315801869331329521189566452605939383960120636789190101163862187223993168568306814706016323053927879995799186790890315891641387748226843284571 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (138802210550460315801869331329521189566452605939383960120636789190101163862187223993168568306814706016323053927879995799186790890315891641387748226843284571 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G019082F03AtanSeries.lo) = q11EdgeS003G019082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (138802210552912526889890288926621869042177809715230006890798176017092168322165133773928375647076323576775173316256404078387257370162171984399878665496947621 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (138802210552912526889890288926621869042177809715230006890798176017092168322165133773928375647076323576775173316256404078387257370162171984399878665496947621 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G019082F03AtanSeries.hi) = q11EdgeS003G019082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G019082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2108c4d4af602aab : q11EdgeS003G019082F03AtanPositive.lo = N3.frac (78133016146412027582812085345626168773036491758690577768218923694123689867023092484941528820382040691009303839720200490396724685116691257559350361072399943642372941309103) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G019082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f9de194f760d4db1 : q11EdgeS003G019082F03AtanPositive.hi = N3.frac (78133016146458799797730261795910366583270323626352260490666326751783120609076809086334788341244136128007354127665211857431840464988769652248080425235841362342606938807121) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G019082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F03AtanPositive_exact : atanP q11EdgeS003G019082F03AtanMagnitude = q11EdgeS003G019082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G019082F03AtanMagnitude q11EdgeS003G019082F03AtanReduced q11EdgeS003G019082F03AtanShifted q11EdgeS003G019082F03AtanPositive
    q11EdgeS003G019082F03AtanReduced_exact q11EdgeS003G019082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082F03AtanMagnitude = N3.frac (2486157310717388700727) (128101002725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (128101002725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128101002724999999999 rfl
  have hInt7 : (1 : Int) * 128101002725000000000 < (2486157310717388700727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2358056307992388700726 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G019082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G019082F03AtanShifted.lo = N3.frac (138802210550460315801869331329521189566452605939383960120636789190101163862187223993168568306814706016323053927879995799186790890315891641387748226843284571) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_133812c67f47aa76
  have hBridge24 : q11EdgeS003G019082F03AtanShifted.hi = N3.frac (138802210552912526889890288926621869042177809715230006890798176017092168322165133773928375647076323576775173316256404078387257370162171984399878665496947621) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_acbfb0e6e75784f5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (138802210552912526889890288926621869042177809715230006890798176017092168322165133773928375647076323576775173316256404078387257370162171984399878665496947621 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (78133016146412027582812085345626168773036491758690577768218923694123689867023092484941528820382040691009303839720200490396724685116691257559350361072399943642372941309103 : Int) * 100000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G019082F03AtanShifted.hi) = N3.frac (78133016146412027582812085345626168773036491758690577768218923694123689867023092484941528820382040691009303839720200490396724685116691257559350361072399943642372941309103) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (138802210550460315801869331329521189566452605939383960120636789190101163862187223993168568306814706016323053927879995799186790890315891641387748226843284571 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (78133016146458799797730261795910366583270323626352260490666326751783120609076809086334788341244136128007354127665211857431840464988769652248080425235841362342606938807121 : Int) * 200000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G019082F03AtanShifted.lo) = N3.frac (78133016146458799797730261795910366583270323626352260490666326751783120609076809086334788341244136128007354127665211857431840464988769652248080425235841362342606938807121) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G019082F03AtanPositive.lo = N3.frac (78133016146412027582812085345626168773036491758690577768218923694123689867023092484941528820382040691009303839720200490396724685116691257559350361072399943642372941309103) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2108c4d4af602aab
  have hBridge46 : q11EdgeS003G019082F03AtanPositive.hi = N3.frac (78133016146458799797730261795910366583270323626352260490666326751783120609076809086334788341244136128007354127665211857431840464988769652248080425235841362342606938807121) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f9de194f760d4db1
  have hInt47 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (78133016146412027582812085345626168773036491758690577768218923694123689867023092484941528820382040691009303839720200490396724685116691257559350361072399943642372941309103 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (78133016146412027582812085345626168773036491758690577768218923694123689867023092484941528820382040691009303839720200490396724685116691257559350361072399943642372941309103 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G019082F03AtanShifted.hi) = q11EdgeS003G019082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (78133016146458799797730261795910366583270323626352260490666326751783120609076809086334788341244136128007354127665211857431840464988769652248080425235841362342606938807121 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (78133016146458799797730261795910366583270323626352260490666326751783120609076809086334788341244136128007354127665211857431840464988769652248080425235841362342606938807121 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G019082F03AtanShifted.lo) = q11EdgeS003G019082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G019082F03AtanValue_exact : atanI q11EdgeS003G019082F03AtanArgument = q11EdgeS003G019082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G019082F03AtanArgument q11EdgeS003G019082F03AtanMagnitude q11EdgeS003G019082F03AtanPositive q11EdgeS003G019082F03AtanValue
    q11EdgeS003G019082F03AtanMagnitude_exact q11EdgeS003G019082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082F03AtanArgument = N3.frac (2486157310717388700727) (128101002725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (128101002725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128101002724999999999 rfl
  have hInt7 : (0 : Int) * 128101002725000000000 ≤ (2486157310717388700727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2486157310717388700727 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G019082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G019082F03AtanPositive.lo = N3.frac (78133016146412027582812085345626168773036491758690577768218923694123689867023092484941528820382040691009303839720200490396724685116691257559350361072399943642372941309103) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2108c4d4af602aab
  have hBridge10 : q11EdgeS003G019082F03AtanPositive.hi = N3.frac (78133016146458799797730261795910366583270323626352260490666326751783120609076809086334788341244136128007354127665211857431840464988769652248080425235841362342606938807121) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f9de194f760d4db1
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1670505773175 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) ≤ (78133016146412027582812085345626168773036491758690577768218923694123689867023092484941528820382040691009303839720200490396724685116691257559350361072399943642372941309103 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 39945076830642233811188564128947656574764262796227455032725761956959507163270727897297275438308582792307614407858666663549159721803087481079504101436135106028751896444928 rfl
  have hInt13 : (78133016146412027582812085345626168773036491758690577768218923694123689867023092484941528820382040691009303839720200490396724685116691257559350361072399943642372941309103 : Int) * 1099511627776 < ((1670505773175 : Int)+1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11481360087843295811699315995773047879615843566778213718067646133125016713350563022316599181118158543790910524662937479381292050347236015742197741917464893971248103555071 rfl
  have hBridge14 : (rdn q11EdgeS003G019082F03AtanPositive.lo) = N3.frac (1670505773175) 1099511627776 := root129_rdn_cert (1670505773175 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1670505773177 : Int)-1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) < (78133016146458799797730261795910366583270323626352260490666326751783120609076809086334788341244136128007354127665211857431840464988769652248080425235841362342606938807121 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 39945234071529803689868556144802180118983141454621136753012633699892500915146762275175785570870168492934047622940200600391320746139349674872200243195583887170034410192895 rfl
  have hInt17 : (78133016146458799797730261795910366583270323626352260490666326751783120609076809086334788341244136128007354127665211857431840464988769652248080425235841362342606938807121 : Int) * 1099511627776 ≤ (1670505773177 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11481202846955725933019323979918524335396964908384531997780774390192022961474528644438089048556572843164477309581403542539131026010973821949501600158016112829965589807104 rfl
  have hBridge18 : (rup q11EdgeS003G019082F03AtanPositive.hi) = N3.frac (1670505773177) 1099511627776 := root129_rup_cert (1670505773177 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G019082F03AtanValue.lo = N3.frac (1670505773175) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G019082F03AtanValue.hi = N3.frac (1670505773177) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1670505773175 : Int) * 1099511627776 = (1670505773175 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G019082F03AtanPositive.lo) = q11EdgeS003G019082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1670505773177 : Int) * 1099511627776 = (1670505773177 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G019082F03AtanPositive.hi) = q11EdgeS003G019082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G019082F03 : EV := ⟨⟨((2732267725639 : Rat) / 549755813888), ((2732267725643 : Rat) / 549755813888)⟩, ⟨((486442906177 : Rat) / 274877906944), ((1945771624709 : Rat) / 1099511627776)⟩, ⟨((1670505773175 : Rat) / 1099511627776), ((1670505773177 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G019082F03AtU_exact : edge q11EdgeS003G019082F03U q11EdgeS003G019082Y = q11EdgeS003G019082F03 := by
  refine q11Edge082_exact q11EdgeS003G019082F03U q11EdgeS003G019082Y q11EdgeS003G019082F03LogArgument q11EdgeS003G019082F03AtanArgument q11EdgeS003G019082F03LogValue q11EdgeS003G019082F03AtanValue q11EdgeS003G019082F03
    q11EdgeS003G019082F03LogArgument_exact q11EdgeS003G019082F03AtanArgument_exact q11EdgeS003G019082F03LogValue_exact q11EdgeS003G019082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082F03U = N3.frac (7458471932152166102181) (1272530280062142845000) := rfl
  have hBridge5 : q11EdgeS003G019082Y = N3.frac (76860601635000000) (254506056012428569) := rfl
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
  have hInt17 : 0 < (1272530280062142845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1272530280062142844999 rfl
  have hInt18 : (0 : Int) * 1272530280062142845000 ≤ (7458471932152166102181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7458471932152166102181 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G019082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (254506056012428569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254506056012428568 rfl
  have hInt22 : (0 : Int) * 254506056012428569 ≤ (76860601635000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76860601635000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G019082F03LogValue.lo = N3.frac (486442906177) (137438953472) := rfl
  have hBridge25 : q11EdgeS003G019082F03LogValue.hi = N3.frac (1945771624709) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (486442906177 : Int) * (274877906944 : Int) = (486442906177 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F03LogValue.lo) = N3.frac (486442906177) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1945771624709 : Int) * (1099511627776 : Int) = (1945771624709 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F03LogValue.hi) = N3.frac (1945771624709) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G019082F03AtanValue.lo = N3.frac (1670505773175) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G019082F03AtanValue.hi = N3.frac (1670505773177) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((486442906177 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (211564999233 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F03LogValue.lo) - (1 : Rat)) = N3.frac (211564999233) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (349790459906343959485145415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7458471932152166102181 : Int) * (211564999233 : Int) * (349790459906343959485145415680000 : Int) = (1577951608605125049447211864627173 : Int) * 1272530280062142845000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS003G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F03LogValue.lo) - (1 : Rat))) = N3.frac (1577951608605125049447211864627173) (349790459906343959485145415680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4372380748829299493564317696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (76860601635000000 : Int) * (1670505773175 : Int) * (4372380748829299493564317696 : Int) = (2006188730640177252205078125 : Int) * 254506056012428569 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G019082Y * q11EdgeS003G019082F03AtanValue.lo) = N3.frac (2006188730640177252205078125) (4372380748829299493564317696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (349790459906343959485145415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4372380748829299493564317696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (349790459906343959485145415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1577951608605125049447211864627173 : Int) * 4372380748829299493564317696 + (2006188730640177252205078125 : Int) * 349790459906343959485145415680000) * (349790459906343959485145415680000 : Int) = (1738446707056339229623618114627173 : Int) * 349790459906343959485145415680000 * 4372380748829299493564317696 := rfl
  have hBridge57 : ((q11EdgeS003G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082F03AtanValue.lo)) = N3.frac (1738446707056339229623618114627173) (349790459906343959485145415680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1945771624709 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (846259996933 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F03LogValue.hi) - (1 : Rat)) = N3.frac (846259996933) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1399161839625375837940581662720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7458471932152166102181 : Int) * (846259996933 : Int) * (1399161839625375837940581662720000 : Int) = (6311806434427958669720999624610873 : Int) * 1272530280062142845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F03LogValue.hi) - (1 : Rat))) = N3.frac (6311806434427958669720999624610873) (1399161839625375837940581662720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4372380748829299493564317696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (76860601635000000 : Int) * (1670505773177 : Int) * (4372380748829299493564317696 : Int) = (2006188730642579146006171875 : Int) * 254506056012428569 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G019082Y * q11EdgeS003G019082F03AtanValue.hi) = N3.frac (2006188730642579146006171875) (4372380748829299493564317696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1399161839625375837940581662720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4372380748829299493564317696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1399161839625375837940581662720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((6311806434427958669720999624610873 : Int) * 4372380748829299493564317696 + (2006188730642579146006171875 : Int) * 1399161839625375837940581662720000) * (1399161839625375837940581662720000 : Int) = (6953786828233583996442974624610873 : Int) * 1399161839625375837940581662720000 * 4372380748829299493564317696 := rfl
  have hBridge77 : ((q11EdgeS003G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082F03AtanValue.hi)) = N3.frac (6953786828233583996442974624610873) (1399161839625375837940581662720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (349790459906343959485145415680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5464535451278 : Int) * 349790459906343959485145415680000 ≤ (1738446707056339229623618114627173 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 290117442861740417961443352117248 rfl
  have hInt80 : (1738446707056339229623618114627173 : Int) * 1099511627776 < ((5464535451278 : Int)+1) * 349790459906343959485145415680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59673017044603541523702063562751 rfl
  have hBridge81 : (rdn ((q11EdgeS003G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082F03AtanValue.lo))) = N3.frac (5464535451278) 1099511627776 := root129_rdn_cert (5464535451278 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1399161839625375837940581662720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5464535451286 : Int)-1) * 1399161839625375837940581662720000 < (6953786828233583996442974624610873 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 412104761066982158332662223208447 rfl
  have hInt84 : (6953786828233583996442974624610873 : Int) * 1099511627776 ≤ (5464535451286 : Int) * 1399161839625375837940581662720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 987057078558393679607919439511552 rfl
  have hBridge85 : (rup ((q11EdgeS003G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082F03AtanValue.hi))) = N3.frac (5464535451286) 1099511627776 := root129_rup_cert (5464535451286 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G019082F03.g.lo = N3.frac (2732267725639) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5464535451278 : Int) * 549755813888 = (2732267725639 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082F03AtanValue.lo))) = q11EdgeS003G019082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G019082F03.g.hi = N3.frac (2732267725643) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5464535451286 : Int) * 549755813888 = (2732267725643 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G019082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082F03AtanValue.hi))) = q11EdgeS003G019082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G019082F03.l.lo = N3.frac (486442906177) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (486442906177 : Int) * 274877906944 = (486442906177 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F03LogValue.lo) = q11EdgeS003G019082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G019082F03.l.hi = N3.frac (1945771624709) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1945771624709 : Int) * 1099511627776 = (1945771624709 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F03LogValue.hi) = q11EdgeS003G019082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G019082F03.a.lo = N3.frac (1670505773175) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1670505773175 : Int) * 1099511627776 = (1670505773175 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G019082F03AtanValue.lo = q11EdgeS003G019082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G019082F03.a.hi = N3.frac (1670505773177) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1670505773177 : Int) * 1099511627776 = (1670505773177 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G019082F03AtanValue.hi = q11EdgeS003G019082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G019082F03_exact : edge (q11EdgeS003G019082X + frequencyEdge 3) q11EdgeS003G019082Y = q11EdgeS003G019082F03 := by
  rw [q11EdgeS003G019082F03U_exact]
  exact q11EdgeS003G019082F03AtU_exact

end Li2Lean.P0.Q11Data
end
