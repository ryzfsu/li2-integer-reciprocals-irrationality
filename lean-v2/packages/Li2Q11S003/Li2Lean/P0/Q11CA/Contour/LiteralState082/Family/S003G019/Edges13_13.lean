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
def q11EdgeS003G019082F04U : Rat := ((8731002212214308947181 : Rat) / 1272530280062142845000)
def q11EdgeS003G019082F04LogArgument : Rat := ((76378088431783510844653957653585828647846761 : Rat) / 1619333313675035703899554933184694025000000)
def q11EdgeS003G019082F04AtanArgument : Rat := ((8731002212214308947181 : Rat) / 384303008175000000000)
theorem q11EdgeS003G019082F04U_exact : q11EdgeS003G019082X + frequencyEdge 4 = q11EdgeS003G019082F04U := by
  have hBridge1 : q11EdgeS003G019082X = N3.frac (3004615951934666144681) (1272530280062142845000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3004615951934666144681 : Int) * 2 + (9 : Int) * 1272530280062142845000) * (1272530280062142845000 : Int) = (8731002212214308947181 : Int) * 1272530280062142845000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G019082X + frequencyEdge 4) = N3.frac (8731002212214308947181) (1272530280062142845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G019082F04U = N3.frac (8731002212214308947181) (1272530280062142845000) := rfl
  have hInt9 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8731002212214308947181 : Int) * 1272530280062142845000 = (8731002212214308947181 : Int) * 1272530280062142845000 := rfl
  have hBridge12 : (q11EdgeS003G019082X + frequencyEdge 4) = q11EdgeS003G019082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G019082F04LogArgument_exact : q11EdgeS003G019082F04U ^ 2 + q11EdgeS003G019082Y ^ 2 = q11EdgeS003G019082F04LogArgument := by
  have hBridge1 : q11EdgeS003G019082F04U = N3.frac (8731002212214308947181) (1272530280062142845000) := rfl
  have hInt2 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8731002212214308947181 : Int) * (8731002212214308947181 : Int) * (1619333313675035703899554933184694025000000 : Int) = (76230399629691156727823332653585828647846761 : Int) * 1272530280062142845000 * 1272530280062142845000 := rfl
  have hBridge6 : (q11EdgeS003G019082F04U * q11EdgeS003G019082F04U) = N3.frac (76230399629691156727823332653585828647846761) (1619333313675035703899554933184694025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F04U ^ 2) = (q11EdgeS003G019082F04U * q11EdgeS003G019082F04U) := pow_two q11EdgeS003G019082F04U
  have hBridge8 : (q11EdgeS003G019082F04U ^ 2) = N3.frac (76230399629691156727823332653585828647846761) (1619333313675035703899554933184694025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((76230399629691156727823332653585828647846761 : Int) * 64773332547001428155982197327387761 + (5907552083694164673225000000000000 : Int) * 1619333313675035703899554933184694025000000) * (1619333313675035703899554933184694025000000 : Int) = (76378088431783510844653957653585828647846761 : Int) * 1619333313675035703899554933184694025000000 * 64773332547001428155982197327387761 := rfl
  have hBridge21 : ((q11EdgeS003G019082F04U ^ 2) + (q11EdgeS003G019082Y ^ 2)) = N3.frac (76378088431783510844653957653585828647846761) (1619333313675035703899554933184694025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G019082F04LogArgument = N3.frac (76378088431783510844653957653585828647846761) (1619333313675035703899554933184694025000000) := rfl
  have hInt23 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (76378088431783510844653957653585828647846761 : Int) * 1619333313675035703899554933184694025000000 = (76378088431783510844653957653585828647846761 : Int) * 1619333313675035703899554933184694025000000 := rfl
  have hBridge26 : ((q11EdgeS003G019082F04U ^ 2) + (q11EdgeS003G019082Y ^ 2)) = q11EdgeS003G019082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G019082F04AtanArgument_exact : q11EdgeS003G019082F04U / q11EdgeS003G019082Y = q11EdgeS003G019082F04AtanArgument := by
  have hBridge1 : q11EdgeS003G019082F04U = N3.frac (8731002212214308947181) (1272530280062142845000) := rfl
  have hBridge2 : q11EdgeS003G019082Y = N3.frac (76860601635000000) (254506056012428569) := rfl
  have hInt3 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (76860601635000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8731002212214308947181 : Int) * 254506056012428569 * (384303008175000000000 : Int) = (8731002212214308947181 : Int) * 1272530280062142845000 * (76860601635000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G019082F04U / q11EdgeS003G019082Y) = N3.frac (8731002212214308947181) (384303008175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G019082F04AtanArgument = N3.frac (8731002212214308947181) (384303008175000000000) := rfl
  have hInt10 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8731002212214308947181 : Int) * 384303008175000000000 = (8731002212214308947181 : Int) * 384303008175000000000 := rfl
  have hBridge13 : (q11EdgeS003G019082F04U / q11EdgeS003G019082Y) = q11EdgeS003G019082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G019082F04LogK : Int := 6
def q11EdgeS003G019082F04LogDown : Rat := ((810312217195 : Rat) / 1099511627776)
def q11EdgeS003G019082F04LogUp : Rat := ((202578054299 : Rat) / 274877906944)
def q11EdgeS003G019082F04LogY : Rat := ((-289199410581 : Rat) / 1909823844971)
theorem q11EdgeS003G019082F04LogK_exact : logRed q11EdgeS003G019082F04LogArgument = q11EdgeS003G019082F04LogK := by
  have hBridge1 : q11EdgeS003G019082F04LogArgument = N3.frac (76378088431783510844653957653585828647846761) (1619333313675035703899554933184694025000000) := rfl
  have hInt2 : (1619333313675035703899554933184694025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-786921857452523226498828171534766788965159 : Int) * 76378088431783510844653957653585828647846761 + (37116254392993742034212538718218974856126912 : Int) * 1619333313675035703899554933184694025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G019082F04LogArgument.num = (76378088431783510844653957653585828647846761 : Int) ∧ q11EdgeS003G019082F04LogArgument.den = (1619333313675035703899554933184694025000000 : Nat) := N3.canonical hInt2 (-786921857452523226498828171534766788965159) (37116254392993742034212538718218974856126912) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 76378088431783510844653957653585828647846761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (76378088431783510844653957653585828647846761 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 76378088431783510844653957653585828647846761 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (76378088431783510844653957653585828647846761 : Int) * 1 * (51818666037601142524785757861910208800000000 : Int) = (76378088431783510844653957653585828647846761 : Int) * 1619333313675035703899554933184694025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G019082F04LogArgument / pow2z (5 : Int)) = N3.frac (76378088431783510844653957653585828647846761) (51818666037601142524785757861910208800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (51818666037601142524785757861910208800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51818666037601142524785757861910208799999999 rfl
  have hInt41 : (4 : Int) * 51818666037601142524785757861910208800000000 < (76378088431783510844653957653585828647846761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21859601144945962434818841513116650743540282 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G019082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G019082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G019082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 76378088431783510844653957653585828647846761 : Int) - (Nat.log2 1619333313675035703899554933184694025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G019082F04LogArgument (5) he hBridge42
theorem q11EdgeS003G019082F04LogDown_exact : rdn (q11EdgeS003G019082F04LogArgument / pow2z q11EdgeS003G019082F04LogK) = q11EdgeS003G019082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G019082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G019082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G019082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082F04LogArgument = N3.frac (76378088431783510844653957653585828647846761) (1619333313675035703899554933184694025000000) := rfl
  have hInt10 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (103637332075202285049571515723820417600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76378088431783510844653957653585828647846761 : Int) * 1 * (103637332075202285049571515723820417600000000 : Int) = (76378088431783510844653957653585828647846761 : Int) * 1619333313675035703899554933184694025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082F04LogArgument / pow2z q11EdgeS003G019082F04LogK) = N3.frac (76378088431783510844653957653585828647846761) (103637332075202285049571515723820417600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (103637332075202285049571515723820417600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (810312217195 : Int) * 103637332075202285049571515723820417600000000 ≤ (76378088431783510844653957653585828647846761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17909066992926256249000118453004632519233536 rfl
  have hInt18 : (76378088431783510844653957653585828647846761 : Int) * 1099511627776 < ((810312217195 : Int)+1) * 103637332075202285049571515723820417600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85728265082276028800571397270815785080766463 rfl
  have hBridge19 : (rdn (q11EdgeS003G019082F04LogArgument / pow2z q11EdgeS003G019082F04LogK)) = N3.frac (810312217195) 1099511627776 := root129_rdn_cert (810312217195 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G019082F04LogDown = N3.frac (810312217195) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (810312217195 : Int) * 1099511627776 = (810312217195 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G019082F04LogArgument / pow2z q11EdgeS003G019082F04LogK)) = q11EdgeS003G019082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G019082F04LogUp_exact : rup (q11EdgeS003G019082F04LogArgument / pow2z q11EdgeS003G019082F04LogK) = q11EdgeS003G019082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G019082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G019082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G019082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082F04LogArgument = N3.frac (76378088431783510844653957653585828647846761) (1619333313675035703899554933184694025000000) := rfl
  have hInt10 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (103637332075202285049571515723820417600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76378088431783510844653957653585828647846761 : Int) * 1 * (103637332075202285049571515723820417600000000 : Int) = (76378088431783510844653957653585828647846761 : Int) * 1619333313675035703899554933184694025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082F04LogArgument / pow2z q11EdgeS003G019082F04LogK) = N3.frac (76378088431783510844653957653585828647846761) (103637332075202285049571515723820417600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (103637332075202285049571515723820417600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((810312217196 : Int)-1) * 103637332075202285049571515723820417600000000 < (76378088431783510844653957653585828647846761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17909066992926256249000118453004632519233535 rfl
  have hInt18 : (76378088431783510844653957653585828647846761 : Int) * 1099511627776 ≤ (810312217196 : Int) * 103637332075202285049571515723820417600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85728265082276028800571397270815785080766464 rfl
  have hBridge19 : (rup (q11EdgeS003G019082F04LogArgument / pow2z q11EdgeS003G019082F04LogK)) = N3.frac (810312217196) 1099511627776 := root129_rup_cert (810312217196 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G019082F04LogUp = N3.frac (202578054299) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (810312217196 : Int) * 274877906944 = (202578054299 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G019082F04LogArgument / pow2z q11EdgeS003G019082F04LogK)) = q11EdgeS003G019082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G019082F04LogY_exact : logCoordinate q11EdgeS003G019082F04LogDown = q11EdgeS003G019082F04LogY := by
  have hBridge1 : q11EdgeS003G019082F04LogDown = N3.frac (810312217195) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((810312217195 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-289199410581 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G019082F04LogDown - (1 : Rat)) = N3.frac (-289199410581) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((810312217195 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1909823844971 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G019082F04LogDown + (1 : Rat)) = N3.frac (1909823844971) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1909823844971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1909823844971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-289199410581 : Int) * 1099511627776 * (1909823844971 : Int) = (-289199410581 : Int) * 1099511627776 * (1909823844971 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G019082F04LogDown - (1 : Rat)) / (q11EdgeS003G019082F04LogDown + (1 : Rat))) = N3.frac (-289199410581) (1909823844971) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G019082F04LogDown = ((q11EdgeS003G019082F04LogDown - (1 : Rat)) / (q11EdgeS003G019082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G019082F04LogDown = N3.frac (-289199410581) (1909823844971) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G019082F04LogY = N3.frac (-289199410581) (1909823844971) := rfl
  have hInt23 : (1909823844971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1909823844971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-289199410581 : Int) * 1909823844971 = (-289199410581 : Int) * 1909823844971 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G019082F04LogDown = q11EdgeS003G019082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G019082F04LogH0 : Rat := ((35780692986679717120247839454523416462389552020704356297647405668387859704429134925661395476668234123548464670738976590301556 : Rat) / 35505513939677583518072372216751835292348517842999280094222865415104771464407664140572559413912707412195600929219321738761055)
def q11EdgeS003G019082F04LogH1 : Rat := ((9870560391640827155753792213934340076102155932123551165884677872935717758236150919163530633327101623 : Rat) / 29203199501762204009300955636081258638297253587702007486651871463487936911827402615954932795859538565)
def q11EdgeS003G019082F04LogH2 : Rat := ((542669308331478602009330459384090911976483132433287639845673902141818286496 : Rat) / 2668840121216859782308840392474020212967240015861756903489711682982531632655)
def q11EdgeS003G019082F04LogH3 : Rat := ((21285695770804082135982248306107364972880290291713 : Rat) / 146340970458124324526513220267658425273866406760091)
def q11EdgeS003G019082F04LogH4 : Rat := ((40874424998741536994717300 : Rat) / 361095284763161609957093259)
def q11EdgeS003G019082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G019082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G019082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G019082F04LogP1 : Rat := ((83636299080397814757561 : Rat) / 3647427118819814241990841)
def q11EdgeS003G019082F04LogP2 : Rat := ((6995030523865752354483777231269093317206668721 : Rat) / 13303724587102211320592110933423493206715127887281)
def q11EdgeS003G019082F04LogP3 : Rat := ((585038464970547868060802820619926045408891101506373932866977056949481 : Rat) / 48524365840306541496524370772254912963040727561122852790722030599682393321)
def q11EdgeS003G019082F04LogP4 : Rat := ((48930452029813581819695802421413679430591617908217816266237943378524671934350787074239775841 : Rat) / 176989087889467903086672458400492476595740930834557621131223463415078405526226682520938986641572961)
def q11EdgeS003G019082F04LogP5 : Rat := ((4092361920104547061629719196333570012115248696350359048032521955377929400734911590993936875137902755214570399883801 : Rat) / 645554798903228791237679494850033368951791233509077819894961189365541299352866620737682898434776498403556380531260395250201)
def q11EdgeS003G019082F04LogP6 : Rat := ((342270005495094964879496645762067642645032110310993981299561931216863278266712318266411071825474272868085762251404455935367621117386169361 : Rat) / 2354614080203908369045073279346492837530139683324268348472461530777899033335313315230912214682235635383548093803008078615602147698096119202545409041)
theorem q11EdgeS003G019082F04LogH6_exact : hsum (q11EdgeS003G019082F04LogY ^ 2) 6 0 = q11EdgeS003G019082F04LogH6 := by
  have hBridge1 : q11EdgeS003G019082F04LogY = N3.frac (-289199410581) (1909823844971) := rfl
  have hInt2 : (1909823844971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1909823844971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3647427118819814241990841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-289199410581 : Int) * (-289199410581 : Int) * (3647427118819814241990841 : Int) = (83636299080397814757561 : Int) * 1909823844971 * 1909823844971 := rfl
  have hBridge6 : (q11EdgeS003G019082F04LogY * q11EdgeS003G019082F04LogY) = N3.frac (83636299080397814757561) (3647427118819814241990841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F04LogY ^ 2) = (q11EdgeS003G019082F04LogY * q11EdgeS003G019082F04LogY) := pow_two q11EdgeS003G019082F04LogY
  have hBridge8 : (q11EdgeS003G019082F04LogY ^ 2) = N3.frac (83636299080397814757561) (3647427118819814241990841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G019082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G019082F04LogH5_exact : hsum (q11EdgeS003G019082F04LogY ^ 2) 5 1 = q11EdgeS003G019082F04LogH5 := by
  have hBridge1 : q11EdgeS003G019082F04LogY = N3.frac (-289199410581) (1909823844971) := rfl
  have hInt2 : (1909823844971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1909823844971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3647427118819814241990841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-289199410581 : Int) * (-289199410581 : Int) * (3647427118819814241990841 : Int) = (83636299080397814757561 : Int) * 1909823844971 * 1909823844971 := rfl
  have hBridge6 : (q11EdgeS003G019082F04LogY * q11EdgeS003G019082F04LogY) = N3.frac (83636299080397814757561) (3647427118819814241990841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F04LogY ^ 2) = (q11EdgeS003G019082F04LogY * q11EdgeS003G019082F04LogY) := pow_two q11EdgeS003G019082F04LogY
  have hBridge8 : (q11EdgeS003G019082F04LogY ^ 2) = N3.frac (83636299080397814757561) (3647427118819814241990841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3647427118819814241990841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (83636299080397814757561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3647427118819814241990841 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G019082F04LogY ^ 2) * q11EdgeS003G019082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G019082F04LogY ^ 2) * q11EdgeS003G019082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G019082F04LogY ^ 2) * q11EdgeS003G019082F04LogH6)) = q11EdgeS003G019082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082F04LogY ^ 2) 5 0 q11EdgeS003G019082F04LogH6 q11EdgeS003G019082F04LogH5 q11EdgeS003G019082F04LogH6_exact hBridge32
theorem q11EdgeS003G019082F04LogH4_exact : hsum (q11EdgeS003G019082F04LogY ^ 2) 4 2 = q11EdgeS003G019082F04LogH4 := by
  have hBridge1 : q11EdgeS003G019082F04LogY = N3.frac (-289199410581) (1909823844971) := rfl
  have hInt2 : (1909823844971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1909823844971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3647427118819814241990841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-289199410581 : Int) * (-289199410581 : Int) * (3647427118819814241990841 : Int) = (83636299080397814757561 : Int) * 1909823844971 * 1909823844971 := rfl
  have hBridge6 : (q11EdgeS003G019082F04LogY * q11EdgeS003G019082F04LogY) = N3.frac (83636299080397814757561) (3647427118819814241990841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F04LogY ^ 2) = (q11EdgeS003G019082F04LogY * q11EdgeS003G019082F04LogY) := pow_two q11EdgeS003G019082F04LogY
  have hBridge8 : (q11EdgeS003G019082F04LogY ^ 2) = N3.frac (83636299080397814757561) (3647427118819814241990841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082F04LogH4 = N3.frac (40874424998741536994717300) (361095284763161609957093259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3647427118819814241990841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40121698307017956661899251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (83636299080397814757561 : Int) * (1 : Int) * (40121698307017956661899251 : Int) = (83636299080397814757561 : Int) * 3647427118819814241990841 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G019082F04LogY ^ 2) * q11EdgeS003G019082F04LogH5) = N3.frac (83636299080397814757561) (40121698307017956661899251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40121698307017956661899251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (361095284763161609957093259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40121698307017956661899251 + (83636299080397814757561 : Int) * 9) * (361095284763161609957093259 : Int) = (40874424998741536994717300 : Int) * 9 * 40121698307017956661899251 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G019082F04LogY ^ 2) * q11EdgeS003G019082F04LogH5)) = N3.frac (40874424998741536994717300) (361095284763161609957093259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (361095284763161609957093259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (361095284763161609957093259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40874424998741536994717300 : Int) * 361095284763161609957093259 = (40874424998741536994717300 : Int) * 361095284763161609957093259 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G019082F04LogY ^ 2) * q11EdgeS003G019082F04LogH5)) = q11EdgeS003G019082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082F04LogY ^ 2) 4 1 q11EdgeS003G019082F04LogH5 q11EdgeS003G019082F04LogH4 q11EdgeS003G019082F04LogH5_exact hBridge32
theorem q11EdgeS003G019082F04LogH3_exact : hsum (q11EdgeS003G019082F04LogY ^ 2) 3 3 = q11EdgeS003G019082F04LogH3 := by
  have hBridge1 : q11EdgeS003G019082F04LogY = N3.frac (-289199410581) (1909823844971) := rfl
  have hInt2 : (1909823844971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1909823844971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3647427118819814241990841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-289199410581 : Int) * (-289199410581 : Int) * (3647427118819814241990841 : Int) = (83636299080397814757561 : Int) * 1909823844971 * 1909823844971 := rfl
  have hBridge6 : (q11EdgeS003G019082F04LogY * q11EdgeS003G019082F04LogY) = N3.frac (83636299080397814757561) (3647427118819814241990841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F04LogY ^ 2) = (q11EdgeS003G019082F04LogY * q11EdgeS003G019082F04LogY) := pow_two q11EdgeS003G019082F04LogY
  have hBridge8 : (q11EdgeS003G019082F04LogY ^ 2) = N3.frac (83636299080397814757561) (3647427118819814241990841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082F04LogH3 = N3.frac (21285695770804082135982248306107364972880290291713) (146340970458124324526513220267658425273866406760091) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082F04LogH4 = N3.frac (40874424998741536994717300) (361095284763161609957093259) := rfl
  have hInt19 : (3647427118819814241990841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (361095284763161609957093259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (146340970458124324526513220267658425273866406760091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (83636299080397814757561 : Int) * (40874424998741536994717300 : Int) * (146340970458124324526513220267658425273866406760091 : Int) = (379842848214892917908931125013304219470803611700 : Int) * 3647427118819814241990841 * 361095284763161609957093259 := rfl
  have hBridge23 : ((q11EdgeS003G019082F04LogY ^ 2) * q11EdgeS003G019082F04LogH4) = N3.frac (379842848214892917908931125013304219470803611700) (146340970458124324526513220267658425273866406760091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (146340970458124324526513220267658425273866406760091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (146340970458124324526513220267658425273866406760091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 146340970458124324526513220267658425273866406760091 + (379842848214892917908931125013304219470803611700 : Int) * 7) * (146340970458124324526513220267658425273866406760091 : Int) = (21285695770804082135982248306107364972880290291713 : Int) * 7 * 146340970458124324526513220267658425273866406760091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G019082F04LogY ^ 2) * q11EdgeS003G019082F04LogH4)) = N3.frac (21285695770804082135982248306107364972880290291713) (146340970458124324526513220267658425273866406760091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (146340970458124324526513220267658425273866406760091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (146340970458124324526513220267658425273866406760091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21285695770804082135982248306107364972880290291713 : Int) * 146340970458124324526513220267658425273866406760091 = (21285695770804082135982248306107364972880290291713 : Int) * 146340970458124324526513220267658425273866406760091 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G019082F04LogY ^ 2) * q11EdgeS003G019082F04LogH4)) = q11EdgeS003G019082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082F04LogY ^ 2) 3 2 q11EdgeS003G019082F04LogH4 q11EdgeS003G019082F04LogH3 q11EdgeS003G019082F04LogH4_exact hBridge32
theorem q11EdgeS003G019082F04LogH2_exact : hsum (q11EdgeS003G019082F04LogY ^ 2) 2 4 = q11EdgeS003G019082F04LogH2 := by
  have hBridge1 : q11EdgeS003G019082F04LogY = N3.frac (-289199410581) (1909823844971) := rfl
  have hInt2 : (1909823844971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1909823844971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3647427118819814241990841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-289199410581 : Int) * (-289199410581 : Int) * (3647427118819814241990841 : Int) = (83636299080397814757561 : Int) * 1909823844971 * 1909823844971 := rfl
  have hBridge6 : (q11EdgeS003G019082F04LogY * q11EdgeS003G019082F04LogY) = N3.frac (83636299080397814757561) (3647427118819814241990841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F04LogY ^ 2) = (q11EdgeS003G019082F04LogY * q11EdgeS003G019082F04LogY) := pow_two q11EdgeS003G019082F04LogY
  have hBridge8 : (q11EdgeS003G019082F04LogY ^ 2) = N3.frac (83636299080397814757561) (3647427118819814241990841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082F04LogH2 = N3.frac (542669308331478602009330459384090911976483132433287639845673902141818286496) (2668840121216859782308840392474020212967240015861756903489711682982531632655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082F04LogH3 = N3.frac (21285695770804082135982248306107364972880290291713) (146340970458124324526513220267658425273866406760091) := rfl
  have hInt19 : (3647427118819814241990841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (146340970458124324526513220267658425273866406760091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (533768024243371956461768078494804042593448003172351380697942336596506326531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (83636299080397814757561 : Int) * (21285695770804082135982248306107364972880290291713 : Int) * (533768024243371956461768078494804042593448003172351380697942336596506326531 : Int) = (1780256817621329109512476177857373876607025852187251829546313109062391993 : Int) * 3647427118819814241990841 * 146340970458124324526513220267658425273866406760091 := rfl
  have hBridge23 : ((q11EdgeS003G019082F04LogY ^ 2) * q11EdgeS003G019082F04LogH3) = N3.frac (1780256817621329109512476177857373876607025852187251829546313109062391993) (533768024243371956461768078494804042593448003172351380697942336596506326531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (533768024243371956461768078494804042593448003172351380697942336596506326531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2668840121216859782308840392474020212967240015861756903489711682982531632655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 533768024243371956461768078494804042593448003172351380697942336596506326531 + (1780256817621329109512476177857373876607025852187251829546313109062391993 : Int) * 5) * (2668840121216859782308840392474020212967240015861756903489711682982531632655 : Int) = (542669308331478602009330459384090911976483132433287639845673902141818286496 : Int) * 5 * 533768024243371956461768078494804042593448003172351380697942336596506326531 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G019082F04LogY ^ 2) * q11EdgeS003G019082F04LogH3)) = N3.frac (542669308331478602009330459384090911976483132433287639845673902141818286496) (2668840121216859782308840392474020212967240015861756903489711682982531632655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2668840121216859782308840392474020212967240015861756903489711682982531632655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2668840121216859782308840392474020212967240015861756903489711682982531632655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (542669308331478602009330459384090911976483132433287639845673902141818286496 : Int) * 2668840121216859782308840392474020212967240015861756903489711682982531632655 = (542669308331478602009330459384090911976483132433287639845673902141818286496 : Int) * 2668840121216859782308840392474020212967240015861756903489711682982531632655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G019082F04LogY ^ 2) * q11EdgeS003G019082F04LogH3)) = q11EdgeS003G019082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082F04LogY ^ 2) 2 3 q11EdgeS003G019082F04LogH3 q11EdgeS003G019082F04LogH2 q11EdgeS003G019082F04LogH3_exact hBridge32
theorem q11EdgeS003G019082F04LogH1_exact : hsum (q11EdgeS003G019082F04LogY ^ 2) 1 5 = q11EdgeS003G019082F04LogH1 := by
  have hBridge1 : q11EdgeS003G019082F04LogY = N3.frac (-289199410581) (1909823844971) := rfl
  have hInt2 : (1909823844971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1909823844971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3647427118819814241990841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-289199410581 : Int) * (-289199410581 : Int) * (3647427118819814241990841 : Int) = (83636299080397814757561 : Int) * 1909823844971 * 1909823844971 := rfl
  have hBridge6 : (q11EdgeS003G019082F04LogY * q11EdgeS003G019082F04LogY) = N3.frac (83636299080397814757561) (3647427118819814241990841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F04LogY ^ 2) = (q11EdgeS003G019082F04LogY * q11EdgeS003G019082F04LogY) := pow_two q11EdgeS003G019082F04LogY
  have hBridge8 : (q11EdgeS003G019082F04LogY ^ 2) = N3.frac (83636299080397814757561) (3647427118819814241990841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082F04LogH1 = N3.frac (9870560391640827155753792213934340076102155932123551165884677872935717758236150919163530633327101623) (29203199501762204009300955636081258638297253587702007486651871463487936911827402615954932795859538565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082F04LogH2 = N3.frac (542669308331478602009330459384090911976483132433287639845673902141818286496) (2668840121216859782308840392474020212967240015861756903489711682982531632655) := rfl
  have hInt19 : (3647427118819814241990841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2668840121216859782308840392474020212967240015861756903489711682982531632655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9734399833920734669766985212027086212765751195900669162217290487829312303942467538651644265286512855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (83636299080397814757561 : Int) * (542669308331478602009330459384090911976483132433287639845673902141818286496 : Int) * (9734399833920734669766985212027086212765751195900669162217290487829312303942467538651644265286512855 : Int) = (45386852573364161995602333969084621112134912074294001222462461702135151431227793503962122680196256 : Int) * 3647427118819814241990841 * 2668840121216859782308840392474020212967240015861756903489711682982531632655 := rfl
  have hBridge23 : ((q11EdgeS003G019082F04LogY ^ 2) * q11EdgeS003G019082F04LogH2) = N3.frac (45386852573364161995602333969084621112134912074294001222462461702135151431227793503962122680196256) (9734399833920734669766985212027086212765751195900669162217290487829312303942467538651644265286512855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9734399833920734669766985212027086212765751195900669162217290487829312303942467538651644265286512855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29203199501762204009300955636081258638297253587702007486651871463487936911827402615954932795859538565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9734399833920734669766985212027086212765751195900669162217290487829312303942467538651644265286512855 + (45386852573364161995602333969084621112134912074294001222462461702135151431227793503962122680196256 : Int) * 3) * (29203199501762204009300955636081258638297253587702007486651871463487936911827402615954932795859538565 : Int) = (9870560391640827155753792213934340076102155932123551165884677872935717758236150919163530633327101623 : Int) * 3 * 9734399833920734669766985212027086212765751195900669162217290487829312303942467538651644265286512855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G019082F04LogY ^ 2) * q11EdgeS003G019082F04LogH2)) = N3.frac (9870560391640827155753792213934340076102155932123551165884677872935717758236150919163530633327101623) (29203199501762204009300955636081258638297253587702007486651871463487936911827402615954932795859538565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29203199501762204009300955636081258638297253587702007486651871463487936911827402615954932795859538565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29203199501762204009300955636081258638297253587702007486651871463487936911827402615954932795859538565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9870560391640827155753792213934340076102155932123551165884677872935717758236150919163530633327101623 : Int) * 29203199501762204009300955636081258638297253587702007486651871463487936911827402615954932795859538565 = (9870560391640827155753792213934340076102155932123551165884677872935717758236150919163530633327101623 : Int) * 29203199501762204009300955636081258638297253587702007486651871463487936911827402615954932795859538565 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G019082F04LogY ^ 2) * q11EdgeS003G019082F04LogH2)) = q11EdgeS003G019082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082F04LogY ^ 2) 1 4 q11EdgeS003G019082F04LogH2 q11EdgeS003G019082F04LogH1 q11EdgeS003G019082F04LogH2_exact hBridge32
theorem q11EdgeS003G019082F04LogH0_exact : hsum (q11EdgeS003G019082F04LogY ^ 2) 0 6 = q11EdgeS003G019082F04LogH0 := by
  have hBridge1 : q11EdgeS003G019082F04LogY = N3.frac (-289199410581) (1909823844971) := rfl
  have hInt2 : (1909823844971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1909823844971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3647427118819814241990841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-289199410581 : Int) * (-289199410581 : Int) * (3647427118819814241990841 : Int) = (83636299080397814757561 : Int) * 1909823844971 * 1909823844971 := rfl
  have hBridge6 : (q11EdgeS003G019082F04LogY * q11EdgeS003G019082F04LogY) = N3.frac (83636299080397814757561) (3647427118819814241990841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F04LogY ^ 2) = (q11EdgeS003G019082F04LogY * q11EdgeS003G019082F04LogY) := pow_two q11EdgeS003G019082F04LogY
  have hBridge8 : (q11EdgeS003G019082F04LogY ^ 2) = N3.frac (83636299080397814757561) (3647427118819814241990841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082F04LogH0 = N3.frac (35780692986679717120247839454523416462389552020704356297647405668387859704429134925661395476668234123548464670738976590301556) (35505513939677583518072372216751835292348517842999280094222865415104771464407664140572559413912707412195600929219321738761055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082F04LogH1 = N3.frac (9870560391640827155753792213934340076102155932123551165884677872935717758236150919163530633327101623) (29203199501762204009300955636081258638297253587702007486651871463487936911827402615954932795859538565) := rfl
  have hInt19 : (3647427118819814241990841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29203199501762204009300955636081258638297253587702007486651871463487936911827402615954932795859538565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35505513939677583518072372216751835292348517842999280094222865415104771464407664140572559413912707412195600929219321738761055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (83636299080397814757561 : Int) * (9870560391640827155753792213934340076102155932123551165884677872935717758236150919163530633327101623 : Int) * (35505513939677583518072372216751835292348517842999280094222865415104771464407664140572559413912707412195600929219321738761055 : Int) = (275179047002133602175467237771581170041034177705076203424540253283088240021470785088836062755526711352863741519654851540501 : Int) * 3647427118819814241990841 * 29203199501762204009300955636081258638297253587702007486651871463487936911827402615954932795859538565 := rfl
  have hBridge23 : ((q11EdgeS003G019082F04LogY ^ 2) * q11EdgeS003G019082F04LogH1) = N3.frac (275179047002133602175467237771581170041034177705076203424540253283088240021470785088836062755526711352863741519654851540501) (35505513939677583518072372216751835292348517842999280094222865415104771464407664140572559413912707412195600929219321738761055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35505513939677583518072372216751835292348517842999280094222865415104771464407664140572559413912707412195600929219321738761055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35505513939677583518072372216751835292348517842999280094222865415104771464407664140572559413912707412195600929219321738761055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 35505513939677583518072372216751835292348517842999280094222865415104771464407664140572559413912707412195600929219321738761055 + (275179047002133602175467237771581170041034177705076203424540253283088240021470785088836062755526711352863741519654851540501 : Int) * 1) * (35505513939677583518072372216751835292348517842999280094222865415104771464407664140572559413912707412195600929219321738761055 : Int) = (35780692986679717120247839454523416462389552020704356297647405668387859704429134925661395476668234123548464670738976590301556 : Int) * 1 * 35505513939677583518072372216751835292348517842999280094222865415104771464407664140572559413912707412195600929219321738761055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G019082F04LogY ^ 2) * q11EdgeS003G019082F04LogH1)) = N3.frac (35780692986679717120247839454523416462389552020704356297647405668387859704429134925661395476668234123548464670738976590301556) (35505513939677583518072372216751835292348517842999280094222865415104771464407664140572559413912707412195600929219321738761055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35505513939677583518072372216751835292348517842999280094222865415104771464407664140572559413912707412195600929219321738761055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35505513939677583518072372216751835292348517842999280094222865415104771464407664140572559413912707412195600929219321738761055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35780692986679717120247839454523416462389552020704356297647405668387859704429134925661395476668234123548464670738976590301556 : Int) * 35505513939677583518072372216751835292348517842999280094222865415104771464407664140572559413912707412195600929219321738761055 = (35780692986679717120247839454523416462389552020704356297647405668387859704429134925661395476668234123548464670738976590301556 : Int) * 35505513939677583518072372216751835292348517842999280094222865415104771464407664140572559413912707412195600929219321738761055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G019082F04LogY ^ 2) * q11EdgeS003G019082F04LogH1)) = q11EdgeS003G019082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082F04LogY ^ 2) 0 5 q11EdgeS003G019082F04LogH1 q11EdgeS003G019082F04LogH0 q11EdgeS003G019082F04LogH1_exact hBridge32
theorem q11EdgeS003G019082F04LogP0_exact : (q11EdgeS003G019082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G019082F04LogP0 := by
  have hBridge1 : q11EdgeS003G019082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G019082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G019082F04LogP1_exact : (q11EdgeS003G019082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G019082F04LogP1 := by
  have hBridge1 : q11EdgeS003G019082F04LogP1 = N3.frac (83636299080397814757561) (3647427118819814241990841) := rfl
  have hBridge2 : q11EdgeS003G019082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G019082F04LogY = N3.frac (-289199410581) (1909823844971) := rfl
  have hInt4 : (1909823844971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1909823844971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3647427118819814241990841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-289199410581 : Int) * (-289199410581 : Int) * (3647427118819814241990841 : Int) = (83636299080397814757561 : Int) * 1909823844971 * 1909823844971 := rfl
  have hBridge8 : (q11EdgeS003G019082F04LogY * q11EdgeS003G019082F04LogY) = N3.frac (83636299080397814757561) (3647427118819814241990841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F04LogY ^ 2) = (q11EdgeS003G019082F04LogY * q11EdgeS003G019082F04LogY) := pow_two q11EdgeS003G019082F04LogY
  have hBridge10 : (q11EdgeS003G019082F04LogY ^ 2) = N3.frac (83636299080397814757561) (3647427118819814241990841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3647427118819814241990841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3647427118819814241990841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (83636299080397814757561 : Int) * (3647427118819814241990841 : Int) = (83636299080397814757561 : Int) * 1 * 3647427118819814241990841 := rfl
  have hBridge15 : (q11EdgeS003G019082F04LogP0 * (q11EdgeS003G019082F04LogY ^ 2)) = N3.frac (83636299080397814757561) (3647427118819814241990841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3647427118819814241990841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3647427118819814241990841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83636299080397814757561 : Int) * 3647427118819814241990841 = (83636299080397814757561 : Int) * 3647427118819814241990841 := rfl
  have hBridge19 : (q11EdgeS003G019082F04LogP0 * (q11EdgeS003G019082F04LogY ^ 2)) = q11EdgeS003G019082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F04LogY ^ 2) 0 q11EdgeS003G019082F04LogP0 q11EdgeS003G019082F04LogP1 q11EdgeS003G019082F04LogP0_exact hBridge19
theorem q11EdgeS003G019082F04LogP2_exact : (q11EdgeS003G019082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G019082F04LogP2 := by
  have hBridge1 : q11EdgeS003G019082F04LogP2 = N3.frac (6995030523865752354483777231269093317206668721) (13303724587102211320592110933423493206715127887281) := rfl
  have hBridge2 : q11EdgeS003G019082F04LogP1 = N3.frac (83636299080397814757561) (3647427118819814241990841) := rfl
  have hBridge3 : q11EdgeS003G019082F04LogY = N3.frac (-289199410581) (1909823844971) := rfl
  have hInt4 : (1909823844971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1909823844971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3647427118819814241990841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-289199410581 : Int) * (-289199410581 : Int) * (3647427118819814241990841 : Int) = (83636299080397814757561 : Int) * 1909823844971 * 1909823844971 := rfl
  have hBridge8 : (q11EdgeS003G019082F04LogY * q11EdgeS003G019082F04LogY) = N3.frac (83636299080397814757561) (3647427118819814241990841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F04LogY ^ 2) = (q11EdgeS003G019082F04LogY * q11EdgeS003G019082F04LogY) := pow_two q11EdgeS003G019082F04LogY
  have hBridge10 : (q11EdgeS003G019082F04LogY ^ 2) = N3.frac (83636299080397814757561) (3647427118819814241990841) := hBridge9.trans hBridge8
  have hInt11 : (3647427118819814241990841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3647427118819814241990841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13303724587102211320592110933423493206715127887281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (83636299080397814757561 : Int) * (83636299080397814757561 : Int) * (13303724587102211320592110933423493206715127887281 : Int) = (6995030523865752354483777231269093317206668721 : Int) * 3647427118819814241990841 * 3647427118819814241990841 := rfl
  have hBridge15 : (q11EdgeS003G019082F04LogP1 * (q11EdgeS003G019082F04LogY ^ 2)) = N3.frac (6995030523865752354483777231269093317206668721) (13303724587102211320592110933423493206715127887281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13303724587102211320592110933423493206715127887281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13303724587102211320592110933423493206715127887281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6995030523865752354483777231269093317206668721 : Int) * 13303724587102211320592110933423493206715127887281 = (6995030523865752354483777231269093317206668721 : Int) * 13303724587102211320592110933423493206715127887281 := rfl
  have hBridge19 : (q11EdgeS003G019082F04LogP1 * (q11EdgeS003G019082F04LogY ^ 2)) = q11EdgeS003G019082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F04LogY ^ 2) 1 q11EdgeS003G019082F04LogP1 q11EdgeS003G019082F04LogP2 q11EdgeS003G019082F04LogP1_exact hBridge19
theorem q11EdgeS003G019082F04LogP3_exact : (q11EdgeS003G019082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G019082F04LogP3 := by
  have hBridge1 : q11EdgeS003G019082F04LogP3 = N3.frac (585038464970547868060802820619926045408891101506373932866977056949481) (48524365840306541496524370772254912963040727561122852790722030599682393321) := rfl
  have hBridge2 : q11EdgeS003G019082F04LogP2 = N3.frac (6995030523865752354483777231269093317206668721) (13303724587102211320592110933423493206715127887281) := rfl
  have hBridge3 : q11EdgeS003G019082F04LogY = N3.frac (-289199410581) (1909823844971) := rfl
  have hInt4 : (1909823844971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1909823844971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3647427118819814241990841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-289199410581 : Int) * (-289199410581 : Int) * (3647427118819814241990841 : Int) = (83636299080397814757561 : Int) * 1909823844971 * 1909823844971 := rfl
  have hBridge8 : (q11EdgeS003G019082F04LogY * q11EdgeS003G019082F04LogY) = N3.frac (83636299080397814757561) (3647427118819814241990841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F04LogY ^ 2) = (q11EdgeS003G019082F04LogY * q11EdgeS003G019082F04LogY) := pow_two q11EdgeS003G019082F04LogY
  have hBridge10 : (q11EdgeS003G019082F04LogY ^ 2) = N3.frac (83636299080397814757561) (3647427118819814241990841) := hBridge9.trans hBridge8
  have hInt11 : (13303724587102211320592110933423493206715127887281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3647427118819814241990841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (48524365840306541496524370772254912963040727561122852790722030599682393321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6995030523865752354483777231269093317206668721 : Int) * (83636299080397814757561 : Int) * (48524365840306541496524370772254912963040727561122852790722030599682393321 : Int) = (585038464970547868060802820619926045408891101506373932866977056949481 : Int) * 13303724587102211320592110933423493206715127887281 * 3647427118819814241990841 := rfl
  have hBridge15 : (q11EdgeS003G019082F04LogP2 * (q11EdgeS003G019082F04LogY ^ 2)) = N3.frac (585038464970547868060802820619926045408891101506373932866977056949481) (48524365840306541496524370772254912963040727561122852790722030599682393321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (48524365840306541496524370772254912963040727561122852790722030599682393321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (48524365840306541496524370772254912963040727561122852790722030599682393321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (585038464970547868060802820619926045408891101506373932866977056949481 : Int) * 48524365840306541496524370772254912963040727561122852790722030599682393321 = (585038464970547868060802820619926045408891101506373932866977056949481 : Int) * 48524365840306541496524370772254912963040727561122852790722030599682393321 := rfl
  have hBridge19 : (q11EdgeS003G019082F04LogP2 * (q11EdgeS003G019082F04LogY ^ 2)) = q11EdgeS003G019082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F04LogY ^ 2) 2 q11EdgeS003G019082F04LogP2 q11EdgeS003G019082F04LogP3 q11EdgeS003G019082F04LogP2_exact hBridge19
theorem q11EdgeS003G019082F04LogP4_exact : (q11EdgeS003G019082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G019082F04LogP4 := by
  have hBridge1 : q11EdgeS003G019082F04LogP4 = N3.frac (48930452029813581819695802421413679430591617908217816266237943378524671934350787074239775841) (176989087889467903086672458400492476595740930834557621131223463415078405526226682520938986641572961) := rfl
  have hBridge2 : q11EdgeS003G019082F04LogP3 = N3.frac (585038464970547868060802820619926045408891101506373932866977056949481) (48524365840306541496524370772254912963040727561122852790722030599682393321) := rfl
  have hBridge3 : q11EdgeS003G019082F04LogY = N3.frac (-289199410581) (1909823844971) := rfl
  have hInt4 : (1909823844971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1909823844971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3647427118819814241990841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-289199410581 : Int) * (-289199410581 : Int) * (3647427118819814241990841 : Int) = (83636299080397814757561 : Int) * 1909823844971 * 1909823844971 := rfl
  have hBridge8 : (q11EdgeS003G019082F04LogY * q11EdgeS003G019082F04LogY) = N3.frac (83636299080397814757561) (3647427118819814241990841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F04LogY ^ 2) = (q11EdgeS003G019082F04LogY * q11EdgeS003G019082F04LogY) := pow_two q11EdgeS003G019082F04LogY
  have hBridge10 : (q11EdgeS003G019082F04LogY ^ 2) = N3.frac (83636299080397814757561) (3647427118819814241990841) := hBridge9.trans hBridge8
  have hInt11 : (48524365840306541496524370772254912963040727561122852790722030599682393321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3647427118819814241990841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (176989087889467903086672458400492476595740930834557621131223463415078405526226682520938986641572961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (585038464970547868060802820619926045408891101506373932866977056949481 : Int) * (83636299080397814757561 : Int) * (176989087889467903086672458400492476595740930834557621131223463415078405526226682520938986641572961 : Int) = (48930452029813581819695802421413679430591617908217816266237943378524671934350787074239775841 : Int) * 48524365840306541496524370772254912963040727561122852790722030599682393321 * 3647427118819814241990841 := rfl
  have hBridge15 : (q11EdgeS003G019082F04LogP3 * (q11EdgeS003G019082F04LogY ^ 2)) = N3.frac (48930452029813581819695802421413679430591617908217816266237943378524671934350787074239775841) (176989087889467903086672458400492476595740930834557621131223463415078405526226682520938986641572961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (176989087889467903086672458400492476595740930834557621131223463415078405526226682520938986641572961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (176989087889467903086672458400492476595740930834557621131223463415078405526226682520938986641572961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48930452029813581819695802421413679430591617908217816266237943378524671934350787074239775841 : Int) * 176989087889467903086672458400492476595740930834557621131223463415078405526226682520938986641572961 = (48930452029813581819695802421413679430591617908217816266237943378524671934350787074239775841 : Int) * 176989087889467903086672458400492476595740930834557621131223463415078405526226682520938986641572961 := rfl
  have hBridge19 : (q11EdgeS003G019082F04LogP3 * (q11EdgeS003G019082F04LogY ^ 2)) = q11EdgeS003G019082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F04LogY ^ 2) 3 q11EdgeS003G019082F04LogP3 q11EdgeS003G019082F04LogP4 q11EdgeS003G019082F04LogP3_exact hBridge19
theorem q11EdgeS003G019082F04LogP5_exact : (q11EdgeS003G019082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G019082F04LogP5 := by
  have hBridge1 : q11EdgeS003G019082F04LogP5 = N3.frac (4092361920104547061629719196333570012115248696350359048032521955377929400734911590993936875137902755214570399883801) (645554798903228791237679494850033368951791233509077819894961189365541299352866620737682898434776498403556380531260395250201) := rfl
  have hBridge2 : q11EdgeS003G019082F04LogP4 = N3.frac (48930452029813581819695802421413679430591617908217816266237943378524671934350787074239775841) (176989087889467903086672458400492476595740930834557621131223463415078405526226682520938986641572961) := rfl
  have hBridge3 : q11EdgeS003G019082F04LogY = N3.frac (-289199410581) (1909823844971) := rfl
  have hInt4 : (1909823844971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1909823844971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3647427118819814241990841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-289199410581 : Int) * (-289199410581 : Int) * (3647427118819814241990841 : Int) = (83636299080397814757561 : Int) * 1909823844971 * 1909823844971 := rfl
  have hBridge8 : (q11EdgeS003G019082F04LogY * q11EdgeS003G019082F04LogY) = N3.frac (83636299080397814757561) (3647427118819814241990841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F04LogY ^ 2) = (q11EdgeS003G019082F04LogY * q11EdgeS003G019082F04LogY) := pow_two q11EdgeS003G019082F04LogY
  have hBridge10 : (q11EdgeS003G019082F04LogY ^ 2) = N3.frac (83636299080397814757561) (3647427118819814241990841) := hBridge9.trans hBridge8
  have hInt11 : (176989087889467903086672458400492476595740930834557621131223463415078405526226682520938986641572961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3647427118819814241990841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (645554798903228791237679494850033368951791233509077819894961189365541299352866620737682898434776498403556380531260395250201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48930452029813581819695802421413679430591617908217816266237943378524671934350787074239775841 : Int) * (83636299080397814757561 : Int) * (645554798903228791237679494850033368951791233509077819894961189365541299352866620737682898434776498403556380531260395250201 : Int) = (4092361920104547061629719196333570012115248696350359048032521955377929400734911590993936875137902755214570399883801 : Int) * 176989087889467903086672458400492476595740930834557621131223463415078405526226682520938986641572961 * 3647427118819814241990841 := rfl
  have hBridge15 : (q11EdgeS003G019082F04LogP4 * (q11EdgeS003G019082F04LogY ^ 2)) = N3.frac (4092361920104547061629719196333570012115248696350359048032521955377929400734911590993936875137902755214570399883801) (645554798903228791237679494850033368951791233509077819894961189365541299352866620737682898434776498403556380531260395250201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (645554798903228791237679494850033368951791233509077819894961189365541299352866620737682898434776498403556380531260395250201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (645554798903228791237679494850033368951791233509077819894961189365541299352866620737682898434776498403556380531260395250201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4092361920104547061629719196333570012115248696350359048032521955377929400734911590993936875137902755214570399883801 : Int) * 645554798903228791237679494850033368951791233509077819894961189365541299352866620737682898434776498403556380531260395250201 = (4092361920104547061629719196333570012115248696350359048032521955377929400734911590993936875137902755214570399883801 : Int) * 645554798903228791237679494850033368951791233509077819894961189365541299352866620737682898434776498403556380531260395250201 := rfl
  have hBridge19 : (q11EdgeS003G019082F04LogP4 * (q11EdgeS003G019082F04LogY ^ 2)) = q11EdgeS003G019082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F04LogY ^ 2) 4 q11EdgeS003G019082F04LogP4 q11EdgeS003G019082F04LogP5 q11EdgeS003G019082F04LogP4_exact hBridge19
theorem q11EdgeS003G019082F04LogP6_exact : (q11EdgeS003G019082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G019082F04LogP6 := by
  have hBridge1 : q11EdgeS003G019082F04LogP6 = N3.frac (342270005495094964879496645762067642645032110310993981299561931216863278266712318266411071825474272868085762251404455935367621117386169361) (2354614080203908369045073279346492837530139683324268348472461530777899033335313315230912214682235635383548093803008078615602147698096119202545409041) := rfl
  have hBridge2 : q11EdgeS003G019082F04LogP5 = N3.frac (4092361920104547061629719196333570012115248696350359048032521955377929400734911590993936875137902755214570399883801) (645554798903228791237679494850033368951791233509077819894961189365541299352866620737682898434776498403556380531260395250201) := rfl
  have hBridge3 : q11EdgeS003G019082F04LogY = N3.frac (-289199410581) (1909823844971) := rfl
  have hInt4 : (1909823844971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1909823844971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3647427118819814241990841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-289199410581 : Int) * (-289199410581 : Int) * (3647427118819814241990841 : Int) = (83636299080397814757561 : Int) * 1909823844971 * 1909823844971 := rfl
  have hBridge8 : (q11EdgeS003G019082F04LogY * q11EdgeS003G019082F04LogY) = N3.frac (83636299080397814757561) (3647427118819814241990841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F04LogY ^ 2) = (q11EdgeS003G019082F04LogY * q11EdgeS003G019082F04LogY) := pow_two q11EdgeS003G019082F04LogY
  have hBridge10 : (q11EdgeS003G019082F04LogY ^ 2) = N3.frac (83636299080397814757561) (3647427118819814241990841) := hBridge9.trans hBridge8
  have hInt11 : (645554798903228791237679494850033368951791233509077819894961189365541299352866620737682898434776498403556380531260395250201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3647427118819814241990841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2354614080203908369045073279346492837530139683324268348472461530777899033335313315230912214682235635383548093803008078615602147698096119202545409041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4092361920104547061629719196333570012115248696350359048032521955377929400734911590993936875137902755214570399883801 : Int) * (83636299080397814757561 : Int) * (2354614080203908369045073279346492837530139683324268348472461530777899033335313315230912214682235635383548093803008078615602147698096119202545409041 : Int) = (342270005495094964879496645762067642645032110310993981299561931216863278266712318266411071825474272868085762251404455935367621117386169361 : Int) * 645554798903228791237679494850033368951791233509077819894961189365541299352866620737682898434776498403556380531260395250201 * 3647427118819814241990841 := rfl
  have hBridge15 : (q11EdgeS003G019082F04LogP5 * (q11EdgeS003G019082F04LogY ^ 2)) = N3.frac (342270005495094964879496645762067642645032110310993981299561931216863278266712318266411071825474272868085762251404455935367621117386169361) (2354614080203908369045073279346492837530139683324268348472461530777899033335313315230912214682235635383548093803008078615602147698096119202545409041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2354614080203908369045073279346492837530139683324268348472461530777899033335313315230912214682235635383548093803008078615602147698096119202545409041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2354614080203908369045073279346492837530139683324268348472461530777899033335313315230912214682235635383548093803008078615602147698096119202545409041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (342270005495094964879496645762067642645032110310993981299561931216863278266712318266411071825474272868085762251404455935367621117386169361 : Int) * 2354614080203908369045073279346492837530139683324268348472461530777899033335313315230912214682235635383548093803008078615602147698096119202545409041 = (342270005495094964879496645762067642645032110310993981299561931216863278266712318266411071825474272868085762251404455935367621117386169361 : Int) * 2354614080203908369045073279346492837530139683324268348472461530777899033335313315230912214682235635383548093803008078615602147698096119202545409041 := rfl
  have hBridge19 : (q11EdgeS003G019082F04LogP5 * (q11EdgeS003G019082F04LogY ^ 2)) = q11EdgeS003G019082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F04LogY ^ 2) 5 q11EdgeS003G019082F04LogP5 q11EdgeS003G019082F04LogP6 q11EdgeS003G019082F04LogP5_exact hBridge19
def q11EdgeS003G019082F04LogPositive : QI := ⟨((1059291856533 : Rat) / 274877906944), ((4237167426233 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G019082F04LogPositive_exact : logPos q11EdgeS003G019082F04LogArgument q11EdgeS003G019082F04LogK = q11EdgeS003G019082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G019082F04LogArgument q11EdgeS003G019082F04LogK q11EdgeS003G019082F04LogDown q11EdgeS003G019082F04LogUp q11EdgeS003G019082F04LogY q11EdgeS003G019082F04LogH0 q11EdgeS003G019082F04LogP6 q11EdgeS003G019082F04LogPositive
    q11EdgeS003G019082F04LogDown_exact q11EdgeS003G019082F04LogUp_exact q11EdgeS003G019082F04LogY_exact q11EdgeS003G019082F04LogH0_exact q11EdgeS003G019082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082F04LogDown = N3.frac (810312217195) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G019082F04LogUp = N3.frac (202578054299) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G019082F04LogY = N3.frac (-289199410581) (1909823844971) := rfl
  have hBridge7 : q11EdgeS003G019082F04LogH0 = N3.frac (35780692986679717120247839454523416462389552020704356297647405668387859704429134925661395476668234123548464670738976590301556) (35505513939677583518072372216751835292348517842999280094222865415104771464407664140572559413912707412195600929219321738761055) := rfl
  have hBridge8 : q11EdgeS003G019082F04LogP6 = N3.frac (342270005495094964879496645762067642645032110310993981299561931216863278266712318266411071825474272868085762251404455935367621117386169361) (2354614080203908369045073279346492837530139683324268348472461530777899033335313315230912214682235635383548093803008078615602147698096119202545409041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (810312217195 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 810312217194 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G019082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1909823844971 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1909823844970 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-289199410581 : Int) * 1 < (0 : Int) * 1909823844971 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289199410580 rfl
  have hBridge16 : q11EdgeS003G019082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G019082F04LogY) = N3.frac (289199410581) (1909823844971) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-289199410581) (1909823844971))
  have hInt18 : (1909823844971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (35505513939677583518072372216751835292348517842999280094222865415104771464407664140572559413912707412195600929219321738761055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (67809277149946480710542954973244064694553942203489884424333695991260452618963287403949083661293109141315933943773545464465363265932404405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-289199410581 : Int) * (35780692986679717120247839454523416462389552020704356297647405668387859704429134925661395476668234123548464670738976590301556 : Int) * (67809277149946480710542954973244064694553942203489884424333695991260452618963287403949083661293109141315933943773545464465363265932404405 : Int) = (-10347755321927494675403489870886888595185450599200337349738645116261567371017026695584996823438392846216327114965214267618367116247164036 : Int) * 1909823844971 * 35505513939677583518072372216751835292348517842999280094222865415104771464407664140572559413912707412195600929219321738761055 := rfl
  have hBridge22 : (q11EdgeS003G019082F04LogY * q11EdgeS003G019082F04LogH0) = N3.frac (-10347755321927494675403489870886888595185450599200337349738645116261567371017026695584996823438392846216327114965214267618367116247164036) (67809277149946480710542954973244064694553942203489884424333695991260452618963287403949083661293109141315933943773545464465363265932404405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (67809277149946480710542954973244064694553942203489884424333695991260452618963287403949083661293109141315933943773545464465363265932404405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67809277149946480710542954973244064694553942203489884424333695991260452618963287403949083661293109141315933943773545464465363265932404405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-10347755321927494675403489870886888595185450599200337349738645116261567371017026695584996823438392846216327114965214267618367116247164036 : Int) * (67809277149946480710542954973244064694553942203489884424333695991260452618963287403949083661293109141315933943773545464465363265932404405 : Int) = (-20695510643854989350806979741773777190370901198400674699477290232523134742034053391169993646876785692432654229930428535236734232494328072 : Int) * 1 * 67809277149946480710542954973244064694553942203489884424333695991260452618963287403949083661293109141315933943773545464465363265932404405 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G019082F04LogY * q11EdgeS003G019082F04LogH0)) = N3.frac (-20695510643854989350806979741773777190370901198400674699477290232523134742034053391169993646876785692432654229930428535236734232494328072) (67809277149946480710542954973244064694553942203489884424333695991260452618963287403949083661293109141315933943773545464465363265932404405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1909823844971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2354614080203908369045073279346492837530139683324268348472461530777899033335313315230912214682235635383548093803008078615602147698096119202545409041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4496898116077882857071427485965970913135723381105062508275072575219131588473672178007273742560196260138441036823158666547424336427183367271738819424906565782811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (289199410581 : Int) * (342270005495094964879496645762067642645032110310993981299561931216863278266712318266411071825474272868085762251404455935367621117386169361 : Int) * (4496898116077882857071427485965970913135723381105062508275072575219131588473672178007273742560196260138441036823158666547424336427183367271738819424906565782811 : Int) = (98984283848737094929771325646356513820795426109758031996071846901422924162396589755338161702179615414229962808864268195945303058700208790562641408741 : Int) * 1909823844971 * 2354614080203908369045073279346492837530139683324268348472461530777899033335313315230912214682235635383548093803008078615602147698096119202545409041 := rfl
  have hBridge32 : ((-q11EdgeS003G019082F04LogY) * q11EdgeS003G019082F04LogP6) = N3.frac (98984283848737094929771325646356513820795426109758031996071846901422924162396589755338161702179615414229962808864268195945303058700208790562641408741) (4496898116077882857071427485965970913135723381105062508275072575219131588473672178007273742560196260138441036823158666547424336427183367271738819424906565782811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1909823844971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1909823844971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3647427118819814241990841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-289199410581 : Int) * (-289199410581 : Int) * (3647427118819814241990841 : Int) = (83636299080397814757561 : Int) * 1909823844971 * 1909823844971 := rfl
  have hBridge37 : (q11EdgeS003G019082F04LogY * q11EdgeS003G019082F04LogY) = N3.frac (83636299080397814757561) (3647427118819814241990841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G019082F04LogY ^ 2) = (q11EdgeS003G019082F04LogY * q11EdgeS003G019082F04LogY) := pow_two q11EdgeS003G019082F04LogY
  have hBridge39 : (q11EdgeS003G019082F04LogY ^ 2) = N3.frac (83636299080397814757561) (3647427118819814241990841) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3647427118819814241990841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3647427118819814241990841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3647427118819814241990841 - (83636299080397814757561 : Int) * 1) * (3647427118819814241990841 : Int) = (3563790819739416427233280 : Int) * 1 * 3647427118819814241990841 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G019082F04LogY ^ 2)) = N3.frac (3563790819739416427233280) (3647427118819814241990841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4496898116077882857071427485965970913135723381105062508275072575219131588473672178007273742560196260138441036823158666547424336427183367271738819424906565782811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3647427118819814241990841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4393783261820819049837787229464203571294306290483930501556837579543727252096662920927453699980603288038861275722362654485454314645277915462498671388015858810880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3563790819739416427233280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (98984283848737094929771325646356513820795426109758031996071846901422924162396589755338161702179615414229962808864268195945303058700208790562641408741 : Int) * 3647427118819814241990841 * (4393783261820819049837787229464203571294306290483930501556837579543727252096662920927453699980603288038861275722362654485454314645277915462498671388015858810880 : Int) = (98984283848737094929771325646356513820795426109758031996071846901422924162396589755338161702179615414229962808864268195945303058700208790562641408741 : Int) * 4496898116077882857071427485965970913135723381105062508275072575219131588473672178007273742560196260138441036823158666547424336427183367271738819424906565782811 * (3563790819739416427233280 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G019082F04LogY) * q11EdgeS003G019082F04LogP6) / ((1 : Rat) - (q11EdgeS003G019082F04LogY ^ 2))) = N3.frac (98984283848737094929771325646356513820795426109758031996071846901422924162396589755338161702179615414229962808864268195945303058700208790562641408741) (4393783261820819049837787229464203571294306290483930501556837579543727252096662920927453699980603288038861275722362654485454314645277915462498671388015858810880) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4393783261820819049837787229464203571294306290483930501556837579543727252096662920927453699980603288038861275722362654485454314645277915462498671388015858810880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2196891630910409524918893614732101785647153145241965250778418789771863626048331460463726849990301644019430637861181327242727157322638957731249335694007929405440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (98984283848737094929771325646356513820795426109758031996071846901422924162396589755338161702179615414229962808864268195945303058700208790562641408741 : Int) * (2196891630910409524918893614732101785647153145241965250778418789771863626048331460463726849990301644019430637861181327242727157322638957731249335694007929405440 : Int) = (98984283848737094929771325646356513820795426109758031996071846901422924162396589755338161702179615414229962808864268195945303058700208790562641408741 : Int) * 1 * 4393783261820819049837787229464203571294306290483930501556837579543727252096662920927453699980603288038861275722362654485454314645277915462498671388015858810880 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G019082F04LogY) * q11EdgeS003G019082F04LogP6) / ((1 : Rat) - (q11EdgeS003G019082F04LogY ^ 2)))) = N3.frac (98984283848737094929771325646356513820795426109758031996071846901422924162396589755338161702179615414229962808864268195945303058700208790562641408741) (2196891630910409524918893614732101785647153145241965250778418789771863626048331460463726849990301644019430637861181327242727157322638957731249335694007929405440) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS003G019082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS003G019082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G019082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G019082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((202578054299 : Int) * 1099511627776 - (810312217195 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G019082F04LogUp - q11EdgeS003G019082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (810312217195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (810312217195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (810312217195 : Int) = (1 : Int) * 1099511627776 * (810312217195 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G019082F04LogUp - q11EdgeS003G019082F04LogDown) / q11EdgeS003G019082F04LogDown) = N3.frac (1) (810312217195) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (67809277149946480710542954973244064694553942203489884424333695991260452618963287403949083661293109141315933943773545464465363265932404405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2196891630910409524918893614732101785647153145241965250778418789771863626048331460463726849990301644019430637861181327242727157322638957731249335694007929405440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (24165807940014504774107829762053119642118684597661617758562606687490499886531646065100995349893318084213737016472994599669998730549028535043742692634087223459840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-20695510643854989350806979741773777190370901198400674699477290232523134742034053391169993646876785692432654229930428535236734232494328072 : Int) * 2196891630910409524918893614732101785647153145241965250778418789771863626048331460463726849990301644019430637861181327242727157322638957731249335694007929405440 - (98984283848737094929771325646356513820795426109758031996071846901422924162396589755338161702179615414229962808864268195945303058700208790562641408741 : Int) * 67809277149946480710542954973244064694553942203489884424333695991260452618963287403949083661293109141315933943773545464465363265932404405) * (24165807940014504774107829762053119642118684597661617758562606687490499886531646065100995349893318084213737016472994599669998730549028535043742692634087223459840 : Int) = (-7375447085327806157915733954202246219017465062246305616133730338147193206318573226990844724356286868924027731987956282673964445572204118306416265748220615159767 : Int) * 67809277149946480710542954973244064694553942203489884424333695991260452618963287403949083661293109141315933943773545464465363265932404405 * 2196891630910409524918893614732101785647153145241965250778418789771863626048331460463726849990301644019430637861181327242727157322638957731249335694007929405440 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G019082F04LogY * q11EdgeS003G019082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G019082F04LogY) * q11EdgeS003G019082F04LogP6) / ((1 : Rat) - (q11EdgeS003G019082F04LogY ^ 2))))) = N3.frac (-7375447085327806157915733954202246219017465062246305616133730338147193206318573226990844724356286868924027731987956282673964445572204118306416265748220615159767) (24165807940014504774107829762053119642118684597661617758562606687490499886531646065100995349893318084213737016472994599669998730549028535043742692634087223459840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G019082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (24165807940014504774107829762053119642118684597661617758562606687490499886531646065100995349893318084213737016472994599669998730549028535043742692634087223459840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2304631036759806134615691162305175747119778117910539413315067929028558720257916075239276442517597015782712651870059452025413392119315007690786618483933184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7375447085327806157915733954202246219017465062246305616133730338147193206318573226990844724356286868924027731987956282673964445572204118306416265748220615159767 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 24165807940014504774107829762053119642118684597661617758562606687490499886531646065100995349893318084213737016472994599669998730549028535043742692634087223459840) * (2304631036759806134615691162305175747119778117910539413315067929028558720257916075239276442517597015782712651870059452025413392119315007690786618483933184000000000000000000000 : Int) = (8881313586436973335971817478747929923936534980964928337118894576840459752013917710397535229567104121768441322806018643944739454398189037145598434313231444136800844012901227993 : Int) * 24165807940014504774107829762053119642118684597661617758562606687490499886531646065100995349893318084213737016472994599669998730549028535043742692634087223459840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G019082F04LogY * q11EdgeS003G019082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G019082F04LogY) * q11EdgeS003G019082F04LogP6) / ((1 : Rat) - (q11EdgeS003G019082F04LogY ^ 2))))) + ((q11EdgeS003G019082F04LogK : Rat) * L2.lo)) = N3.frac (8881313586436973335971817478747929923936534980964928337118894576840459752013917710397535229567104121768441322806018643944739454398189037145598434313231444136800844012901227993) (2304631036759806134615691162305175747119778117910539413315067929028558720257916075239276442517597015782712651870059452025413392119315007690786618483933184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (67809277149946480710542954973244064694553942203489884424333695991260452618963287403949083661293109141315933943773545464465363265932404405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2196891630910409524918893614732101785647153145241965250778418789771863626048331460463726849990301644019430637861181327242727157322638957731249335694007929405440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4833161588002900954821565952410623928423736919532323551712521337498099977306329213020199069978663616842747403294598919933999746109805707008748538526817444691968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-20695510643854989350806979741773777190370901198400674699477290232523134742034053391169993646876785692432654229930428535236734232494328072 : Int) * 2196891630910409524918893614732101785647153145241965250778418789771863626048331460463726849990301644019430637861181327242727157322638957731249335694007929405440 + (98984283848737094929771325646356513820795426109758031996071846901422924162396589755338161702179615414229962808864268195945303058700208790562641408741 : Int) * 67809277149946480710542954973244064694553942203489884424333695991260452618963287403949083661293109141315933943773545464465363265932404405) * (4833161588002900954821565952410623928423736919532323551712521337498099977306329213020199069978663616842747403294598919933999746109805707008748538526817444691968 : Int) = (-1475089416630030382648703573149455410959524351637761248343810726846722514897453779083623949947769462295215238574979420175790109052281490203002334471168500833493 : Int) * 67809277149946480710542954973244064694553942203489884424333695991260452618963287403949083661293109141315933943773545464465363265932404405 * 2196891630910409524918893614732101785647153145241965250778418789771863626048331460463726849990301644019430637861181327242727157322638957731249335694007929405440 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G019082F04LogY * q11EdgeS003G019082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082F04LogY) * q11EdgeS003G019082F04LogP6) / ((1 : Rat) - (q11EdgeS003G019082F04LogY ^ 2))))) = N3.frac (-1475089416630030382648703573149455410959524351637761248343810726846722514897453779083623949947769462295215238574979420175790109052281490203002334471168500833493) (4833161588002900954821565952410623928423736919532323551712521337498099977306329213020199069978663616842747403294598919933999746109805707008748538526817444691968) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4833161588002900954821565952410623928423736919532323551712521337498099977306329213020199069978663616842747403294598919933999746109805707008748538526817444691968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (810312217195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (24165807940014504774107829762053119642118684597661617758562606687490499886531646065100995349893318084213737016472994599669998730549028535043742692634087223459840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1475089416630030382648703573149455410959524351637761248343810726846722514897453779083623949947769462295215238574979420175790109052281490203002334471168500833493 : Int) * 810312217195 + (1 : Int) * 4833161588002900954821565952410623928423736919532323551712521337498099977306329213020199069978663616842747403294598919933999746109805707008748538526817444691968) * (24165807940014504774107829762053119642118684597661617758562606687490499886531646065100995349893318084213737016472994599669998730549028535043742692634087223459840 : Int) = (-7375447083120329077764537234932344386994661495748950378825294839413072874173846052966499411171207241785255395964088977620868888367983029602973074942351679066153 : Int) * 4833161588002900954821565952410623928423736919532323551712521337498099977306329213020199069978663616842747403294598919933999746109805707008748538526817444691968 * 810312217195 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G019082F04LogY * q11EdgeS003G019082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082F04LogY) * q11EdgeS003G019082F04LogP6) / ((1 : Rat) - (q11EdgeS003G019082F04LogY ^ 2))))) + ((q11EdgeS003G019082F04LogUp - q11EdgeS003G019082F04LogDown) / q11EdgeS003G019082F04LogDown)) = N3.frac (-7375447083120329077764537234932344386994661495748950378825294839413072874173846052966499411171207241785255395964088977620868888367983029602973074942351679066153) (24165807940014504774107829762053119642118684597661617758562606687490499886531646065100995349893318084213737016472994599669998730549028535043742692634087223459840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G019082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (24165807940014504774107829762053119642118684597661617758562606687490499886531646065100995349893318084213737016472994599669998730549028535043742692634087223459840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2304631036759806134615691162305175747119778117910539413315067929028558720257916075239276442517597015782712651870059452025413392119315007690786618483933184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7375447083120329077764537234932344386994661495748950378825294839413072874173846052966499411171207241785255395964088977620868888367983029602973074942351679066153 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 24165807940014504774107829762053119642118684597661617758562606687490499886531646065100995349893318084213737016472994599669998730549028535043742692634087223459840) * (2304631036759806134615691162305175747119778117910539413315067929028558720257916075239276442517597015782712651870059452025413392119315007690786618483933184000000000000000000000 : Int) = (8881313586647494755525210992132747892368718298632858363665482292592116287991863306534514171723349306049731215777365233372532764497128842777375547578189168450906493594410295847 : Int) * 24165807940014504774107829762053119642118684597661617758562606687490499886531646065100995349893318084213737016472994599669998730549028535043742692634087223459840 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G019082F04LogY * q11EdgeS003G019082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082F04LogY) * q11EdgeS003G019082F04LogP6) / ((1 : Rat) - (q11EdgeS003G019082F04LogY ^ 2))))) + ((q11EdgeS003G019082F04LogUp - q11EdgeS003G019082F04LogDown) / q11EdgeS003G019082F04LogDown)) + ((q11EdgeS003G019082F04LogK : Rat) * L2.hi)) = N3.frac (8881313586647494755525210992132747892368718298632858363665482292592116287991863306534514171723349306049731215777365233372532764497128842777375547578189168450906493594410295847) (2304631036759806134615691162305175747119778117910539413315067929028558720257916075239276442517597015782712651870059452025413392119315007690786618483933184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2304631036759806134615691162305175747119778117910539413315067929028558720257916075239276442517597015782712651870059452025413392119315007690786618483933184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4237167426132 : Int) * 2304631036759806134615691162305175747119778117910539413315067929028558720257916075239276442517597015782712651870059452025413392119315007690786618483933184000000000000000000000 ≤ (8881313586436973335971817478747929923936534980964928337118894576840459752013917710397535229567104121768441322806018643944739454398189037145598434313231444136800844012901227993 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 950592144209939754463736732419082459978035360836951812914813156177892246436700343324499266457086079576266241145446358081726918424942053383092552337542937755693134892727533568 rfl
  have hInt115 : (8881313586436973335971817478747929923936534980964928337118894576840459752013917710397535229567104121768441322806018643944739454398189037145598434313231444136800844012901227993 : Int) * 1099511627776 < ((4237167426132 : Int)+1) * 2304631036759806134615691162305175747119778117910539413315067929028558720257916075239276442517597015782712651870059452025413392119315007690786618483933184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1354038892549866380151954429886093287141742757073587600400254772850666473821215731914777176060510936206446410724613093943686473694372954307694066146390246244306865107272466431 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G019082F04LogY * q11EdgeS003G019082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G019082F04LogY) * q11EdgeS003G019082F04LogP6) / ((1 : Rat) - (q11EdgeS003G019082F04LogY ^ 2))))) + ((q11EdgeS003G019082F04LogK : Rat) * L2.lo))) = N3.frac (4237167426132) 1099511627776 := root129_rdn_cert (4237167426132 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2304631036759806134615691162305175747119778117910539413315067929028558720257916075239276442517597015782712651870059452025413392119315007690786618483933184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4237167426233 : Int)-1) * 2304631036759806134615691162305175747119778117910539413315067929028558720257916075239276442517597015782712651870059452025413392119315007690786618483933184000000000000000000000 < (8881313586647494755525210992132747892368718298632858363665482292592116287991863306534514171723349306049731215777365233372532764497128842777375547578189168450906493594410295847 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1958237163095263139315468458224770022698067290488561725877493494902490665585506976644544907979523383167110922558475958108833008529747161880420144371180426758581521548702646271 rfl
  have hInt119 : (8881313586647494755525210992132747892368718298632858363665482292592116287991863306534514171723349306049731215777365233372532764497128842777375547578189168450906493594410295847 : Int) * 1099511627776 ≤ (4237167426233 : Int) * 2304631036759806134615691162305175747119778117910539413315067929028558720257916075239276442517597015782712651870059452025413392119315007690786618483933184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 346393873664542995300222704080405724421710827421977687437574434126068054672409098594731534538073632615601729311583493916580383589567845810366474112752757241418478451297353728 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G019082F04LogY * q11EdgeS003G019082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082F04LogY) * q11EdgeS003G019082F04LogP6) / ((1 : Rat) - (q11EdgeS003G019082F04LogY ^ 2))))) + ((q11EdgeS003G019082F04LogUp - q11EdgeS003G019082F04LogDown) / q11EdgeS003G019082F04LogDown)) + ((q11EdgeS003G019082F04LogK : Rat) * L2.hi))) = N3.frac (4237167426233) 1099511627776 := root129_rup_cert (4237167426233 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G019082F04LogPositive.lo = N3.frac (1059291856533) (274877906944) := rfl
  have hBridge122 : q11EdgeS003G019082F04LogPositive.hi = N3.frac (4237167426233) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4237167426132 : Int) * 274877906944 = (1059291856533 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G019082F04LogY * q11EdgeS003G019082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G019082F04LogY) * q11EdgeS003G019082F04LogP6) / ((1 : Rat) - (q11EdgeS003G019082F04LogY ^ 2))))) + ((q11EdgeS003G019082F04LogK : Rat) * L2.lo))) = q11EdgeS003G019082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4237167426233 : Int) * 1099511627776 = (4237167426233 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G019082F04LogY * q11EdgeS003G019082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082F04LogY) * q11EdgeS003G019082F04LogP6) / ((1 : Rat) - (q11EdgeS003G019082F04LogY ^ 2))))) + ((q11EdgeS003G019082F04LogUp - q11EdgeS003G019082F04LogDown) / q11EdgeS003G019082F04LogDown)) + ((q11EdgeS003G019082F04LogK : Rat) * L2.hi))) = q11EdgeS003G019082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G019082F04LogValue : QI := ⟨((1059291856533 : Rat) / 274877906944), ((4237167426233 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G019082F04LogValue_exact : logI q11EdgeS003G019082F04LogArgument = q11EdgeS003G019082F04LogValue := by
  refine q11LogI082_exact q11EdgeS003G019082F04LogArgument q11EdgeS003G019082F04LogK q11EdgeS003G019082F04LogPositive q11EdgeS003G019082F04LogValue q11EdgeS003G019082F04LogK_exact q11EdgeS003G019082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082F04LogArgument = N3.frac (76378088431783510844653957653585828647846761) (1619333313675035703899554933184694025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1619333313675035703899554933184694025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1619333313675035703899554933184694024999999 rfl
  have hInt7 : (0 : Int) * 1619333313675035703899554933184694025000000 < (76378088431783510844653957653585828647846761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76378088431783510844653957653585828647846760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G019082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G019082F04LogPositive.lo = N3.frac (1059291856533) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G019082F04LogPositive.hi = N3.frac (4237167426233) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G019082F04LogValue.lo = N3.frac (1059291856533) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G019082F04LogValue.hi = N3.frac (4237167426233) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1059291856533 : Int) * 274877906944 = (1059291856533 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G019082F04LogPositive.lo = q11EdgeS003G019082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4237167426233 : Int) * 1099511627776 = (4237167426233 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G019082F04LogPositive.hi = q11EdgeS003G019082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G019082F04AtanMagnitude : Rat := ((8731002212214308947181 : Rat) / 384303008175000000000)
def q11EdgeS003G019082F04AtanReduced : Rat := ((384303008175000000000 : Rat) / 8731002212214308947181)
def q11EdgeS003G019082F04AtanRatio : Rat := ((384303008175000000000 : Rat) / 8731002212214308947181)
def q11EdgeS003G019082F04AtanDown : Rat := ((24198002463 : Rat) / 549755813888)
def q11EdgeS003G019082F04AtanUp : Rat := ((48396004927 : Rat) / 1099511627776)
def q11EdgeS003G019082F04AtanIndex : Nat := 0
theorem q11EdgeS003G019082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G019082F04AtanArgument = q11EdgeS003G019082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G019082F04AtanArgument = N3.frac (8731002212214308947181) (384303008175000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (384303008175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384303008174999999999 rfl
  have hInt5 : (0 : Int) * 384303008175000000000 ≤ (8731002212214308947181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8731002212214308947181 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G019082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G019082F04AtanMagnitude = N3.frac (8731002212214308947181) (384303008175000000000) := rfl
  have hInt8 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8731002212214308947181 : Int) * 384303008175000000000 = (8731002212214308947181 : Int) * 384303008175000000000 := rfl
  have hBridge11 : q11EdgeS003G019082F04AtanArgument = q11EdgeS003G019082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G019082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G019082F04AtanMagnitude = q11EdgeS003G019082F04AtanReduced := by
  have hBridge1 : q11EdgeS003G019082F04AtanMagnitude = N3.frac (8731002212214308947181) (384303008175000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (384303008175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384303008174999999999 rfl
  have hInt5 : (1 : Int) * 384303008175000000000 < (8731002212214308947181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8346699204039308947180 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G019082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8731002212214308947181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8731002212214308947181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 384303008175000000000 * (8731002212214308947181 : Int) = (384303008175000000000 : Int) * 1 * (8731002212214308947181 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G019082F04AtanMagnitude) = N3.frac (384303008175000000000) (8731002212214308947181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G019082F04AtanReduced = N3.frac (384303008175000000000) (8731002212214308947181) := rfl
  have hInt14 : (8731002212214308947181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8731002212214308947181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (384303008175000000000 : Int) * 8731002212214308947181 = (384303008175000000000 : Int) * 8731002212214308947181 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G019082F04AtanMagnitude) = q11EdgeS003G019082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G019082F04AtanIndex_exact : atIdx q11EdgeS003G019082F04AtanReduced = q11EdgeS003G019082F04AtanIndex := by
  have hBridge1 : q11EdgeS003G019082F04AtanReduced = N3.frac (384303008175000000000) (8731002212214308947181) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8731002212214308947181 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8731002212214308947180 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (384303008175000000000 : Int) * 8 < (1 : Int) * 8731002212214308947181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5656578146814308947180 rfl
  have hBridge13 : q11EdgeS003G019082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G019082F04AtanIndex]
theorem q11EdgeS003G019082F04AtanRatio_exact : (q11EdgeS003G019082F04AtanReduced - (q11EdgeS003G019082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G019082F04AtanReduced * ((q11EdgeS003G019082F04AtanIndex : Rat) / 4)) = q11EdgeS003G019082F04AtanRatio := by
  have hBridge1 : q11EdgeS003G019082F04AtanReduced = N3.frac (384303008175000000000) (8731002212214308947181) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G019082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G019082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G019082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G019082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8731002212214308947181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8731002212214308947181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((384303008175000000000 : Int) * 1 - (0 : Int) * 8731002212214308947181) * (8731002212214308947181 : Int) = (384303008175000000000 : Int) * 8731002212214308947181 * 1 := rfl
  have hBridge16 : (q11EdgeS003G019082F04AtanReduced - ((q11EdgeS003G019082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (384303008175000000000) (8731002212214308947181) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8731002212214308947181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (384303008175000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8731002212214308947181 * 1 := rfl
  have hBridge22 : (q11EdgeS003G019082F04AtanReduced * ((q11EdgeS003G019082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G019082F04AtanReduced * ((q11EdgeS003G019082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8731002212214308947181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8731002212214308947181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (384303008175000000000 : Int) * 1 * (8731002212214308947181 : Int) = (384303008175000000000 : Int) * 8731002212214308947181 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G019082F04AtanReduced - ((q11EdgeS003G019082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G019082F04AtanReduced * ((q11EdgeS003G019082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (384303008175000000000) (8731002212214308947181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G019082F04AtanRatio = N3.frac (384303008175000000000) (8731002212214308947181) := rfl
  have hInt35 : (8731002212214308947181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8731002212214308947181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (384303008175000000000 : Int) * 8731002212214308947181 = (384303008175000000000 : Int) * 8731002212214308947181 := rfl
  have hBridge38 : ((q11EdgeS003G019082F04AtanReduced - ((q11EdgeS003G019082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G019082F04AtanReduced * ((q11EdgeS003G019082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G019082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G019082F04AtanDown_exact : rdn q11EdgeS003G019082F04AtanRatio = q11EdgeS003G019082F04AtanDown := by
  have hBridge1 : q11EdgeS003G019082F04AtanRatio = N3.frac (384303008175000000000) (8731002212214308947181) := rfl
  have hInt2 : 0 < (8731002212214308947181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (48396004926 : Int) * 8731002212214308947181 ≤ (384303008175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6467091893342450186394 rfl
  have hInt4 : (384303008175000000000 : Int) * 1099511627776 < ((48396004926 : Int)+1) * 8731002212214308947181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2263910318871858760786 rfl
  have hBridge5 : (rdn q11EdgeS003G019082F04AtanRatio) = N3.frac (48396004926) 1099511627776 := root129_rdn_cert (48396004926 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G019082F04AtanDown = N3.frac (24198002463) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48396004926 : Int) * 549755813888 = (24198002463 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G019082F04AtanRatio) = q11EdgeS003G019082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G019082F04AtanUp_exact : rup q11EdgeS003G019082F04AtanRatio = q11EdgeS003G019082F04AtanUp := by
  have hBridge1 : q11EdgeS003G019082F04AtanRatio = N3.frac (384303008175000000000) (8731002212214308947181) := rfl
  have hInt2 : 0 < (8731002212214308947181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((48396004927 : Int)-1) * 8731002212214308947181 < (384303008175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6467091893342450186393 rfl
  have hInt4 : (384303008175000000000 : Int) * 1099511627776 ≤ (48396004927 : Int) * 8731002212214308947181 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2263910318871858760787 rfl
  have hBridge5 : (rup q11EdgeS003G019082F04AtanRatio) = N3.frac (48396004927) 1099511627776 := root129_rup_cert (48396004927 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G019082F04AtanUp = N3.frac (48396004927) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48396004927 : Int) * 1099511627776 = (48396004927 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G019082F04AtanRatio) = q11EdgeS003G019082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G019082F04AtanH0 : Rat := ((970239175498509699073269975471107510011879765612326716896512005878978027916016155371947871358844847596250597299559301533 : Rat) / (385 * 2 ^ 390))
def q11EdgeS003G019082F04AtanH1 : Rat := ((3208595278117721164470656240198444320734787647778118418779322995143085439446979673871196662927209 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS003G019082F04AtanH2 : Rat := ((2122800582505858037420741821033376759629588879686404439177300857819710493 : Rat) / (385 * 2 ^ 234))
def q11EdgeS003G019082F04AtanH3 : Rat := ((1003270702357775374459682315950832914103298171015 : Rat) / (77 * 2 ^ 156))
def q11EdgeS003G019082F04AtanH4 : Rat := ((3319276114031436043844663 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G019082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G019082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G019082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G019082F04AtanP1 : Rat := ((585543323199354066369 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G019082F04AtanP2 : Rat := ((342860983343343213990275652151855656844161 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G019082F04AtanP3 : Rat := ((200759959582259566678135541643152843604563515368021961084121409 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G019082F04AtanP4 : Rat := ((117553653899164272828055087668674809871022274051508379264125733851515581561839793921 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G019082F04AtanP5 : Rat := ((68832757158343354155950433739569888450560695284443120307802184853610167140993070164054182438072316742849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G019082F04AtanP6 : Rat := ((40304561371470494806346718061654483818073183133730258292516933284890214282152299633311156626891037263787842811602509452145281 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G019082F04AtanH6_exact : hsum (-q11EdgeS003G019082F04AtanDown ^ 2) 6 0 = q11EdgeS003G019082F04AtanH6 := by
  have hBridge1 : q11EdgeS003G019082F04AtanDown = N3.frac (24198002463) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24198002463 : Int) * (24198002463 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (585543323199354066369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G019082F04AtanDown * q11EdgeS003G019082F04AtanDown) = N3.frac (585543323199354066369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F04AtanDown ^ 2) = (q11EdgeS003G019082F04AtanDown * q11EdgeS003G019082F04AtanDown) := pow_two q11EdgeS003G019082F04AtanDown
  have hBridge8 : (q11EdgeS003G019082F04AtanDown ^ 2) = N3.frac (585543323199354066369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082F04AtanDown ^ 2)) = N3.frac (-585543323199354066369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (585543323199354066369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G019082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G019082F04AtanH5_exact : hsum (-q11EdgeS003G019082F04AtanDown ^ 2) 5 1 = q11EdgeS003G019082F04AtanH5 := by
  have hBridge1 : q11EdgeS003G019082F04AtanDown = N3.frac (24198002463) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24198002463 : Int) * (24198002463 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (585543323199354066369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G019082F04AtanDown * q11EdgeS003G019082F04AtanDown) = N3.frac (585543323199354066369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F04AtanDown ^ 2) = (q11EdgeS003G019082F04AtanDown * q11EdgeS003G019082F04AtanDown) := pow_two q11EdgeS003G019082F04AtanDown
  have hBridge8 : (q11EdgeS003G019082F04AtanDown ^ 2) = N3.frac (585543323199354066369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082F04AtanDown ^ 2)) = N3.frac (-585543323199354066369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (585543323199354066369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-585543323199354066369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G019082F04AtanDown ^ 2)) * q11EdgeS003G019082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G019082F04AtanDown ^ 2)) * q11EdgeS003G019082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G019082F04AtanDown ^ 2)) * q11EdgeS003G019082F04AtanH6)) = q11EdgeS003G019082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082F04AtanDown ^ 2) 5 0 q11EdgeS003G019082F04AtanH6 q11EdgeS003G019082F04AtanH5 q11EdgeS003G019082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5c1763b74bf3b3e3 : q11EdgeS003G019082F04AtanH4 = N3.frac (3319276114031436043844663) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G019082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F04AtanH4_exact : hsum (-q11EdgeS003G019082F04AtanDown ^ 2) 4 2 = q11EdgeS003G019082F04AtanH4 := by
  have hBridge1 : q11EdgeS003G019082F04AtanDown = N3.frac (24198002463) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24198002463 : Int) * (24198002463 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (585543323199354066369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G019082F04AtanDown * q11EdgeS003G019082F04AtanDown) = N3.frac (585543323199354066369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F04AtanDown ^ 2) = (q11EdgeS003G019082F04AtanDown * q11EdgeS003G019082F04AtanDown) := pow_two q11EdgeS003G019082F04AtanDown
  have hBridge8 : (q11EdgeS003G019082F04AtanDown ^ 2) = N3.frac (585543323199354066369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082F04AtanDown ^ 2)) = N3.frac (-585543323199354066369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (585543323199354066369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082F04AtanH4 = N3.frac (3319276114031436043844663) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5c1763b74bf3b3e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-585543323199354066369 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-585543323199354066369 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G019082F04AtanDown ^ 2)) * q11EdgeS003G019082F04AtanH5) = N3.frac (-585543323199354066369) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-585543323199354066369 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3319276114031436043844663 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G019082F04AtanDown ^ 2)) * q11EdgeS003G019082F04AtanH5)) = N3.frac (3319276114031436043844663) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3319276114031436043844663 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3319276114031436043844663 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G019082F04AtanDown ^ 2)) * q11EdgeS003G019082F04AtanH5)) = q11EdgeS003G019082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082F04AtanDown ^ 2) 4 1 q11EdgeS003G019082F04AtanH5 q11EdgeS003G019082F04AtanH4 q11EdgeS003G019082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ae7d1eceb7e3153d : q11EdgeS003G019082F04AtanH3 = N3.frac (1003270702357775374459682315950832914103298171015) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G019082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F04AtanH3_exact : hsum (-q11EdgeS003G019082F04AtanDown ^ 2) 3 3 = q11EdgeS003G019082F04AtanH3 := by
  have hBridge1 : q11EdgeS003G019082F04AtanDown = N3.frac (24198002463) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24198002463 : Int) * (24198002463 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (585543323199354066369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G019082F04AtanDown * q11EdgeS003G019082F04AtanDown) = N3.frac (585543323199354066369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F04AtanDown ^ 2) = (q11EdgeS003G019082F04AtanDown * q11EdgeS003G019082F04AtanDown) := pow_two q11EdgeS003G019082F04AtanDown
  have hBridge8 : (q11EdgeS003G019082F04AtanDown ^ 2) = N3.frac (585543323199354066369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082F04AtanDown ^ 2)) = N3.frac (-585543323199354066369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (585543323199354066369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082F04AtanH3 = N3.frac (1003270702357775374459682315950832914103298171015) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ae7d1eceb7e3153d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082F04AtanH4 = N3.frac (3319276114031436043844663) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5c1763b74bf3b3e3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-585543323199354066369 : Int) * (3319276114031436043844663 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-215953329602911686478715220230237415736493183 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082F04AtanDown ^ 2)) * q11EdgeS003G019082F04AtanH4) = N3.frac (-215953329602911686478715220230237415736493183) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-215953329602911686478715220230237415736493183 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1003270702357775374459682315950832914103298171015 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G019082F04AtanDown ^ 2)) * q11EdgeS003G019082F04AtanH4)) = N3.frac (1003270702357775374459682315950832914103298171015) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1003270702357775374459682315950832914103298171015 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1003270702357775374459682315950832914103298171015 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G019082F04AtanDown ^ 2)) * q11EdgeS003G019082F04AtanH4)) = q11EdgeS003G019082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082F04AtanDown ^ 2) 3 2 q11EdgeS003G019082F04AtanH4 q11EdgeS003G019082F04AtanH3 q11EdgeS003G019082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_94ae90daf94600f4 : q11EdgeS003G019082F04AtanH2 = N3.frac (2122800582505858037420741821033376759629588879686404439177300857819710493) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G019082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F04AtanH2_exact : hsum (-q11EdgeS003G019082F04AtanDown ^ 2) 2 4 = q11EdgeS003G019082F04AtanH2 := by
  have hBridge1 : q11EdgeS003G019082F04AtanDown = N3.frac (24198002463) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24198002463 : Int) * (24198002463 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (585543323199354066369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G019082F04AtanDown * q11EdgeS003G019082F04AtanDown) = N3.frac (585543323199354066369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F04AtanDown ^ 2) = (q11EdgeS003G019082F04AtanDown * q11EdgeS003G019082F04AtanDown) := pow_two q11EdgeS003G019082F04AtanDown
  have hBridge8 : (q11EdgeS003G019082F04AtanDown ^ 2) = N3.frac (585543323199354066369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082F04AtanDown ^ 2)) = N3.frac (-585543323199354066369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (585543323199354066369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082F04AtanH2 = N3.frac (2122800582505858037420741821033376759629588879686404439177300857819710493) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_94ae90daf94600f4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082F04AtanH3 = N3.frac (1003270702357775374459682315950832914103298171015) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ae7d1eceb7e3153d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-585543323199354066369 : Int) * (1003270702357775374459682315950832914103298171015 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-587458461127121821832596909589415945070536748414923962551320622094535 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082F04AtanDown ^ 2)) * q11EdgeS003G019082F04AtanH3) = N3.frac (-587458461127121821832596909589415945070536748414923962551320622094535) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-587458461127121821832596909589415945070536748414923962551320622094535 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2122800582505858037420741821033376759629588879686404439177300857819710493 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G019082F04AtanDown ^ 2)) * q11EdgeS003G019082F04AtanH3)) = N3.frac (2122800582505858037420741821033376759629588879686404439177300857819710493) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2122800582505858037420741821033376759629588879686404439177300857819710493 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2122800582505858037420741821033376759629588879686404439177300857819710493 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G019082F04AtanDown ^ 2)) * q11EdgeS003G019082F04AtanH3)) = q11EdgeS003G019082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082F04AtanDown ^ 2) 2 3 q11EdgeS003G019082F04AtanH3 q11EdgeS003G019082F04AtanH2 q11EdgeS003G019082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_24e9c34573b5a789 : q11EdgeS003G019082F04AtanH1 = N3.frac (3208595278117721164470656240198444320734787647778118418779322995143085439446979673871196662927209) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G019082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F04AtanH1_exact : hsum (-q11EdgeS003G019082F04AtanDown ^ 2) 1 5 = q11EdgeS003G019082F04AtanH1 := by
  have hBridge1 : q11EdgeS003G019082F04AtanDown = N3.frac (24198002463) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24198002463 : Int) * (24198002463 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (585543323199354066369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G019082F04AtanDown * q11EdgeS003G019082F04AtanDown) = N3.frac (585543323199354066369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F04AtanDown ^ 2) = (q11EdgeS003G019082F04AtanDown * q11EdgeS003G019082F04AtanDown) := pow_two q11EdgeS003G019082F04AtanDown
  have hBridge8 : (q11EdgeS003G019082F04AtanDown ^ 2) = N3.frac (585543323199354066369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082F04AtanDown ^ 2)) = N3.frac (-585543323199354066369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (585543323199354066369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082F04AtanH1 = N3.frac (3208595278117721164470656240198444320734787647778118418779322995143085439446979673871196662927209) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_24e9c34573b5a789
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082F04AtanH2 = N3.frac (2122800582505858037420741821033376759629588879686404439177300857819710493) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_94ae90daf94600f4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-585543323199354066369 : Int) * (2122800582505858037420741821033376759629588879686404439177300857819710493 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-1242991707570004710410624198536221372311983432438803674615015956933231675937259437257887709917 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082F04AtanDown ^ 2)) * q11EdgeS003G019082F04AtanH2) = N3.frac (-1242991707570004710410624198536221372311983432438803674615015956933231675937259437257887709917) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-1242991707570004710410624198536221372311983432438803674615015956933231675937259437257887709917 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3208595278117721164470656240198444320734787647778118418779322995143085439446979673871196662927209 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G019082F04AtanDown ^ 2)) * q11EdgeS003G019082F04AtanH2)) = N3.frac (3208595278117721164470656240198444320734787647778118418779322995143085439446979673871196662927209) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3208595278117721164470656240198444320734787647778118418779322995143085439446979673871196662927209 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3208595278117721164470656240198444320734787647778118418779322995143085439446979673871196662927209 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G019082F04AtanDown ^ 2)) * q11EdgeS003G019082F04AtanH2)) = q11EdgeS003G019082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082F04AtanDown ^ 2) 1 4 q11EdgeS003G019082F04AtanH2 q11EdgeS003G019082F04AtanH1 q11EdgeS003G019082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c670498f45594cc0 : q11EdgeS003G019082F04AtanH0 = N3.frac (970239175498509699073269975471107510011879765612326716896512005878978027916016155371947871358844847596250597299559301533) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G019082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F04AtanH0_exact : hsum (-q11EdgeS003G019082F04AtanDown ^ 2) 0 6 = q11EdgeS003G019082F04AtanH0 := by
  have hBridge1 : q11EdgeS003G019082F04AtanDown = N3.frac (24198002463) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24198002463 : Int) * (24198002463 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (585543323199354066369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G019082F04AtanDown * q11EdgeS003G019082F04AtanDown) = N3.frac (585543323199354066369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F04AtanDown ^ 2) = (q11EdgeS003G019082F04AtanDown * q11EdgeS003G019082F04AtanDown) := pow_two q11EdgeS003G019082F04AtanDown
  have hBridge8 : (q11EdgeS003G019082F04AtanDown ^ 2) = N3.frac (585543323199354066369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082F04AtanDown ^ 2)) = N3.frac (-585543323199354066369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (585543323199354066369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082F04AtanH0 = N3.frac (970239175498509699073269975471107510011879765612326716896512005878978027916016155371947871358844847596250597299559301533) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c670498f45594cc0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082F04AtanH1 = N3.frac (3208595278117721164470656240198444320734787647778118418779322995143085439446979673871196662927209) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_24e9c34573b5a789
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-585543323199354066369 : Int) * (3208595278117721164470656240198444320734787647778118418779322995143085439446979673871196662927209 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-626257180650268717285572596431134145285010011941889001733943601636556533675114093299649161519473793224716381600644707 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082F04AtanDown ^ 2)) * q11EdgeS003G019082F04AtanH1) = N3.frac (-626257180650268717285572596431134145285010011941889001733943601636556533675114093299649161519473793224716381600644707) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-626257180650268717285572596431134145285010011941889001733943601636556533675114093299649161519473793224716381600644707 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970239175498509699073269975471107510011879765612326716896512005878978027916016155371947871358844847596250597299559301533 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G019082F04AtanDown ^ 2)) * q11EdgeS003G019082F04AtanH1)) = N3.frac (970239175498509699073269975471107510011879765612326716896512005878978027916016155371947871358844847596250597299559301533) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970239175498509699073269975471107510011879765612326716896512005878978027916016155371947871358844847596250597299559301533 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970239175498509699073269975471107510011879765612326716896512005878978027916016155371947871358844847596250597299559301533 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G019082F04AtanDown ^ 2)) * q11EdgeS003G019082F04AtanH1)) = q11EdgeS003G019082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082F04AtanDown ^ 2) 0 5 q11EdgeS003G019082F04AtanH1 q11EdgeS003G019082F04AtanH0 q11EdgeS003G019082F04AtanH1_exact hBridge33
theorem q11EdgeS003G019082F04AtanP0_exact : (q11EdgeS003G019082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G019082F04AtanP0 := by
  have hBridge1 : q11EdgeS003G019082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G019082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8dd75348cb090d00 : q11EdgeS003G019082F04AtanP1 = N3.frac (585543323199354066369) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G019082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F04AtanP1_exact : (q11EdgeS003G019082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G019082F04AtanP1 := by
  have hBridge1 : q11EdgeS003G019082F04AtanP1 = N3.frac (585543323199354066369) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8dd75348cb090d00
  have hBridge2 : q11EdgeS003G019082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G019082F04AtanDown = N3.frac (24198002463) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24198002463 : Int) * (24198002463 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (585543323199354066369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G019082F04AtanDown * q11EdgeS003G019082F04AtanDown) = N3.frac (585543323199354066369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F04AtanDown ^ 2) = (q11EdgeS003G019082F04AtanDown * q11EdgeS003G019082F04AtanDown) := pow_two q11EdgeS003G019082F04AtanDown
  have hBridge10 : (q11EdgeS003G019082F04AtanDown ^ 2) = N3.frac (585543323199354066369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (585543323199354066369 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (585543323199354066369 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082F04AtanP0 * (q11EdgeS003G019082F04AtanDown ^ 2)) = N3.frac (585543323199354066369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (585543323199354066369 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (585543323199354066369 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082F04AtanP0 * (q11EdgeS003G019082F04AtanDown ^ 2)) = q11EdgeS003G019082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F04AtanDown ^ 2) 0 q11EdgeS003G019082F04AtanP0 q11EdgeS003G019082F04AtanP1 q11EdgeS003G019082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6d5607d81d34f7c4 : q11EdgeS003G019082F04AtanP2 = N3.frac (342860983343343213990275652151855656844161) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G019082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F04AtanP2_exact : (q11EdgeS003G019082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G019082F04AtanP2 := by
  have hBridge1 : q11EdgeS003G019082F04AtanP2 = N3.frac (342860983343343213990275652151855656844161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6d5607d81d34f7c4
  have hBridge2 : q11EdgeS003G019082F04AtanP1 = N3.frac (585543323199354066369) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8dd75348cb090d00
  have hBridge3 : q11EdgeS003G019082F04AtanDown = N3.frac (24198002463) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24198002463 : Int) * (24198002463 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (585543323199354066369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G019082F04AtanDown * q11EdgeS003G019082F04AtanDown) = N3.frac (585543323199354066369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F04AtanDown ^ 2) = (q11EdgeS003G019082F04AtanDown * q11EdgeS003G019082F04AtanDown) := pow_two q11EdgeS003G019082F04AtanDown
  have hBridge10 : (q11EdgeS003G019082F04AtanDown ^ 2) = N3.frac (585543323199354066369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (585543323199354066369 : Int) * (585543323199354066369 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (342860983343343213990275652151855656844161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082F04AtanP1 * (q11EdgeS003G019082F04AtanDown ^ 2)) = N3.frac (342860983343343213990275652151855656844161) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (342860983343343213990275652151855656844161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (342860983343343213990275652151855656844161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082F04AtanP1 * (q11EdgeS003G019082F04AtanDown ^ 2)) = q11EdgeS003G019082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F04AtanDown ^ 2) 1 q11EdgeS003G019082F04AtanP1 q11EdgeS003G019082F04AtanP2 q11EdgeS003G019082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_93181f6c7dadba54 : q11EdgeS003G019082F04AtanP3 = N3.frac (200759959582259566678135541643152843604563515368021961084121409) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G019082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F04AtanP3_exact : (q11EdgeS003G019082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G019082F04AtanP3 := by
  have hBridge1 : q11EdgeS003G019082F04AtanP3 = N3.frac (200759959582259566678135541643152843604563515368021961084121409) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_93181f6c7dadba54
  have hBridge2 : q11EdgeS003G019082F04AtanP2 = N3.frac (342860983343343213990275652151855656844161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6d5607d81d34f7c4
  have hBridge3 : q11EdgeS003G019082F04AtanDown = N3.frac (24198002463) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24198002463 : Int) * (24198002463 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (585543323199354066369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G019082F04AtanDown * q11EdgeS003G019082F04AtanDown) = N3.frac (585543323199354066369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F04AtanDown ^ 2) = (q11EdgeS003G019082F04AtanDown * q11EdgeS003G019082F04AtanDown) := pow_two q11EdgeS003G019082F04AtanDown
  have hBridge10 : (q11EdgeS003G019082F04AtanDown ^ 2) = N3.frac (585543323199354066369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (342860983343343213990275652151855656844161 : Int) * (585543323199354066369 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (200759959582259566678135541643152843604563515368021961084121409 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082F04AtanP2 * (q11EdgeS003G019082F04AtanDown ^ 2)) = N3.frac (200759959582259566678135541643152843604563515368021961084121409) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (200759959582259566678135541643152843604563515368021961084121409 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (200759959582259566678135541643152843604563515368021961084121409 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082F04AtanP2 * (q11EdgeS003G019082F04AtanDown ^ 2)) = q11EdgeS003G019082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F04AtanDown ^ 2) 2 q11EdgeS003G019082F04AtanP2 q11EdgeS003G019082F04AtanP3 q11EdgeS003G019082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3b2153d5005ca210 : q11EdgeS003G019082F04AtanP4 = N3.frac (117553653899164272828055087668674809871022274051508379264125733851515581561839793921) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G019082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F04AtanP4_exact : (q11EdgeS003G019082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G019082F04AtanP4 := by
  have hBridge1 : q11EdgeS003G019082F04AtanP4 = N3.frac (117553653899164272828055087668674809871022274051508379264125733851515581561839793921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3b2153d5005ca210
  have hBridge2 : q11EdgeS003G019082F04AtanP3 = N3.frac (200759959582259566678135541643152843604563515368021961084121409) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_93181f6c7dadba54
  have hBridge3 : q11EdgeS003G019082F04AtanDown = N3.frac (24198002463) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24198002463 : Int) * (24198002463 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (585543323199354066369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G019082F04AtanDown * q11EdgeS003G019082F04AtanDown) = N3.frac (585543323199354066369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F04AtanDown ^ 2) = (q11EdgeS003G019082F04AtanDown * q11EdgeS003G019082F04AtanDown) := pow_two q11EdgeS003G019082F04AtanDown
  have hBridge10 : (q11EdgeS003G019082F04AtanDown ^ 2) = N3.frac (585543323199354066369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (200759959582259566678135541643152843604563515368021961084121409 : Int) * (585543323199354066369 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (117553653899164272828055087668674809871022274051508379264125733851515581561839793921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082F04AtanP3 * (q11EdgeS003G019082F04AtanDown ^ 2)) = N3.frac (117553653899164272828055087668674809871022274051508379264125733851515581561839793921) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (117553653899164272828055087668674809871022274051508379264125733851515581561839793921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (117553653899164272828055087668674809871022274051508379264125733851515581561839793921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082F04AtanP3 * (q11EdgeS003G019082F04AtanDown ^ 2)) = q11EdgeS003G019082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F04AtanDown ^ 2) 3 q11EdgeS003G019082F04AtanP3 q11EdgeS003G019082F04AtanP4 q11EdgeS003G019082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c7661283c32827a9 : q11EdgeS003G019082F04AtanP5 = N3.frac (68832757158343354155950433739569888450560695284443120307802184853610167140993070164054182438072316742849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G019082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F04AtanP5_exact : (q11EdgeS003G019082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G019082F04AtanP5 := by
  have hBridge1 : q11EdgeS003G019082F04AtanP5 = N3.frac (68832757158343354155950433739569888450560695284443120307802184853610167140993070164054182438072316742849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c7661283c32827a9
  have hBridge2 : q11EdgeS003G019082F04AtanP4 = N3.frac (117553653899164272828055087668674809871022274051508379264125733851515581561839793921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3b2153d5005ca210
  have hBridge3 : q11EdgeS003G019082F04AtanDown = N3.frac (24198002463) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24198002463 : Int) * (24198002463 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (585543323199354066369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G019082F04AtanDown * q11EdgeS003G019082F04AtanDown) = N3.frac (585543323199354066369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F04AtanDown ^ 2) = (q11EdgeS003G019082F04AtanDown * q11EdgeS003G019082F04AtanDown) := pow_two q11EdgeS003G019082F04AtanDown
  have hBridge10 : (q11EdgeS003G019082F04AtanDown ^ 2) = N3.frac (585543323199354066369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (117553653899164272828055087668674809871022274051508379264125733851515581561839793921 : Int) * (585543323199354066369 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (68832757158343354155950433739569888450560695284443120307802184853610167140993070164054182438072316742849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082F04AtanP4 * (q11EdgeS003G019082F04AtanDown ^ 2)) = N3.frac (68832757158343354155950433739569888450560695284443120307802184853610167140993070164054182438072316742849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68832757158343354155950433739569888450560695284443120307802184853610167140993070164054182438072316742849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (68832757158343354155950433739569888450560695284443120307802184853610167140993070164054182438072316742849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082F04AtanP4 * (q11EdgeS003G019082F04AtanDown ^ 2)) = q11EdgeS003G019082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F04AtanDown ^ 2) 4 q11EdgeS003G019082F04AtanP4 q11EdgeS003G019082F04AtanP5 q11EdgeS003G019082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ceedc0afee879ffa : q11EdgeS003G019082F04AtanP6 = N3.frac (40304561371470494806346718061654483818073183133730258292516933284890214282152299633311156626891037263787842811602509452145281) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G019082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F04AtanP6_exact : (q11EdgeS003G019082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G019082F04AtanP6 := by
  have hBridge1 : q11EdgeS003G019082F04AtanP6 = N3.frac (40304561371470494806346718061654483818073183133730258292516933284890214282152299633311156626891037263787842811602509452145281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ceedc0afee879ffa
  have hBridge2 : q11EdgeS003G019082F04AtanP5 = N3.frac (68832757158343354155950433739569888450560695284443120307802184853610167140993070164054182438072316742849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c7661283c32827a9
  have hBridge3 : q11EdgeS003G019082F04AtanDown = N3.frac (24198002463) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24198002463 : Int) * (24198002463 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (585543323199354066369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G019082F04AtanDown * q11EdgeS003G019082F04AtanDown) = N3.frac (585543323199354066369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F04AtanDown ^ 2) = (q11EdgeS003G019082F04AtanDown * q11EdgeS003G019082F04AtanDown) := pow_two q11EdgeS003G019082F04AtanDown
  have hBridge10 : (q11EdgeS003G019082F04AtanDown ^ 2) = N3.frac (585543323199354066369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (68832757158343354155950433739569888450560695284443120307802184853610167140993070164054182438072316742849 : Int) * (585543323199354066369 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (40304561371470494806346718061654483818073183133730258292516933284890214282152299633311156626891037263787842811602509452145281 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082F04AtanP5 * (q11EdgeS003G019082F04AtanDown ^ 2)) = N3.frac (40304561371470494806346718061654483818073183133730258292516933284890214282152299633311156626891037263787842811602509452145281) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40304561371470494806346718061654483818073183133730258292516933284890214282152299633311156626891037263787842811602509452145281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (40304561371470494806346718061654483818073183133730258292516933284890214282152299633311156626891037263787842811602509452145281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082F04AtanP5 * (q11EdgeS003G019082F04AtanDown ^ 2)) = q11EdgeS003G019082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F04AtanDown ^ 2) 5 q11EdgeS003G019082F04AtanP5 q11EdgeS003G019082F04AtanP6 q11EdgeS003G019082F04AtanP5_exact hBridge19
def q11EdgeS003G019082F04AtanSeries : QI := ⟨((92244681762228277910786961779183616672540713297029215924507641860524139673502590139028213027146566083756422420727466170999038886781804300967728931778526433 : Rat) / (5005 * 2 ^ 507)), ((92244681764135548131283058991545219961864669433840736211917332705400627026672638384190296995894625632350064845616205722100719646426435231001201360513860383 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS003G019082F04AtanShifted : QI := ⟨((92244681762228277910786961779183616672540713297029215924507641860524139673502590139028213027146566083756422420727466170999038886781804300967728931778526433 : Rat) / (5005 * 2 ^ 507)), ((92244681764135548131283058991545219961864669433840736211917332705400627026672638384190296995894625632350064845616205722100719646426435231001201360513860383 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS003G019082F04AtanPositive : QI := ⟨((61069817599301266431138467391848676565409537372437157881395775230815345582149006249917990239657940714543227627365761034957434164620757982555139363369416946955067734733469 : Rat) / (95462799072265625 * 2 ^ 507)), ((61069817599337644723813131355311020256803393523516139011839158231127418955692610664961775711486239532803339115414830930650019174886910008721868282301437402144361060912483 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS003G019082F04AtanValue : QI := ⟨((419686009779 : Rat) / 274877906944), ((839372019559 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_4f8d1a36a33ca1c9 : q11EdgeS003G019082F04AtanSeries.lo = N3.frac (92244681762228277910786961779183616672540713297029215924507641860524139673502590139028213027146566083756422420727466170999038886781804300967728931778526433) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G019082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7bd5fe3a159e14be : q11EdgeS003G019082F04AtanSeries.hi = N3.frac (92244681764135548131283058991545219961864669433840736211917332705400627026672638384190296995894625632350064845616205722100719646426435231001201360513860383) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G019082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F04AtanSeries_exact : atser q11EdgeS003G019082F04AtanRatio = q11EdgeS003G019082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G019082F04AtanRatio q11EdgeS003G019082F04AtanDown q11EdgeS003G019082F04AtanUp q11EdgeS003G019082F04AtanH0 q11EdgeS003G019082F04AtanP6 q11EdgeS003G019082F04AtanSeries
    q11EdgeS003G019082F04AtanDown_exact q11EdgeS003G019082F04AtanUp_exact q11EdgeS003G019082F04AtanH0_exact q11EdgeS003G019082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082F04AtanDown = N3.frac (24198002463) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G019082F04AtanUp = N3.frac (48396004927) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G019082F04AtanH0 = N3.frac (970239175498509699073269975471107510011879765612326716896512005878978027916016155371947871358844847596250597299559301533) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c670498f45594cc0
  have hBridge7 : q11EdgeS003G019082F04AtanP6 = N3.frac (40304561371470494806346718061654483818073183133730258292516933284890214282152299633311156626891037263787842811602509452145281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ceedc0afee879ffa
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (24198002463 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24198002463 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G019082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (24198002463 : Int) * (970239175498509699073269975471107510011879765612326716896512005878978027916016155371947871358844847596250597299559301533 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (23477849958412026951004375683913809112605263727546944598622501234368580799434641684838185272248934778968931583019957127310093675779 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G019082F04AtanDown * q11EdgeS003G019082F04AtanH0) = N3.frac (23477849958412026951004375683913809112605263727546944598622501234368580799434641684838185272248934778968931583019957127310093675779) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (24198002463 : Int) * (40304561371470494806346718061654483818073183133730258292516933284890214282152299633311156626891037263787842811602509452145281 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (975289875336977691255806591687881785284728529384254848539950926096980085884119123467977364902888091741763001064614368699992290271827103 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G019082F04AtanDown * q11EdgeS003G019082F04AtanP6) = N3.frac (975289875336977691255806591687881785284728529384254848539950926096980085884119123467977364902888091741763001064614368699992290271827103) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (975289875336977691255806591687881785284728529384254848539950926096980085884119123467977364902888091741763001064614368699992290271827103 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (975289875336977691255806591687881785284728529384254848539950926096980085884119123467977364902888091741763001064614368699992290271827103 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G019082F04AtanDown * q11EdgeS003G019082F04AtanP6) / (13 : Rat)) = N3.frac (975289875336977691255806591687881785284728529384254848539950926096980085884119123467977364902888091741763001064614368699992290271827103) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((23477849958412026951004375683913809112605263727546944598622501234368580799434641684838185272248934778968931583019957127310093675779 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (975289875336977691255806591687881785284728529384254848539950926096980085884119123467977364902888091741763001064614368699992290271827103 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (92244681762228277910786961779183616672540713297029215924507641860524139673502590139028213027146566083756422420727466170999038886781804300967728931778526433 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G019082F04AtanDown * q11EdgeS003G019082F04AtanH0) - ((q11EdgeS003G019082F04AtanDown * q11EdgeS003G019082F04AtanP6) / (13 : Rat))) = N3.frac (92244681762228277910786961779183616672540713297029215924507641860524139673502590139028213027146566083756422420727466170999038886781804300967728931778526433) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((23477849958412026951004375683913809112605263727546944598622501234368580799434641684838185272248934778968931583019957127310093675779 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (975289875336977691255806591687881785284728529384254848539950926096980085884119123467977364902888091741763001064614368699992290271827103 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (92244681762228278661760165788656438939511788896698190593748609486400373049264803233702879157918291154098993395951296812156549706534868199961792441085395743 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G019082F04AtanDown * q11EdgeS003G019082F04AtanH0) + ((q11EdgeS003G019082F04AtanDown * q11EdgeS003G019082F04AtanP6) / (13 : Rat))) = N3.frac (92244681762228278661760165788656438939511788896698190593748609486400373049264803233702879157918291154098993395951296812156549706534868199961792441085395743) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((48396004927 : Int) * 549755813888 - (24198002463 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G019082F04AtanUp - q11EdgeS003G019082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((92244681762228278661760165788656438939511788896698190593748609486400373049264803233702879157918291154098993395951296812156549706534868199961792441085395743 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (92244681764135548131283058991545219961864669433840736211917332705400627026672638384190296995894625632350064845616205722100719646426435231001201360513860383 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G019082F04AtanDown * q11EdgeS003G019082F04AtanH0) + ((q11EdgeS003G019082F04AtanDown * q11EdgeS003G019082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G019082F04AtanUp - q11EdgeS003G019082F04AtanDown)) = N3.frac (92244681764135548131283058991545219961864669433840736211917332705400627026672638384190296995894625632350064845616205722100719646426435231001201360513860383) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G019082F04AtanSeries.lo = N3.frac (92244681762228277910786961779183616672540713297029215924507641860524139673502590139028213027146566083756422420727466170999038886781804300967728931778526433) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4f8d1a36a33ca1c9
  have hBridge52 : q11EdgeS003G019082F04AtanSeries.hi = N3.frac (92244681764135548131283058991545219961864669433840736211917332705400627026672638384190296995894625632350064845616205722100719646426435231001201360513860383) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7bd5fe3a159e14be
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (92244681762228277910786961779183616672540713297029215924507641860524139673502590139028213027146566083756422420727466170999038886781804300967728931778526433 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (92244681762228277910786961779183616672540713297029215924507641860524139673502590139028213027146566083756422420727466170999038886781804300967728931778526433 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G019082F04AtanDown * q11EdgeS003G019082F04AtanH0) - ((q11EdgeS003G019082F04AtanDown * q11EdgeS003G019082F04AtanP6) / (13 : Rat))) = q11EdgeS003G019082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (92244681764135548131283058991545219961864669433840736211917332705400627026672638384190296995894625632350064845616205722100719646426435231001201360513860383 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (92244681764135548131283058991545219961864669433840736211917332705400627026672638384190296995894625632350064845616205722100719646426435231001201360513860383 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G019082F04AtanDown * q11EdgeS003G019082F04AtanH0) + ((q11EdgeS003G019082F04AtanDown * q11EdgeS003G019082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G019082F04AtanUp - q11EdgeS003G019082F04AtanDown)) = q11EdgeS003G019082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_34c2deadaa79b13b : q11EdgeS003G019082F04AtanShifted.lo = N3.frac (92244681762228277910786961779183616672540713297029215924507641860524139673502590139028213027146566083756422420727466170999038886781804300967728931778526433) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G019082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e859a34bcef08721 : q11EdgeS003G019082F04AtanShifted.hi = N3.frac (92244681764135548131283058991545219961864669433840736211917332705400627026672638384190296995894625632350064845616205722100719646426435231001201360513860383) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G019082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F04AtanShifted_exact : atanS q11EdgeS003G019082F04AtanReduced = q11EdgeS003G019082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G019082F04AtanReduced q11EdgeS003G019082F04AtanRatio q11EdgeS003G019082F04AtanIndex q11EdgeS003G019082F04AtanSeries q11EdgeS003G019082F04AtanShifted
    q11EdgeS003G019082F04AtanIndex_exact q11EdgeS003G019082F04AtanRatio_exact q11EdgeS003G019082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082F04AtanSeries.lo = N3.frac (92244681762228277910786961779183616672540713297029215924507641860524139673502590139028213027146566083756422420727466170999038886781804300967728931778526433) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4f8d1a36a33ca1c9
  have hBridge5 : q11EdgeS003G019082F04AtanSeries.hi = N3.frac (92244681764135548131283058991545219961864669433840736211917332705400627026672638384190296995894625632350064845616205722100719646426435231001201360513860383) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7bd5fe3a159e14be
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (92244681762228277910786961779183616672540713297029215924507641860524139673502590139028213027146566083756422420727466170999038886781804300967728931778526433 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (92244681762228277910786961779183616672540713297029215924507641860524139673502590139028213027146566083756422420727466170999038886781804300967728931778526433 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G019082F04AtanSeries.lo) = N3.frac (92244681762228277910786961779183616672540713297029215924507641860524139673502590139028213027146566083756422420727466170999038886781804300967728931778526433) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (92244681764135548131283058991545219961864669433840736211917332705400627026672638384190296995894625632350064845616205722100719646426435231001201360513860383 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (92244681764135548131283058991545219961864669433840736211917332705400627026672638384190296995894625632350064845616205722100719646426435231001201360513860383 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G019082F04AtanSeries.hi) = N3.frac (92244681764135548131283058991545219961864669433840736211917332705400627026672638384190296995894625632350064845616205722100719646426435231001201360513860383) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G019082F04AtanShifted.lo = N3.frac (92244681762228277910786961779183616672540713297029215924507641860524139673502590139028213027146566083756422420727466170999038886781804300967728931778526433) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_34c2deadaa79b13b
  have hBridge17 : q11EdgeS003G019082F04AtanShifted.hi = N3.frac (92244681764135548131283058991545219961864669433840736211917332705400627026672638384190296995894625632350064845616205722100719646426435231001201360513860383) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e859a34bcef08721
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (92244681762228277910786961779183616672540713297029215924507641860524139673502590139028213027146566083756422420727466170999038886781804300967728931778526433 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (92244681762228277910786961779183616672540713297029215924507641860524139673502590139028213027146566083756422420727466170999038886781804300967728931778526433 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G019082F04AtanSeries.lo) = q11EdgeS003G019082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (92244681764135548131283058991545219961864669433840736211917332705400627026672638384190296995894625632350064845616205722100719646426435231001201360513860383 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (92244681764135548131283058991545219961864669433840736211917332705400627026672638384190296995894625632350064845616205722100719646426435231001201360513860383 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G019082F04AtanSeries.hi) = q11EdgeS003G019082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G019082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1e6330dd195ee0b6 : q11EdgeS003G019082F04AtanPositive.lo = N3.frac (61069817599301266431138467391848676565409537372437157881395775230815345582149006249917990239657940714543227627365761034957434164620757982555139363369416946955067734733469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G019082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bab6404cebe86bac : q11EdgeS003G019082F04AtanPositive.hi = N3.frac (61069817599337644723813131355311020256803393523516139011839158231127418955692610664961775711486239532803339115414830930650019174886910008721868282301437402144361060912483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G019082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F04AtanPositive_exact : atanP q11EdgeS003G019082F04AtanMagnitude = q11EdgeS003G019082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G019082F04AtanMagnitude q11EdgeS003G019082F04AtanReduced q11EdgeS003G019082F04AtanShifted q11EdgeS003G019082F04AtanPositive
    q11EdgeS003G019082F04AtanReduced_exact q11EdgeS003G019082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082F04AtanMagnitude = N3.frac (8731002212214308947181) (384303008175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (384303008175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384303008174999999999 rfl
  have hInt7 : (1 : Int) * 384303008175000000000 < (8731002212214308947181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8346699204039308947180 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G019082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G019082F04AtanShifted.lo = N3.frac (92244681762228277910786961779183616672540713297029215924507641860524139673502590139028213027146566083756422420727466170999038886781804300967728931778526433) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_34c2deadaa79b13b
  have hBridge24 : q11EdgeS003G019082F04AtanShifted.hi = N3.frac (92244681764135548131283058991545219961864669433840736211917332705400627026672638384190296995894625632350064845616205722100719646426435231001201360513860383) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e859a34bcef08721
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (92244681764135548131283058991545219961864669433840736211917332705400627026672638384190296995894625632350064845616205722100719646426435231001201360513860383 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61069817599301266431138467391848676565409537372437157881395775230815345582149006249917990239657940714543227627365761034957434164620757982555139363369416946955067734733469 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G019082F04AtanShifted.hi) = N3.frac (61069817599301266431138467391848676565409537372437157881395775230815345582149006249917990239657940714543227627365761034957434164620757982555139363369416946955067734733469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (92244681762228277910786961779183616672540713297029215924507641860524139673502590139028213027146566083756422420727466170999038886781804300967728931778526433 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61069817599337644723813131355311020256803393523516139011839158231127418955692610664961775711486239532803339115414830930650019174886910008721868282301437402144361060912483 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G019082F04AtanShifted.lo) = N3.frac (61069817599337644723813131355311020256803393523516139011839158231127418955692610664961775711486239532803339115414830930650019174886910008721868282301437402144361060912483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G019082F04AtanPositive.lo = N3.frac (61069817599301266431138467391848676565409537372437157881395775230815345582149006249917990239657940714543227627365761034957434164620757982555139363369416946955067734733469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1e6330dd195ee0b6
  have hBridge46 : q11EdgeS003G019082F04AtanPositive.hi = N3.frac (61069817599337644723813131355311020256803393523516139011839158231127418955692610664961775711486239532803339115414830930650019174886910008721868282301437402144361060912483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bab6404cebe86bac
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (61069817599301266431138467391848676565409537372437157881395775230815345582149006249917990239657940714543227627365761034957434164620757982555139363369416946955067734733469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61069817599301266431138467391848676565409537372437157881395775230815345582149006249917990239657940714543227627365761034957434164620757982555139363369416946955067734733469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G019082F04AtanShifted.hi) = q11EdgeS003G019082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (61069817599337644723813131355311020256803393523516139011839158231127418955692610664961775711486239532803339115414830930650019174886910008721868282301437402144361060912483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61069817599337644723813131355311020256803393523516139011839158231127418955692610664961775711486239532803339115414830930650019174886910008721868282301437402144361060912483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G019082F04AtanShifted.lo) = q11EdgeS003G019082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G019082F04AtanValue_exact : atanI q11EdgeS003G019082F04AtanArgument = q11EdgeS003G019082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G019082F04AtanArgument q11EdgeS003G019082F04AtanMagnitude q11EdgeS003G019082F04AtanPositive q11EdgeS003G019082F04AtanValue
    q11EdgeS003G019082F04AtanMagnitude_exact q11EdgeS003G019082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082F04AtanArgument = N3.frac (8731002212214308947181) (384303008175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (384303008175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384303008174999999999 rfl
  have hInt7 : (0 : Int) * 384303008175000000000 ≤ (8731002212214308947181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8731002212214308947181 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G019082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G019082F04AtanPositive.lo = N3.frac (61069817599301266431138467391848676565409537372437157881395775230815345582149006249917990239657940714543227627365761034957434164620757982555139363369416946955067734733469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1e6330dd195ee0b6
  have hBridge10 : q11EdgeS003G019082F04AtanPositive.hi = N3.frac (61069817599337644723813131355311020256803393523516139011839158231127418955692610664961775711486239532803339115414830930650019174886910008721868282301437402144361060912483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bab6404cebe86bac
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1678744039116 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (61069817599301266431138467391848676565409537372437157881395775230815345582149006249917990239657940714543227627365761034957434164620757982555139363369416946955067734733469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15809183577447258546416419863377706162507403220390205622021223667871019992256957121814355917465020986639656159200444705644435288865472317795944125281971749133473697234944 rfl
  have hInt13 : (61069817599301266431138467391848676565409537372437157881395775230815345582149006249917990239657940714543227627365761034957434164620757982555139363369416946955067734733469 : Int) * 1099511627776 < ((1678744039116 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 24189156248041486715829709122516175079788235061947536739706982624416943022892935815663102119866888941436974343871914072190360533918112624176490641770828250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS003G019082F04AtanPositive.lo) = N3.frac (1678744039116) 1099511627776 := root129_rdn_cert (1678744039116 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1678744039118 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (61069817599337644723813131355311020256803393523516139011839158231127418955692610664961775711486239532803339115414830930650019174886910008721868282301437402144361060912483 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15809199546390024544459591881907203918652486411445094541627528306059240676119930627209922326245485454633437231880761458804124752542546604102063531937543023354471207927807 rfl
  have hInt17 : (61069817599337644723813131355311020256803393523516139011839158231127418955692610664961775711486239532803339115414830930650019174886910008721868282301437402144361060912483 : Int) * 1099511627776 ≤ (1678744039118 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 24189140279098720717786537103986677323643151870892647820100677986228722339029962310267535711086424473443193271191597319030671070241038337870371235115256976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS003G019082F04AtanPositive.hi) = N3.frac (1678744039118) 1099511627776 := root129_rup_cert (1678744039118 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G019082F04AtanValue.lo = N3.frac (419686009779) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G019082F04AtanValue.hi = N3.frac (839372019559) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1678744039116 : Int) * 274877906944 = (419686009779 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G019082F04AtanPositive.lo) = q11EdgeS003G019082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1678744039118 : Int) * 549755813888 = (839372019559 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G019082F04AtanPositive.hi) = q11EdgeS003G019082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G019082F04 : EV := ⟨⟨((7498970487991 : Rat) / 1099511627776), ((7498970488339 : Rat) / 1099511627776)⟩, ⟨((1059291856533 : Rat) / 549755813888), ((4237167426233 : Rat) / 2199023255552)⟩, ⟨((419686009779 : Rat) / 274877906944), ((839372019559 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G019082F04AtU_exact : edge q11EdgeS003G019082F04U q11EdgeS003G019082Y = q11EdgeS003G019082F04 := by
  refine q11Edge082_exact q11EdgeS003G019082F04U q11EdgeS003G019082Y q11EdgeS003G019082F04LogArgument q11EdgeS003G019082F04AtanArgument q11EdgeS003G019082F04LogValue q11EdgeS003G019082F04AtanValue q11EdgeS003G019082F04
    q11EdgeS003G019082F04LogArgument_exact q11EdgeS003G019082F04AtanArgument_exact q11EdgeS003G019082F04LogValue_exact q11EdgeS003G019082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082F04U = N3.frac (8731002212214308947181) (1272530280062142845000) := rfl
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
  have hInt18 : (0 : Int) * 1272530280062142845000 ≤ (8731002212214308947181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8731002212214308947181 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G019082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (254506056012428569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254506056012428568 rfl
  have hInt22 : (0 : Int) * 254506056012428569 ≤ (76860601635000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76860601635000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G019082F04LogValue.lo = N3.frac (1059291856533) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G019082F04LogValue.hi = N3.frac (4237167426233) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1059291856533 : Int) * (549755813888 : Int) = (1059291856533 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F04LogValue.lo) = N3.frac (1059291856533) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4237167426233 : Int) * (2199023255552 : Int) = (4237167426233 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F04LogValue.hi) = N3.frac (4237167426233) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G019082F04AtanValue.lo = N3.frac (419686009779) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G019082F04AtanValue.hi = N3.frac (839372019559) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1059291856533 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (509536042645 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F04LogValue.lo) - (1 : Rat)) = N3.frac (509536042645) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (139916183962537583794058166272000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8731002212214308947181 : Int) * (509536042645 : Int) * (139916183962537583794058166272000 : Int) = (889752063107283892718004613706749 : Int) * 1272530280062142845000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F04LogValue.lo) - (1 : Rat))) = N3.frac (889752063107283892718004613706749) (139916183962537583794058166272000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1093095187207324873391079424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (76860601635000000 : Int) * (419686009779 : Int) * (1093095187207324873391079424 : Int) = (504020612646975521697890625 : Int) * 254506056012428569 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G019082Y * q11EdgeS003G019082F04AtanValue.lo) = N3.frac (504020612646975521697890625) (1093095187207324873391079424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (139916183962537583794058166272000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1093095187207324873391079424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (139916183962537583794058166272000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((889752063107283892718004613706749 : Int) * 1093095187207324873391079424 + (504020612646975521697890625 : Int) * 139916183962537583794058166272000) * (139916183962537583794058166272000 : Int) = (954266701526096759495334613706749 : Int) * 139916183962537583794058166272000 * 1093095187207324873391079424 := rfl
  have hBridge57 : ((q11EdgeS003G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082F04AtanValue.lo)) = N3.frac (954266701526096759495334613706749) (139916183962537583794058166272000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4237167426233 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2038144170681 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F04LogValue.hi) - (1 : Rat)) = N3.frac (2038144170681) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2798323679250751675881163325440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8731002212214308947181 : Int) * (2038144170681 : Int) * (2798323679250751675881163325440000 : Int) = (17795041263027509077793737477800261 : Int) * 1272530280062142845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F04LogValue.hi) - (1 : Rat))) = N3.frac (17795041263027509077793737477800261) (2798323679250751675881163325440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2186190374414649746782158848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (76860601635000000 : Int) * (839372019559 : Int) * (2186190374414649746782158848 : Int) = (1008041225295151990296328125 : Int) * 254506056012428569 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G019082Y * q11EdgeS003G019082F04AtanValue.hi) = N3.frac (1008041225295151990296328125) (2186190374414649746782158848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2798323679250751675881163325440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2186190374414649746782158848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2798323679250751675881163325440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((17795041263027509077793737477800261 : Int) * 2186190374414649746782158848 + (1008041225295151990296328125 : Int) * 2798323679250751675881163325440000) * (2798323679250751675881163325440000 : Int) = (19085334031405303625373037477800261 : Int) * 2798323679250751675881163325440000 * 2186190374414649746782158848 := rfl
  have hBridge77 : ((q11EdgeS003G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082F04AtanValue.hi)) = N3.frac (19085334031405303625373037477800261) (2798323679250751675881163325440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (139916183962537583794058166272000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7498970487991 : Int) * 139916183962537583794058166272000 ≤ (954266701526096759495334613706749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3998569587725019525296867508224 rfl
  have hInt80 : (954266701526096759495334613706749 : Int) * 1099511627776 < ((7498970487991 : Int)+1) * 139916183962537583794058166272000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135917614374812564268761298763775 rfl
  have hBridge81 : (rdn ((q11EdgeS003G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082F04AtanValue.lo))) = N3.frac (7498970487991) 1099511627776 := root129_rdn_cert (7498970487991 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2798323679250751675881163325440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7498970488339 : Int)-1) * 2798323679250751675881163325440000 < (19085334031405303625373037477800261 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 335521097283293407285617188929535 rfl
  have hInt84 : (19085334031405303625373037477800261 : Int) * 1099511627776 ≤ (7498970488339 : Int) * 2798323679250751675881163325440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2462802581967458268595546136510464 rfl
  have hBridge85 : (rup ((q11EdgeS003G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082F04AtanValue.hi))) = N3.frac (7498970488339) 1099511627776 := root129_rup_cert (7498970488339 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G019082F04.g.lo = N3.frac (7498970487991) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7498970487991 : Int) * 1099511627776 = (7498970487991 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082F04AtanValue.lo))) = q11EdgeS003G019082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G019082F04.g.hi = N3.frac (7498970488339) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7498970488339 : Int) * 1099511627776 = (7498970488339 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082F04AtanValue.hi))) = q11EdgeS003G019082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G019082F04.l.lo = N3.frac (1059291856533) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1059291856533 : Int) * 549755813888 = (1059291856533 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F04LogValue.lo) = q11EdgeS003G019082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G019082F04.l.hi = N3.frac (4237167426233) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4237167426233 : Int) * 2199023255552 = (4237167426233 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F04LogValue.hi) = q11EdgeS003G019082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G019082F04.a.lo = N3.frac (419686009779) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (419686009779 : Int) * 274877906944 = (419686009779 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G019082F04AtanValue.lo = q11EdgeS003G019082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G019082F04.a.hi = N3.frac (839372019559) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (839372019559 : Int) * 549755813888 = (839372019559 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G019082F04AtanValue.hi = q11EdgeS003G019082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G019082F04_exact : edge (q11EdgeS003G019082X + frequencyEdge 4) q11EdgeS003G019082Y = q11EdgeS003G019082F04 := by
  rw [q11EdgeS003G019082F04U_exact]
  exact q11EdgeS003G019082F04AtU_exact

end Li2Lean.P0.Q11Data
end
