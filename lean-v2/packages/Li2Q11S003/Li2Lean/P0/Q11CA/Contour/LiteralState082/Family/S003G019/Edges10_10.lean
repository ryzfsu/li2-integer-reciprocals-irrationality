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
def q11EdgeS003G019082F01U : Rat := ((4913411372027880412181 : Rat) / 1272530280062142845000)
def q11EdgeS003G019082F01LogArgument : Rat := ((24289300112865252369363747762047382453176761 : Rat) / 1619333313675035703899554933184694025000000)
def q11EdgeS003G019082F01AtanArgument : Rat := ((4913411372027880412181 : Rat) / 384303008175000000000)
theorem q11EdgeS003G019082F01U_exact : q11EdgeS003G019082X + frequencyEdge 1 = q11EdgeS003G019082F01U := by
  have hBridge1 : q11EdgeS003G019082X = N3.frac (3004615951934666144681) (1272530280062142845000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3004615951934666144681 : Int) * 2 + (3 : Int) * 1272530280062142845000) * (1272530280062142845000 : Int) = (4913411372027880412181 : Int) * 1272530280062142845000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G019082X + frequencyEdge 1) = N3.frac (4913411372027880412181) (1272530280062142845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G019082F01U = N3.frac (4913411372027880412181) (1272530280062142845000) := rfl
  have hInt9 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4913411372027880412181 : Int) * 1272530280062142845000 = (4913411372027880412181 : Int) * 1272530280062142845000 := rfl
  have hBridge12 : (q11EdgeS003G019082X + frequencyEdge 1) = q11EdgeS003G019082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G019082F01LogArgument_exact : q11EdgeS003G019082F01U ^ 2 + q11EdgeS003G019082Y ^ 2 = q11EdgeS003G019082F01LogArgument := by
  have hBridge1 : q11EdgeS003G019082F01U = N3.frac (4913411372027880412181) (1272530280062142845000) := rfl
  have hInt2 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4913411372027880412181 : Int) * (4913411372027880412181 : Int) * (1619333313675035703899554933184694025000000 : Int) = (24141611310772898252533122762047382453176761 : Int) * 1272530280062142845000 * 1272530280062142845000 := rfl
  have hBridge6 : (q11EdgeS003G019082F01U * q11EdgeS003G019082F01U) = N3.frac (24141611310772898252533122762047382453176761) (1619333313675035703899554933184694025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F01U ^ 2) = (q11EdgeS003G019082F01U * q11EdgeS003G019082F01U) := pow_two q11EdgeS003G019082F01U
  have hBridge8 : (q11EdgeS003G019082F01U ^ 2) = N3.frac (24141611310772898252533122762047382453176761) (1619333313675035703899554933184694025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((24141611310772898252533122762047382453176761 : Int) * 64773332547001428155982197327387761 + (5907552083694164673225000000000000 : Int) * 1619333313675035703899554933184694025000000) * (1619333313675035703899554933184694025000000 : Int) = (24289300112865252369363747762047382453176761 : Int) * 1619333313675035703899554933184694025000000 * 64773332547001428155982197327387761 := rfl
  have hBridge21 : ((q11EdgeS003G019082F01U ^ 2) + (q11EdgeS003G019082Y ^ 2)) = N3.frac (24289300112865252369363747762047382453176761) (1619333313675035703899554933184694025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G019082F01LogArgument = N3.frac (24289300112865252369363747762047382453176761) (1619333313675035703899554933184694025000000) := rfl
  have hInt23 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24289300112865252369363747762047382453176761 : Int) * 1619333313675035703899554933184694025000000 = (24289300112865252369363747762047382453176761 : Int) * 1619333313675035703899554933184694025000000 := rfl
  have hBridge26 : ((q11EdgeS003G019082F01U ^ 2) + (q11EdgeS003G019082Y ^ 2)) = q11EdgeS003G019082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G019082F01AtanArgument_exact : q11EdgeS003G019082F01U / q11EdgeS003G019082Y = q11EdgeS003G019082F01AtanArgument := by
  have hBridge1 : q11EdgeS003G019082F01U = N3.frac (4913411372027880412181) (1272530280062142845000) := rfl
  have hBridge2 : q11EdgeS003G019082Y = N3.frac (76860601635000000) (254506056012428569) := rfl
  have hInt3 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (76860601635000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4913411372027880412181 : Int) * 254506056012428569 * (384303008175000000000 : Int) = (4913411372027880412181 : Int) * 1272530280062142845000 * (76860601635000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G019082F01U / q11EdgeS003G019082Y) = N3.frac (4913411372027880412181) (384303008175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G019082F01AtanArgument = N3.frac (4913411372027880412181) (384303008175000000000) := rfl
  have hInt10 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4913411372027880412181 : Int) * 384303008175000000000 = (4913411372027880412181 : Int) * 384303008175000000000 := rfl
  have hBridge13 : (q11EdgeS003G019082F01U / q11EdgeS003G019082Y) = q11EdgeS003G019082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G019082F01LogK : Int := 4
def q11EdgeS003G019082F01LogDown : Rat := ((1030762462517 : Rat) / 1099511627776)
def q11EdgeS003G019082F01LogUp : Rat := ((515381231259 : Rat) / 549755813888)
def q11EdgeS003G019082F01LogY : Rat := ((-68749165259 : Rat) / 2130274090293)
theorem q11EdgeS003G019082F01LogK_exact : logRed q11EdgeS003G019082F01LogArgument = q11EdgeS003G019082F01LogK := by
  have hBridge1 : q11EdgeS003G019082F01LogArgument = N3.frac (24289300112865252369363747762047382453176761) (1619333313675035703899554933184694025000000) := rfl
  have hInt2 : (1619333313675035703899554933184694025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-95854873282792048469691920251277911695159 : Int) * 24289300112865252369363747762047382453176761 + (1437781687552951239310049697126389038799047 : Int) * 1619333313675035703899554933184694025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G019082F01LogArgument.num = (24289300112865252369363747762047382453176761 : Int) ∧ q11EdgeS003G019082F01LogArgument.den = (1619333313675035703899554933184694025000000 : Nat) := N3.canonical hInt2 (-95854873282792048469691920251277911695159) (1437781687552951239310049697126389038799047) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 24289300112865252369363747762047382453176761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (24289300112865252369363747762047382453176761 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 24289300112865252369363747762047382453176761 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1619333313675035703899554933184694025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1619333313675035703899554933184694025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1619333313675035703899554933184694025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25909333018800571262392878930955104400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24289300112865252369363747762047382453176761 : Int) * 1 * (25909333018800571262392878930955104400000000 : Int) = (24289300112865252369363747762047382453176761 : Int) * 1619333313675035703899554933184694025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G019082F01LogArgument / pow2z (4 : Int)) = N3.frac (24289300112865252369363747762047382453176761) (25909333018800571262392878930955104400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25909333018800571262392878930955104400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25909333018800571262392878930955104399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (24289300112865252369363747762047382453176761 : Int) * 3 ≤ (4 : Int) * 25909333018800571262392878930955104400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30769431736606527941480272437678270240469717 rfl
  have hBridge42 : (q11EdgeS003G019082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25909333018800571262392878930955104400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25909333018800571262392878930955104399999999 rfl
  have hInt45 : (2 : Int) * 25909333018800571262392878930955104400000000 ≤ (24289300112865252369363747762047382453176761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21049234300994614583305485424231938559530283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G019082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G019082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G019082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 24289300112865252369363747762047382453176761 : Int) - (Nat.log2 1619333313675035703899554933184694025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G019082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS003G019082F01LogDown_exact : rdn (q11EdgeS003G019082F01LogArgument / pow2z q11EdgeS003G019082F01LogK) = q11EdgeS003G019082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G019082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G019082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G019082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082F01LogArgument = N3.frac (24289300112865252369363747762047382453176761) (1619333313675035703899554933184694025000000) := rfl
  have hInt10 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25909333018800571262392878930955104400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24289300112865252369363747762047382453176761 : Int) * 1 * (25909333018800571262392878930955104400000000 : Int) = (24289300112865252369363747762047382453176761 : Int) * 1619333313675035703899554933184694025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082F01LogArgument / pow2z q11EdgeS003G019082F01LogK) = N3.frac (24289300112865252369363747762047382453176761) (25909333018800571262392878930955104400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25909333018800571262392878930955104400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1030762462517 : Int) * 25909333018800571262392878930955104400000000 ≤ (24289300112865252369363747762047382453176761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4359859837747854496264765417578814565313536 rfl
  have hInt18 : (24289300112865252369363747762047382453176761 : Int) * 1099511627776 < ((1030762462517 : Int)+1) * 25909333018800571262392878930955104400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21549473181052716766128113513376289834686463 rfl
  have hBridge19 : (rdn (q11EdgeS003G019082F01LogArgument / pow2z q11EdgeS003G019082F01LogK)) = N3.frac (1030762462517) 1099511627776 := root129_rdn_cert (1030762462517 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G019082F01LogDown = N3.frac (1030762462517) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1030762462517 : Int) * 1099511627776 = (1030762462517 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G019082F01LogArgument / pow2z q11EdgeS003G019082F01LogK)) = q11EdgeS003G019082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G019082F01LogUp_exact : rup (q11EdgeS003G019082F01LogArgument / pow2z q11EdgeS003G019082F01LogK) = q11EdgeS003G019082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G019082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G019082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G019082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082F01LogArgument = N3.frac (24289300112865252369363747762047382453176761) (1619333313675035703899554933184694025000000) := rfl
  have hInt10 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25909333018800571262392878930955104400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24289300112865252369363747762047382453176761 : Int) * 1 * (25909333018800571262392878930955104400000000 : Int) = (24289300112865252369363747762047382453176761 : Int) * 1619333313675035703899554933184694025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082F01LogArgument / pow2z q11EdgeS003G019082F01LogK) = N3.frac (24289300112865252369363747762047382453176761) (25909333018800571262392878930955104400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25909333018800571262392878930955104400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1030762462518 : Int)-1) * 25909333018800571262392878930955104400000000 < (24289300112865252369363747762047382453176761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4359859837747854496264765417578814565313535 rfl
  have hInt18 : (24289300112865252369363747762047382453176761 : Int) * 1099511627776 ≤ (1030762462518 : Int) * 25909333018800571262392878930955104400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21549473181052716766128113513376289834686464 rfl
  have hBridge19 : (rup (q11EdgeS003G019082F01LogArgument / pow2z q11EdgeS003G019082F01LogK)) = N3.frac (1030762462518) 1099511627776 := root129_rup_cert (1030762462518 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G019082F01LogUp = N3.frac (515381231259) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1030762462518 : Int) * 549755813888 = (515381231259 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G019082F01LogArgument / pow2z q11EdgeS003G019082F01LogK)) = q11EdgeS003G019082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G019082F01LogY_exact : logCoordinate q11EdgeS003G019082F01LogDown = q11EdgeS003G019082F01LogY := by
  have hBridge1 : q11EdgeS003G019082F01LogDown = N3.frac (1030762462517) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1030762462517 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-68749165259 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G019082F01LogDown - (1 : Rat)) = N3.frac (-68749165259) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1030762462517 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2130274090293 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G019082F01LogDown + (1 : Rat)) = N3.frac (2130274090293) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2130274090293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2130274090293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-68749165259 : Int) * 1099511627776 * (2130274090293 : Int) = (-68749165259 : Int) * 1099511627776 * (2130274090293 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G019082F01LogDown - (1 : Rat)) / (q11EdgeS003G019082F01LogDown + (1 : Rat))) = N3.frac (-68749165259) (2130274090293) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G019082F01LogDown = ((q11EdgeS003G019082F01LogDown - (1 : Rat)) / (q11EdgeS003G019082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G019082F01LogDown = N3.frac (-68749165259) (2130274090293) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G019082F01LogY = N3.frac (-68749165259) (2130274090293) := rfl
  have hInt23 : (2130274090293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2130274090293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-68749165259 : Int) * 2130274090293 = (-68749165259 : Int) * 2130274090293 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G019082F01LogDown = q11EdgeS003G019082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G019082F01LogH0 : Rat := ((82361436886864789252116115557184023089230845757526015394967365627675457959091807219005833871514815895726022807361663862409932 : Rat) / 82332835491804012052665407965519012941973276925330025204727669863444630021169540393577667315871229026954999301890289113403985)
def q11EdgeS003G019082F01LogH1 : Rat := ((6051351190598979590766038284593835761322501722949041839741160805612869799120464780253538388544147987 : Rat) / 18142707632129479767632980843430984601748996613484075843910253996100809786785624267710851080409546265)
def q11EdgeS003G019082F01LogH2 : Rat := ((800173853632491943872611825311821944901197919223222133545330100622660837472 : Rat) / 3997892678646977423360981361210490414373190511693893374349365675524079165985)
def q11EdgeS003G019082F01LogH3 : Rat := ((25190922988424009298282227306884284157267818909455 : Rat) / 176193611163904322267825610968303893891362020216853)
def q11EdgeS003G019082F01LogH4 : Rat := ((616805959592896784171828 : Rat) / 5546527188612261765009371)
def q11EdgeS003G019082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G019082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G019082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G019082F01LogP1 : Rat := ((4726447723809292537081 : Rat) / 4538067699773668716825849)
def q11EdgeS003G019082F01LogP2 : Rat := ((22339308085902042467909725443701001760000561 : Rat) / 20594058447729076628706889593697857727561794570801)
def q11EdgeS003G019082F01LogP3 : Rat := ((105585571854086232340974984230230232692580566161904703275673302441 : Rat) / 93457231448890381325321642210115360335996661312324780179595561246017435049)
def q11EdgeS003G019082F01LogP4 : Rat := ((499044685756848376418591845923112669936444566762512850454459957539470930123974720314721 : Rat) / 424115243348481345217394357378906133547379141613913461286213729778979969041741865998435479801781601)
def q11EdgeS003G019082F01LogP5 : Rat := ((2358708619074579680232850532252100599338093876399881322248673692654264103197994387779553285097690948882669401 : Rat) / 1924663686821392489542827718674470432409764915137585004785841633171432909585781463745971443747639120110636347316915849404249)
def q11EdgeS003G019082F01LogP6 : Rat := ((11148312983754406779384313087731612251795432820000429175534683000185682461516267821337578734064065238137740601474329724727056558481 : Rat) / 8734254110091465323899916177052876479461858383631370990976904627419662006469290364250902884109010911592909071029150952958428027337013326088933632401)
theorem q11EdgeS003G019082F01LogH6_exact : hsum (q11EdgeS003G019082F01LogY ^ 2) 6 0 = q11EdgeS003G019082F01LogH6 := by
  have hBridge1 : q11EdgeS003G019082F01LogY = N3.frac (-68749165259) (2130274090293) := rfl
  have hInt2 : (2130274090293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2130274090293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4538067699773668716825849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68749165259 : Int) * (-68749165259 : Int) * (4538067699773668716825849 : Int) = (4726447723809292537081 : Int) * 2130274090293 * 2130274090293 := rfl
  have hBridge6 : (q11EdgeS003G019082F01LogY * q11EdgeS003G019082F01LogY) = N3.frac (4726447723809292537081) (4538067699773668716825849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F01LogY ^ 2) = (q11EdgeS003G019082F01LogY * q11EdgeS003G019082F01LogY) := pow_two q11EdgeS003G019082F01LogY
  have hBridge8 : (q11EdgeS003G019082F01LogY ^ 2) = N3.frac (4726447723809292537081) (4538067699773668716825849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G019082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G019082F01LogH5_exact : hsum (q11EdgeS003G019082F01LogY ^ 2) 5 1 = q11EdgeS003G019082F01LogH5 := by
  have hBridge1 : q11EdgeS003G019082F01LogY = N3.frac (-68749165259) (2130274090293) := rfl
  have hInt2 : (2130274090293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2130274090293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4538067699773668716825849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68749165259 : Int) * (-68749165259 : Int) * (4538067699773668716825849 : Int) = (4726447723809292537081 : Int) * 2130274090293 * 2130274090293 := rfl
  have hBridge6 : (q11EdgeS003G019082F01LogY * q11EdgeS003G019082F01LogY) = N3.frac (4726447723809292537081) (4538067699773668716825849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F01LogY ^ 2) = (q11EdgeS003G019082F01LogY * q11EdgeS003G019082F01LogY) := pow_two q11EdgeS003G019082F01LogY
  have hBridge8 : (q11EdgeS003G019082F01LogY ^ 2) = N3.frac (4726447723809292537081) (4538067699773668716825849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4538067699773668716825849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4726447723809292537081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4538067699773668716825849 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G019082F01LogY ^ 2) * q11EdgeS003G019082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G019082F01LogY ^ 2) * q11EdgeS003G019082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G019082F01LogY ^ 2) * q11EdgeS003G019082F01LogH6)) = q11EdgeS003G019082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082F01LogY ^ 2) 5 0 q11EdgeS003G019082F01LogH6 q11EdgeS003G019082F01LogH5 q11EdgeS003G019082F01LogH6_exact hBridge32
theorem q11EdgeS003G019082F01LogH4_exact : hsum (q11EdgeS003G019082F01LogY ^ 2) 4 2 = q11EdgeS003G019082F01LogH4 := by
  have hBridge1 : q11EdgeS003G019082F01LogY = N3.frac (-68749165259) (2130274090293) := rfl
  have hInt2 : (2130274090293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2130274090293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4538067699773668716825849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68749165259 : Int) * (-68749165259 : Int) * (4538067699773668716825849 : Int) = (4726447723809292537081 : Int) * 2130274090293 * 2130274090293 := rfl
  have hBridge6 : (q11EdgeS003G019082F01LogY * q11EdgeS003G019082F01LogY) = N3.frac (4726447723809292537081) (4538067699773668716825849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F01LogY ^ 2) = (q11EdgeS003G019082F01LogY * q11EdgeS003G019082F01LogY) := pow_two q11EdgeS003G019082F01LogY
  have hBridge8 : (q11EdgeS003G019082F01LogY ^ 2) = N3.frac (4726447723809292537081) (4538067699773668716825849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082F01LogH4 = N3.frac (616805959592896784171828) (5546527188612261765009371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4538067699773668716825849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49918744697510355885084339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4726447723809292537081 : Int) * (1 : Int) * (49918744697510355885084339 : Int) = (4726447723809292537081 : Int) * 4538067699773668716825849 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G019082F01LogY ^ 2) * q11EdgeS003G019082F01LogH5) = N3.frac (4726447723809292537081) (49918744697510355885084339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49918744697510355885084339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5546527188612261765009371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49918744697510355885084339 + (4726447723809292537081 : Int) * 9) * (5546527188612261765009371 : Int) = (616805959592896784171828 : Int) * 9 * 49918744697510355885084339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G019082F01LogY ^ 2) * q11EdgeS003G019082F01LogH5)) = N3.frac (616805959592896784171828) (5546527188612261765009371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5546527188612261765009371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5546527188612261765009371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (616805959592896784171828 : Int) * 5546527188612261765009371 = (616805959592896784171828 : Int) * 5546527188612261765009371 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G019082F01LogY ^ 2) * q11EdgeS003G019082F01LogH5)) = q11EdgeS003G019082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082F01LogY ^ 2) 4 1 q11EdgeS003G019082F01LogH5 q11EdgeS003G019082F01LogH4 q11EdgeS003G019082F01LogH5_exact hBridge32
theorem q11EdgeS003G019082F01LogH3_exact : hsum (q11EdgeS003G019082F01LogY ^ 2) 3 3 = q11EdgeS003G019082F01LogH3 := by
  have hBridge1 : q11EdgeS003G019082F01LogY = N3.frac (-68749165259) (2130274090293) := rfl
  have hInt2 : (2130274090293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2130274090293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4538067699773668716825849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68749165259 : Int) * (-68749165259 : Int) * (4538067699773668716825849 : Int) = (4726447723809292537081 : Int) * 2130274090293 * 2130274090293 := rfl
  have hBridge6 : (q11EdgeS003G019082F01LogY * q11EdgeS003G019082F01LogY) = N3.frac (4726447723809292537081) (4538067699773668716825849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F01LogY ^ 2) = (q11EdgeS003G019082F01LogY * q11EdgeS003G019082F01LogY) := pow_two q11EdgeS003G019082F01LogY
  have hBridge8 : (q11EdgeS003G019082F01LogY ^ 2) = N3.frac (4726447723809292537081) (4538067699773668716825849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082F01LogH3 = N3.frac (25190922988424009298282227306884284157267818909455) (176193611163904322267825610968303893891362020216853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082F01LogH4 = N3.frac (616805959592896784171828) (5546527188612261765009371) := rfl
  have hInt19 : (4538067699773668716825849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5546527188612261765009371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25170515880557760323975087281186270555908860030979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4726447723809292537081 : Int) * (616805959592896784171828 : Int) * (25170515880557760323975087281186270555908860030979 : Int) = (2915301123749853472448575099716228765565554068 : Int) * 4538067699773668716825849 * 5546527188612261765009371 := rfl
  have hBridge23 : ((q11EdgeS003G019082F01LogY ^ 2) * q11EdgeS003G019082F01LogH4) = N3.frac (2915301123749853472448575099716228765565554068) (25170515880557760323975087281186270555908860030979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25170515880557760323975087281186270555908860030979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (176193611163904322267825610968303893891362020216853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25170515880557760323975087281186270555908860030979 + (2915301123749853472448575099716228765565554068 : Int) * 7) * (176193611163904322267825610968303893891362020216853 : Int) = (25190922988424009298282227306884284157267818909455 : Int) * 7 * 25170515880557760323975087281186270555908860030979 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G019082F01LogY ^ 2) * q11EdgeS003G019082F01LogH4)) = N3.frac (25190922988424009298282227306884284157267818909455) (176193611163904322267825610968303893891362020216853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (176193611163904322267825610968303893891362020216853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (176193611163904322267825610968303893891362020216853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25190922988424009298282227306884284157267818909455 : Int) * 176193611163904322267825610968303893891362020216853 = (25190922988424009298282227306884284157267818909455 : Int) * 176193611163904322267825610968303893891362020216853 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G019082F01LogY ^ 2) * q11EdgeS003G019082F01LogH4)) = q11EdgeS003G019082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082F01LogY ^ 2) 3 2 q11EdgeS003G019082F01LogH4 q11EdgeS003G019082F01LogH3 q11EdgeS003G019082F01LogH4_exact hBridge32
theorem q11EdgeS003G019082F01LogH2_exact : hsum (q11EdgeS003G019082F01LogY ^ 2) 2 4 = q11EdgeS003G019082F01LogH2 := by
  have hBridge1 : q11EdgeS003G019082F01LogY = N3.frac (-68749165259) (2130274090293) := rfl
  have hInt2 : (2130274090293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2130274090293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4538067699773668716825849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68749165259 : Int) * (-68749165259 : Int) * (4538067699773668716825849 : Int) = (4726447723809292537081 : Int) * 2130274090293 * 2130274090293 := rfl
  have hBridge6 : (q11EdgeS003G019082F01LogY * q11EdgeS003G019082F01LogY) = N3.frac (4726447723809292537081) (4538067699773668716825849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F01LogY ^ 2) = (q11EdgeS003G019082F01LogY * q11EdgeS003G019082F01LogY) := pow_two q11EdgeS003G019082F01LogY
  have hBridge8 : (q11EdgeS003G019082F01LogY ^ 2) = N3.frac (4726447723809292537081) (4538067699773668716825849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082F01LogH2 = N3.frac (800173853632491943872611825311821944901197919223222133545330100622660837472) (3997892678646977423360981361210490414373190511693893374349365675524079165985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082F01LogH3 = N3.frac (25190922988424009298282227306884284157267818909455) (176193611163904322267825610968303893891362020216853) := rfl
  have hInt19 : (4538067699773668716825849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (176193611163904322267825610968303893891362020216853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (799578535729395484672196272242098082874638102338778674869873135104815833197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4726447723809292537081 : Int) * (25190922988424009298282227306884284157267818909455 : Int) * (799578535729395484672196272242098082874638102338778674869873135104815833197 : Int) = (119063580619291840083110613944772405311963376888691735091393103569000855 : Int) * 4538067699773668716825849 * 176193611163904322267825610968303893891362020216853 := rfl
  have hBridge23 : ((q11EdgeS003G019082F01LogY ^ 2) * q11EdgeS003G019082F01LogH3) = N3.frac (119063580619291840083110613944772405311963376888691735091393103569000855) (799578535729395484672196272242098082874638102338778674869873135104815833197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (799578535729395484672196272242098082874638102338778674869873135104815833197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3997892678646977423360981361210490414373190511693893374349365675524079165985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 799578535729395484672196272242098082874638102338778674869873135104815833197 + (119063580619291840083110613944772405311963376888691735091393103569000855 : Int) * 5) * (3997892678646977423360981361210490414373190511693893374349365675524079165985 : Int) = (800173853632491943872611825311821944901197919223222133545330100622660837472 : Int) * 5 * 799578535729395484672196272242098082874638102338778674869873135104815833197 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G019082F01LogY ^ 2) * q11EdgeS003G019082F01LogH3)) = N3.frac (800173853632491943872611825311821944901197919223222133545330100622660837472) (3997892678646977423360981361210490414373190511693893374349365675524079165985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3997892678646977423360981361210490414373190511693893374349365675524079165985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3997892678646977423360981361210490414373190511693893374349365675524079165985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (800173853632491943872611825311821944901197919223222133545330100622660837472 : Int) * 3997892678646977423360981361210490414373190511693893374349365675524079165985 = (800173853632491943872611825311821944901197919223222133545330100622660837472 : Int) * 3997892678646977423360981361210490414373190511693893374349365675524079165985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G019082F01LogY ^ 2) * q11EdgeS003G019082F01LogH3)) = q11EdgeS003G019082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082F01LogY ^ 2) 2 3 q11EdgeS003G019082F01LogH3 q11EdgeS003G019082F01LogH2 q11EdgeS003G019082F01LogH3_exact hBridge32
theorem q11EdgeS003G019082F01LogH1_exact : hsum (q11EdgeS003G019082F01LogY ^ 2) 1 5 = q11EdgeS003G019082F01LogH1 := by
  have hBridge1 : q11EdgeS003G019082F01LogY = N3.frac (-68749165259) (2130274090293) := rfl
  have hInt2 : (2130274090293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2130274090293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4538067699773668716825849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68749165259 : Int) * (-68749165259 : Int) * (4538067699773668716825849 : Int) = (4726447723809292537081 : Int) * 2130274090293 * 2130274090293 := rfl
  have hBridge6 : (q11EdgeS003G019082F01LogY * q11EdgeS003G019082F01LogY) = N3.frac (4726447723809292537081) (4538067699773668716825849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F01LogY ^ 2) = (q11EdgeS003G019082F01LogY * q11EdgeS003G019082F01LogY) := pow_two q11EdgeS003G019082F01LogY
  have hBridge8 : (q11EdgeS003G019082F01LogY ^ 2) = N3.frac (4726447723809292537081) (4538067699773668716825849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082F01LogH1 = N3.frac (6051351190598979590766038284593835761322501722949041839741160805612869799120464780253538388544147987) (18142707632129479767632980843430984601748996613484075843910253996100809786785624267710851080409546265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082F01LogH2 = N3.frac (800173853632491943872611825311821944901197919223222133545330100622660837472) (3997892678646977423360981361210490414373190511693893374349365675524079165985) := rfl
  have hInt19 : (4538067699773668716825849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3997892678646977423360981361210490414373190511693893374349365675524079165985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18142707632129479767632980843430984601748996613484075843910253996100809786785624267710851080409546265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4726447723809292537081 : Int) * (800173853632491943872611825311821944901197919223222133545330100622660837472 : Int) * (18142707632129479767632980843430984601748996613484075843910253996100809786785624267710851080409546265 : Int) = (3781979889153001555044670116840894072836185121016558437742806912599870191923357683254695074299232 : Int) * 4538067699773668716825849 * 3997892678646977423360981361210490414373190511693893374349365675524079165985 := rfl
  have hBridge23 : ((q11EdgeS003G019082F01LogY ^ 2) * q11EdgeS003G019082F01LogH2) = N3.frac (3781979889153001555044670116840894072836185121016558437742806912599870191923357683254695074299232) (18142707632129479767632980843430984601748996613484075843910253996100809786785624267710851080409546265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18142707632129479767632980843430984601748996613484075843910253996100809786785624267710851080409546265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18142707632129479767632980843430984601748996613484075843910253996100809786785624267710851080409546265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18142707632129479767632980843430984601748996613484075843910253996100809786785624267710851080409546265 + (3781979889153001555044670116840894072836185121016558437742806912599870191923357683254695074299232 : Int) * 3) * (18142707632129479767632980843430984601748996613484075843910253996100809786785624267710851080409546265 : Int) = (6051351190598979590766038284593835761322501722949041839741160805612869799120464780253538388544147987 : Int) * 3 * 18142707632129479767632980843430984601748996613484075843910253996100809786785624267710851080409546265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G019082F01LogY ^ 2) * q11EdgeS003G019082F01LogH2)) = N3.frac (6051351190598979590766038284593835761322501722949041839741160805612869799120464780253538388544147987) (18142707632129479767632980843430984601748996613484075843910253996100809786785624267710851080409546265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18142707632129479767632980843430984601748996613484075843910253996100809786785624267710851080409546265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18142707632129479767632980843430984601748996613484075843910253996100809786785624267710851080409546265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6051351190598979590766038284593835761322501722949041839741160805612869799120464780253538388544147987 : Int) * 18142707632129479767632980843430984601748996613484075843910253996100809786785624267710851080409546265 = (6051351190598979590766038284593835761322501722949041839741160805612869799120464780253538388544147987 : Int) * 18142707632129479767632980843430984601748996613484075843910253996100809786785624267710851080409546265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G019082F01LogY ^ 2) * q11EdgeS003G019082F01LogH2)) = q11EdgeS003G019082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082F01LogY ^ 2) 1 4 q11EdgeS003G019082F01LogH2 q11EdgeS003G019082F01LogH1 q11EdgeS003G019082F01LogH2_exact hBridge32
theorem q11EdgeS003G019082F01LogH0_exact : hsum (q11EdgeS003G019082F01LogY ^ 2) 0 6 = q11EdgeS003G019082F01LogH0 := by
  have hBridge1 : q11EdgeS003G019082F01LogY = N3.frac (-68749165259) (2130274090293) := rfl
  have hInt2 : (2130274090293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2130274090293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4538067699773668716825849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68749165259 : Int) * (-68749165259 : Int) * (4538067699773668716825849 : Int) = (4726447723809292537081 : Int) * 2130274090293 * 2130274090293 := rfl
  have hBridge6 : (q11EdgeS003G019082F01LogY * q11EdgeS003G019082F01LogY) = N3.frac (4726447723809292537081) (4538067699773668716825849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F01LogY ^ 2) = (q11EdgeS003G019082F01LogY * q11EdgeS003G019082F01LogY) := pow_two q11EdgeS003G019082F01LogY
  have hBridge8 : (q11EdgeS003G019082F01LogY ^ 2) = N3.frac (4726447723809292537081) (4538067699773668716825849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082F01LogH0 = N3.frac (82361436886864789252116115557184023089230845757526015394967365627675457959091807219005833871514815895726022807361663862409932) (82332835491804012052665407965519012941973276925330025204727669863444630021169540393577667315871229026954999301890289113403985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082F01LogH1 = N3.frac (6051351190598979590766038284593835761322501722949041839741160805612869799120464780253538388544147987) (18142707632129479767632980843430984601748996613484075843910253996100809786785624267710851080409546265) := rfl
  have hInt19 : (4538067699773668716825849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18142707632129479767632980843430984601748996613484075843910253996100809786785624267710851080409546265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (82332835491804012052665407965519012941973276925330025204727669863444630021169540393577667315871229026954999301890289113403985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4726447723809292537081 : Int) * (6051351190598979590766038284593835761322501722949041839741160805612869799120464780253538388544147987 : Int) * (82332835491804012052665407965519012941973276925330025204727669863444630021169540393577667315871229026954999301890289113403985 : Int) = (28601395060777199450707591665010147257568832195990190239695764230827937922266825428166555643586868771023505471374749005947 : Int) * 4538067699773668716825849 * 18142707632129479767632980843430984601748996613484075843910253996100809786785624267710851080409546265 := rfl
  have hBridge23 : ((q11EdgeS003G019082F01LogY ^ 2) * q11EdgeS003G019082F01LogH1) = N3.frac (28601395060777199450707591665010147257568832195990190239695764230827937922266825428166555643586868771023505471374749005947) (82332835491804012052665407965519012941973276925330025204727669863444630021169540393577667315871229026954999301890289113403985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (82332835491804012052665407965519012941973276925330025204727669863444630021169540393577667315871229026954999301890289113403985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (82332835491804012052665407965519012941973276925330025204727669863444630021169540393577667315871229026954999301890289113403985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 82332835491804012052665407965519012941973276925330025204727669863444630021169540393577667315871229026954999301890289113403985 + (28601395060777199450707591665010147257568832195990190239695764230827937922266825428166555643586868771023505471374749005947 : Int) * 1) * (82332835491804012052665407965519012941973276925330025204727669863444630021169540393577667315871229026954999301890289113403985 : Int) = (82361436886864789252116115557184023089230845757526015394967365627675457959091807219005833871514815895726022807361663862409932 : Int) * 1 * 82332835491804012052665407965519012941973276925330025204727669863444630021169540393577667315871229026954999301890289113403985 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G019082F01LogY ^ 2) * q11EdgeS003G019082F01LogH1)) = N3.frac (82361436886864789252116115557184023089230845757526015394967365627675457959091807219005833871514815895726022807361663862409932) (82332835491804012052665407965519012941973276925330025204727669863444630021169540393577667315871229026954999301890289113403985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (82332835491804012052665407965519012941973276925330025204727669863444630021169540393577667315871229026954999301890289113403985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (82332835491804012052665407965519012941973276925330025204727669863444630021169540393577667315871229026954999301890289113403985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (82361436886864789252116115557184023089230845757526015394967365627675457959091807219005833871514815895726022807361663862409932 : Int) * 82332835491804012052665407965519012941973276925330025204727669863444630021169540393577667315871229026954999301890289113403985 = (82361436886864789252116115557184023089230845757526015394967365627675457959091807219005833871514815895726022807361663862409932 : Int) * 82332835491804012052665407965519012941973276925330025204727669863444630021169540393577667315871229026954999301890289113403985 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G019082F01LogY ^ 2) * q11EdgeS003G019082F01LogH1)) = q11EdgeS003G019082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082F01LogY ^ 2) 0 5 q11EdgeS003G019082F01LogH1 q11EdgeS003G019082F01LogH0 q11EdgeS003G019082F01LogH1_exact hBridge32
theorem q11EdgeS003G019082F01LogP0_exact : (q11EdgeS003G019082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G019082F01LogP0 := by
  have hBridge1 : q11EdgeS003G019082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G019082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G019082F01LogP1_exact : (q11EdgeS003G019082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G019082F01LogP1 := by
  have hBridge1 : q11EdgeS003G019082F01LogP1 = N3.frac (4726447723809292537081) (4538067699773668716825849) := rfl
  have hBridge2 : q11EdgeS003G019082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G019082F01LogY = N3.frac (-68749165259) (2130274090293) := rfl
  have hInt4 : (2130274090293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2130274090293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4538067699773668716825849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68749165259 : Int) * (-68749165259 : Int) * (4538067699773668716825849 : Int) = (4726447723809292537081 : Int) * 2130274090293 * 2130274090293 := rfl
  have hBridge8 : (q11EdgeS003G019082F01LogY * q11EdgeS003G019082F01LogY) = N3.frac (4726447723809292537081) (4538067699773668716825849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F01LogY ^ 2) = (q11EdgeS003G019082F01LogY * q11EdgeS003G019082F01LogY) := pow_two q11EdgeS003G019082F01LogY
  have hBridge10 : (q11EdgeS003G019082F01LogY ^ 2) = N3.frac (4726447723809292537081) (4538067699773668716825849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4538067699773668716825849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4538067699773668716825849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4726447723809292537081 : Int) * (4538067699773668716825849 : Int) = (4726447723809292537081 : Int) * 1 * 4538067699773668716825849 := rfl
  have hBridge15 : (q11EdgeS003G019082F01LogP0 * (q11EdgeS003G019082F01LogY ^ 2)) = N3.frac (4726447723809292537081) (4538067699773668716825849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4538067699773668716825849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4538067699773668716825849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4726447723809292537081 : Int) * 4538067699773668716825849 = (4726447723809292537081 : Int) * 4538067699773668716825849 := rfl
  have hBridge19 : (q11EdgeS003G019082F01LogP0 * (q11EdgeS003G019082F01LogY ^ 2)) = q11EdgeS003G019082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F01LogY ^ 2) 0 q11EdgeS003G019082F01LogP0 q11EdgeS003G019082F01LogP1 q11EdgeS003G019082F01LogP0_exact hBridge19
theorem q11EdgeS003G019082F01LogP2_exact : (q11EdgeS003G019082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G019082F01LogP2 := by
  have hBridge1 : q11EdgeS003G019082F01LogP2 = N3.frac (22339308085902042467909725443701001760000561) (20594058447729076628706889593697857727561794570801) := rfl
  have hBridge2 : q11EdgeS003G019082F01LogP1 = N3.frac (4726447723809292537081) (4538067699773668716825849) := rfl
  have hBridge3 : q11EdgeS003G019082F01LogY = N3.frac (-68749165259) (2130274090293) := rfl
  have hInt4 : (2130274090293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2130274090293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4538067699773668716825849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68749165259 : Int) * (-68749165259 : Int) * (4538067699773668716825849 : Int) = (4726447723809292537081 : Int) * 2130274090293 * 2130274090293 := rfl
  have hBridge8 : (q11EdgeS003G019082F01LogY * q11EdgeS003G019082F01LogY) = N3.frac (4726447723809292537081) (4538067699773668716825849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F01LogY ^ 2) = (q11EdgeS003G019082F01LogY * q11EdgeS003G019082F01LogY) := pow_two q11EdgeS003G019082F01LogY
  have hBridge10 : (q11EdgeS003G019082F01LogY ^ 2) = N3.frac (4726447723809292537081) (4538067699773668716825849) := hBridge9.trans hBridge8
  have hInt11 : (4538067699773668716825849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4538067699773668716825849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20594058447729076628706889593697857727561794570801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4726447723809292537081 : Int) * (4726447723809292537081 : Int) * (20594058447729076628706889593697857727561794570801 : Int) = (22339308085902042467909725443701001760000561 : Int) * 4538067699773668716825849 * 4538067699773668716825849 := rfl
  have hBridge15 : (q11EdgeS003G019082F01LogP1 * (q11EdgeS003G019082F01LogY ^ 2)) = N3.frac (22339308085902042467909725443701001760000561) (20594058447729076628706889593697857727561794570801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20594058447729076628706889593697857727561794570801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20594058447729076628706889593697857727561794570801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22339308085902042467909725443701001760000561 : Int) * 20594058447729076628706889593697857727561794570801 = (22339308085902042467909725443701001760000561 : Int) * 20594058447729076628706889593697857727561794570801 := rfl
  have hBridge19 : (q11EdgeS003G019082F01LogP1 * (q11EdgeS003G019082F01LogY ^ 2)) = q11EdgeS003G019082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F01LogY ^ 2) 1 q11EdgeS003G019082F01LogP1 q11EdgeS003G019082F01LogP2 q11EdgeS003G019082F01LogP1_exact hBridge19
theorem q11EdgeS003G019082F01LogP3_exact : (q11EdgeS003G019082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G019082F01LogP3 := by
  have hBridge1 : q11EdgeS003G019082F01LogP3 = N3.frac (105585571854086232340974984230230232692580566161904703275673302441) (93457231448890381325321642210115360335996661312324780179595561246017435049) := rfl
  have hBridge2 : q11EdgeS003G019082F01LogP2 = N3.frac (22339308085902042467909725443701001760000561) (20594058447729076628706889593697857727561794570801) := rfl
  have hBridge3 : q11EdgeS003G019082F01LogY = N3.frac (-68749165259) (2130274090293) := rfl
  have hInt4 : (2130274090293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2130274090293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4538067699773668716825849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68749165259 : Int) * (-68749165259 : Int) * (4538067699773668716825849 : Int) = (4726447723809292537081 : Int) * 2130274090293 * 2130274090293 := rfl
  have hBridge8 : (q11EdgeS003G019082F01LogY * q11EdgeS003G019082F01LogY) = N3.frac (4726447723809292537081) (4538067699773668716825849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F01LogY ^ 2) = (q11EdgeS003G019082F01LogY * q11EdgeS003G019082F01LogY) := pow_two q11EdgeS003G019082F01LogY
  have hBridge10 : (q11EdgeS003G019082F01LogY ^ 2) = N3.frac (4726447723809292537081) (4538067699773668716825849) := hBridge9.trans hBridge8
  have hInt11 : (20594058447729076628706889593697857727561794570801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4538067699773668716825849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (93457231448890381325321642210115360335996661312324780179595561246017435049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22339308085902042467909725443701001760000561 : Int) * (4726447723809292537081 : Int) * (93457231448890381325321642210115360335996661312324780179595561246017435049 : Int) = (105585571854086232340974984230230232692580566161904703275673302441 : Int) * 20594058447729076628706889593697857727561794570801 * 4538067699773668716825849 := rfl
  have hBridge15 : (q11EdgeS003G019082F01LogP2 * (q11EdgeS003G019082F01LogY ^ 2)) = N3.frac (105585571854086232340974984230230232692580566161904703275673302441) (93457231448890381325321642210115360335996661312324780179595561246017435049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (93457231448890381325321642210115360335996661312324780179595561246017435049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (93457231448890381325321642210115360335996661312324780179595561246017435049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (105585571854086232340974984230230232692580566161904703275673302441 : Int) * 93457231448890381325321642210115360335996661312324780179595561246017435049 = (105585571854086232340974984230230232692580566161904703275673302441 : Int) * 93457231448890381325321642210115360335996661312324780179595561246017435049 := rfl
  have hBridge19 : (q11EdgeS003G019082F01LogP2 * (q11EdgeS003G019082F01LogY ^ 2)) = q11EdgeS003G019082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F01LogY ^ 2) 2 q11EdgeS003G019082F01LogP2 q11EdgeS003G019082F01LogP3 q11EdgeS003G019082F01LogP2_exact hBridge19
theorem q11EdgeS003G019082F01LogP4_exact : (q11EdgeS003G019082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G019082F01LogP4 := by
  have hBridge1 : q11EdgeS003G019082F01LogP4 = N3.frac (499044685756848376418591845923112669936444566762512850454459957539470930123974720314721) (424115243348481345217394357378906133547379141613913461286213729778979969041741865998435479801781601) := rfl
  have hBridge2 : q11EdgeS003G019082F01LogP3 = N3.frac (105585571854086232340974984230230232692580566161904703275673302441) (93457231448890381325321642210115360335996661312324780179595561246017435049) := rfl
  have hBridge3 : q11EdgeS003G019082F01LogY = N3.frac (-68749165259) (2130274090293) := rfl
  have hInt4 : (2130274090293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2130274090293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4538067699773668716825849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68749165259 : Int) * (-68749165259 : Int) * (4538067699773668716825849 : Int) = (4726447723809292537081 : Int) * 2130274090293 * 2130274090293 := rfl
  have hBridge8 : (q11EdgeS003G019082F01LogY * q11EdgeS003G019082F01LogY) = N3.frac (4726447723809292537081) (4538067699773668716825849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F01LogY ^ 2) = (q11EdgeS003G019082F01LogY * q11EdgeS003G019082F01LogY) := pow_two q11EdgeS003G019082F01LogY
  have hBridge10 : (q11EdgeS003G019082F01LogY ^ 2) = N3.frac (4726447723809292537081) (4538067699773668716825849) := hBridge9.trans hBridge8
  have hInt11 : (93457231448890381325321642210115360335996661312324780179595561246017435049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4538067699773668716825849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (424115243348481345217394357378906133547379141613913461286213729778979969041741865998435479801781601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (105585571854086232340974984230230232692580566161904703275673302441 : Int) * (4726447723809292537081 : Int) * (424115243348481345217394357378906133547379141613913461286213729778979969041741865998435479801781601 : Int) = (499044685756848376418591845923112669936444566762512850454459957539470930123974720314721 : Int) * 93457231448890381325321642210115360335996661312324780179595561246017435049 * 4538067699773668716825849 := rfl
  have hBridge15 : (q11EdgeS003G019082F01LogP3 * (q11EdgeS003G019082F01LogY ^ 2)) = N3.frac (499044685756848376418591845923112669936444566762512850454459957539470930123974720314721) (424115243348481345217394357378906133547379141613913461286213729778979969041741865998435479801781601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (424115243348481345217394357378906133547379141613913461286213729778979969041741865998435479801781601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (424115243348481345217394357378906133547379141613913461286213729778979969041741865998435479801781601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (499044685756848376418591845923112669936444566762512850454459957539470930123974720314721 : Int) * 424115243348481345217394357378906133547379141613913461286213729778979969041741865998435479801781601 = (499044685756848376418591845923112669936444566762512850454459957539470930123974720314721 : Int) * 424115243348481345217394357378906133547379141613913461286213729778979969041741865998435479801781601 := rfl
  have hBridge19 : (q11EdgeS003G019082F01LogP3 * (q11EdgeS003G019082F01LogY ^ 2)) = q11EdgeS003G019082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F01LogY ^ 2) 3 q11EdgeS003G019082F01LogP3 q11EdgeS003G019082F01LogP4 q11EdgeS003G019082F01LogP3_exact hBridge19
theorem q11EdgeS003G019082F01LogP5_exact : (q11EdgeS003G019082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G019082F01LogP5 := by
  have hBridge1 : q11EdgeS003G019082F01LogP5 = N3.frac (2358708619074579680232850532252100599338093876399881322248673692654264103197994387779553285097690948882669401) (1924663686821392489542827718674470432409764915137585004785841633171432909585781463745971443747639120110636347316915849404249) := rfl
  have hBridge2 : q11EdgeS003G019082F01LogP4 = N3.frac (499044685756848376418591845923112669936444566762512850454459957539470930123974720314721) (424115243348481345217394357378906133547379141613913461286213729778979969041741865998435479801781601) := rfl
  have hBridge3 : q11EdgeS003G019082F01LogY = N3.frac (-68749165259) (2130274090293) := rfl
  have hInt4 : (2130274090293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2130274090293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4538067699773668716825849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68749165259 : Int) * (-68749165259 : Int) * (4538067699773668716825849 : Int) = (4726447723809292537081 : Int) * 2130274090293 * 2130274090293 := rfl
  have hBridge8 : (q11EdgeS003G019082F01LogY * q11EdgeS003G019082F01LogY) = N3.frac (4726447723809292537081) (4538067699773668716825849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F01LogY ^ 2) = (q11EdgeS003G019082F01LogY * q11EdgeS003G019082F01LogY) := pow_two q11EdgeS003G019082F01LogY
  have hBridge10 : (q11EdgeS003G019082F01LogY ^ 2) = N3.frac (4726447723809292537081) (4538067699773668716825849) := hBridge9.trans hBridge8
  have hInt11 : (424115243348481345217394357378906133547379141613913461286213729778979969041741865998435479801781601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4538067699773668716825849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1924663686821392489542827718674470432409764915137585004785841633171432909585781463745971443747639120110636347316915849404249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (499044685756848376418591845923112669936444566762512850454459957539470930123974720314721 : Int) * (4726447723809292537081 : Int) * (1924663686821392489542827718674470432409764915137585004785841633171432909585781463745971443747639120110636347316915849404249 : Int) = (2358708619074579680232850532252100599338093876399881322248673692654264103197994387779553285097690948882669401 : Int) * 424115243348481345217394357378906133547379141613913461286213729778979969041741865998435479801781601 * 4538067699773668716825849 := rfl
  have hBridge15 : (q11EdgeS003G019082F01LogP4 * (q11EdgeS003G019082F01LogY ^ 2)) = N3.frac (2358708619074579680232850532252100599338093876399881322248673692654264103197994387779553285097690948882669401) (1924663686821392489542827718674470432409764915137585004785841633171432909585781463745971443747639120110636347316915849404249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1924663686821392489542827718674470432409764915137585004785841633171432909585781463745971443747639120110636347316915849404249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1924663686821392489542827718674470432409764915137585004785841633171432909585781463745971443747639120110636347316915849404249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2358708619074579680232850532252100599338093876399881322248673692654264103197994387779553285097690948882669401 : Int) * 1924663686821392489542827718674470432409764915137585004785841633171432909585781463745971443747639120110636347316915849404249 = (2358708619074579680232850532252100599338093876399881322248673692654264103197994387779553285097690948882669401 : Int) * 1924663686821392489542827718674470432409764915137585004785841633171432909585781463745971443747639120110636347316915849404249 := rfl
  have hBridge19 : (q11EdgeS003G019082F01LogP4 * (q11EdgeS003G019082F01LogY ^ 2)) = q11EdgeS003G019082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F01LogY ^ 2) 4 q11EdgeS003G019082F01LogP4 q11EdgeS003G019082F01LogP5 q11EdgeS003G019082F01LogP4_exact hBridge19
theorem q11EdgeS003G019082F01LogP6_exact : (q11EdgeS003G019082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G019082F01LogP6 := by
  have hBridge1 : q11EdgeS003G019082F01LogP6 = N3.frac (11148312983754406779384313087731612251795432820000429175534683000185682461516267821337578734064065238137740601474329724727056558481) (8734254110091465323899916177052876479461858383631370990976904627419662006469290364250902884109010911592909071029150952958428027337013326088933632401) := rfl
  have hBridge2 : q11EdgeS003G019082F01LogP5 = N3.frac (2358708619074579680232850532252100599338093876399881322248673692654264103197994387779553285097690948882669401) (1924663686821392489542827718674470432409764915137585004785841633171432909585781463745971443747639120110636347316915849404249) := rfl
  have hBridge3 : q11EdgeS003G019082F01LogY = N3.frac (-68749165259) (2130274090293) := rfl
  have hInt4 : (2130274090293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2130274090293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4538067699773668716825849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68749165259 : Int) * (-68749165259 : Int) * (4538067699773668716825849 : Int) = (4726447723809292537081 : Int) * 2130274090293 * 2130274090293 := rfl
  have hBridge8 : (q11EdgeS003G019082F01LogY * q11EdgeS003G019082F01LogY) = N3.frac (4726447723809292537081) (4538067699773668716825849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F01LogY ^ 2) = (q11EdgeS003G019082F01LogY * q11EdgeS003G019082F01LogY) := pow_two q11EdgeS003G019082F01LogY
  have hBridge10 : (q11EdgeS003G019082F01LogY ^ 2) = N3.frac (4726447723809292537081) (4538067699773668716825849) := hBridge9.trans hBridge8
  have hInt11 : (1924663686821392489542827718674470432409764915137585004785841633171432909585781463745971443747639120110636347316915849404249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4538067699773668716825849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8734254110091465323899916177052876479461858383631370990976904627419662006469290364250902884109010911592909071029150952958428027337013326088933632401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2358708619074579680232850532252100599338093876399881322248673692654264103197994387779553285097690948882669401 : Int) * (4726447723809292537081 : Int) * (8734254110091465323899916177052876479461858383631370990976904627419662006469290364250902884109010911592909071029150952958428027337013326088933632401 : Int) = (11148312983754406779384313087731612251795432820000429175534683000185682461516267821337578734064065238137740601474329724727056558481 : Int) * 1924663686821392489542827718674470432409764915137585004785841633171432909585781463745971443747639120110636347316915849404249 * 4538067699773668716825849 := rfl
  have hBridge15 : (q11EdgeS003G019082F01LogP5 * (q11EdgeS003G019082F01LogY ^ 2)) = N3.frac (11148312983754406779384313087731612251795432820000429175534683000185682461516267821337578734064065238137740601474329724727056558481) (8734254110091465323899916177052876479461858383631370990976904627419662006469290364250902884109010911592909071029150952958428027337013326088933632401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8734254110091465323899916177052876479461858383631370990976904627419662006469290364250902884109010911592909071029150952958428027337013326088933632401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8734254110091465323899916177052876479461858383631370990976904627419662006469290364250902884109010911592909071029150952958428027337013326088933632401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11148312983754406779384313087731612251795432820000429175534683000185682461516267821337578734064065238137740601474329724727056558481 : Int) * 8734254110091465323899916177052876479461858383631370990976904627419662006469290364250902884109010911592909071029150952958428027337013326088933632401 = (11148312983754406779384313087731612251795432820000429175534683000185682461516267821337578734064065238137740601474329724727056558481 : Int) * 8734254110091465323899916177052876479461858383631370990976904627419662006469290364250902884109010911592909071029150952958428027337013326088933632401 := rfl
  have hBridge19 : (q11EdgeS003G019082F01LogP5 * (q11EdgeS003G019082F01LogY ^ 2)) = q11EdgeS003G019082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F01LogY ^ 2) 5 q11EdgeS003G019082F01LogP5 q11EdgeS003G019082F01LogP6 q11EdgeS003G019082F01LogP5_exact hBridge19
def q11EdgeS003G019082F01LogPositive : QI := ⟨((2977501016499 : Rat) / 1099511627776), ((2977501016501 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G019082F01LogPositive_exact : logPos q11EdgeS003G019082F01LogArgument q11EdgeS003G019082F01LogK = q11EdgeS003G019082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G019082F01LogArgument q11EdgeS003G019082F01LogK q11EdgeS003G019082F01LogDown q11EdgeS003G019082F01LogUp q11EdgeS003G019082F01LogY q11EdgeS003G019082F01LogH0 q11EdgeS003G019082F01LogP6 q11EdgeS003G019082F01LogPositive
    q11EdgeS003G019082F01LogDown_exact q11EdgeS003G019082F01LogUp_exact q11EdgeS003G019082F01LogY_exact q11EdgeS003G019082F01LogH0_exact q11EdgeS003G019082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082F01LogDown = N3.frac (1030762462517) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G019082F01LogUp = N3.frac (515381231259) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G019082F01LogY = N3.frac (-68749165259) (2130274090293) := rfl
  have hBridge7 : q11EdgeS003G019082F01LogH0 = N3.frac (82361436886864789252116115557184023089230845757526015394967365627675457959091807219005833871514815895726022807361663862409932) (82332835491804012052665407965519012941973276925330025204727669863444630021169540393577667315871229026954999301890289113403985) := rfl
  have hBridge8 : q11EdgeS003G019082F01LogP6 = N3.frac (11148312983754406779384313087731612251795432820000429175534683000185682461516267821337578734064065238137740601474329724727056558481) (8734254110091465323899916177052876479461858383631370990976904627419662006469290364250902884109010911592909071029150952958428027337013326088933632401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1030762462517 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1030762462516 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G019082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2130274090293 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2130274090292 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-68749165259 : Int) * 1 < (0 : Int) * 2130274090293 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68749165258 rfl
  have hBridge16 : q11EdgeS003G019082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G019082F01LogY) = N3.frac (68749165259) (2130274090293) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-68749165259) (2130274090293))
  have hInt18 : (2130274090293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (82332835491804012052665407965519012941973276925330025204727669863444630021169540393577667315871229026954999301890289113403985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (175391506228546015032939409559655731206557416098423587531799998001155140753722899993849582420958581496128416713682785716347435658476017605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-68749165259 : Int) * (82361436886864789252116115557184023089230845757526015394967365627675457959091807219005833871514815895726022807361663862409932 : Int) * (175391506228546015032939409559655731206557416098423587531799998001155140753722899993849582420958581496128416713682785716347435658476017605 : Int) = (-5662280035503765882681937843897985268036003118184495075380389576448936323248109516052401278517871850682228453770110150658028653070952388 : Int) * 2130274090293 * 82332835491804012052665407965519012941973276925330025204727669863444630021169540393577667315871229026954999301890289113403985 := rfl
  have hBridge22 : (q11EdgeS003G019082F01LogY * q11EdgeS003G019082F01LogH0) = N3.frac (-5662280035503765882681937843897985268036003118184495075380389576448936323248109516052401278517871850682228453770110150658028653070952388) (175391506228546015032939409559655731206557416098423587531799998001155140753722899993849582420958581496128416713682785716347435658476017605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (175391506228546015032939409559655731206557416098423587531799998001155140753722899993849582420958581496128416713682785716347435658476017605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (175391506228546015032939409559655731206557416098423587531799998001155140753722899993849582420958581496128416713682785716347435658476017605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-5662280035503765882681937843897985268036003118184495075380389576448936323248109516052401278517871850682228453770110150658028653070952388 : Int) * (175391506228546015032939409559655731206557416098423587531799998001155140753722899993849582420958581496128416713682785716347435658476017605 : Int) = (-11324560071007531765363875687795970536072006236368990150760779152897872646496219032104802557035743701364456907540220301316057306141904776 : Int) * 1 * 175391506228546015032939409559655731206557416098423587531799998001155140753722899993849582420958581496128416713682785716347435658476017605 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G019082F01LogY * q11EdgeS003G019082F01LogH0)) = N3.frac (-11324560071007531765363875687795970536072006236368990150760779152897872646496219032104802557035743701364456907540220301316057306141904776) (175391506228546015032939409559655731206557416098423587531799998001155140753722899993849582420958581496128416713682785716347435658476017605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2130274090293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8734254110091465323899916177052876479461858383631370990976904627419662006469290364250902884109010911592909071029150952958428027337013326088933632401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18606355228762992563894248525050270764044506866381514239659715416549442584772902611545862749849213225537595018836092267597689302982670598561721257377492344383493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68749165259 : Int) * (11148312983754406779384313087731612251795432820000429175534683000185682461516267821337578734064065238137740601474329724727056558481 : Int) * (18606355228762992563894248525050270764044506866381514239659715416549442584772902611545862749849213225537595018836092267597689302982670598561721257377492344383493 : Int) = (766437211679187093945402094740657176137193330403641905839759041265943411232479804166041086815094433750088718015632753291516390007650067011579 : Int) * 2130274090293 * 8734254110091465323899916177052876479461858383631370990976904627419662006469290364250902884109010911592909071029150952958428027337013326088933632401 := rfl
  have hBridge32 : ((-q11EdgeS003G019082F01LogY) * q11EdgeS003G019082F01LogP6) = N3.frac (766437211679187093945402094740657176137193330403641905839759041265943411232479804166041086815094433750088718015632753291516390007650067011579) (18606355228762992563894248525050270764044506866381514239659715416549442584772902611545862749849213225537595018836092267597689302982670598561721257377492344383493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2130274090293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2130274090293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4538067699773668716825849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-68749165259 : Int) * (-68749165259 : Int) * (4538067699773668716825849 : Int) = (4726447723809292537081 : Int) * 2130274090293 * 2130274090293 := rfl
  have hBridge37 : (q11EdgeS003G019082F01LogY * q11EdgeS003G019082F01LogY) = N3.frac (4726447723809292537081) (4538067699773668716825849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G019082F01LogY ^ 2) = (q11EdgeS003G019082F01LogY * q11EdgeS003G019082F01LogY) := pow_two q11EdgeS003G019082F01LogY
  have hBridge39 : (q11EdgeS003G019082F01LogY ^ 2) = N3.frac (4726447723809292537081) (4538067699773668716825849) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4538067699773668716825849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4538067699773668716825849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4538067699773668716825849 - (4726447723809292537081 : Int) * 1) * (4538067699773668716825849 : Int) = (4533341252049859424288768 : Int) * 1 * 4538067699773668716825849 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G019082F01LogY ^ 2)) = N3.frac (4533341252049859424288768) (4538067699773668716825849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (18606355228762992563894248525050270764044506866381514239659715416549442584772902611545862749849213225537595018836092267597689302982670598561721257377492344383493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4538067699773668716825849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (18586976503909733987253464461814484705665926202840095765084504489864196618305869278834944884304976843860744824826920796652986163074933447472064141408918596222976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4533341252049859424288768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (766437211679187093945402094740657176137193330403641905839759041265943411232479804166041086815094433750088718015632753291516390007650067011579 : Int) * 4538067699773668716825849 * (18586976503909733987253464461814484705665926202840095765084504489864196618305869278834944884304976843860744824826920796652986163074933447472064141408918596222976 : Int) = (766437211679187093945402094740657176137193330403641905839759041265943411232479804166041086815094433750088718015632753291516390007650067011579 : Int) * 18606355228762992563894248525050270764044506866381514239659715416549442584772902611545862749849213225537595018836092267597689302982670598561721257377492344383493 * (4533341252049859424288768 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G019082F01LogY) * q11EdgeS003G019082F01LogP6) / ((1 : Rat) - (q11EdgeS003G019082F01LogY ^ 2))) = N3.frac (766437211679187093945402094740657176137193330403641905839759041265943411232479804166041086815094433750088718015632753291516390007650067011579) (18586976503909733987253464461814484705665926202840095765084504489864196618305869278834944884304976843860744824826920796652986163074933447472064141408918596222976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (18586976503909733987253464461814484705665926202840095765084504489864196618305869278834944884304976843860744824826920796652986163074933447472064141408918596222976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (9293488251954866993626732230907242352832963101420047882542252244932098309152934639417472442152488421930372412413460398326493081537466723736032070704459298111488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (766437211679187093945402094740657176137193330403641905839759041265943411232479804166041086815094433750088718015632753291516390007650067011579 : Int) * (9293488251954866993626732230907242352832963101420047882542252244932098309152934639417472442152488421930372412413460398326493081537466723736032070704459298111488 : Int) = (766437211679187093945402094740657176137193330403641905839759041265943411232479804166041086815094433750088718015632753291516390007650067011579 : Int) * 1 * 18586976503909733987253464461814484705665926202840095765084504489864196618305869278834944884304976843860744824826920796652986163074933447472064141408918596222976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G019082F01LogY) * q11EdgeS003G019082F01LogP6) / ((1 : Rat) - (q11EdgeS003G019082F01LogY ^ 2)))) = N3.frac (766437211679187093945402094740657176137193330403641905839759041265943411232479804166041086815094433750088718015632753291516390007650067011579) (9293488251954866993626732230907242352832963101420047882542252244932098309152934639417472442152488421930372412413460398326493081537466723736032070704459298111488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS003G019082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS003G019082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G019082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G019082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((515381231259 : Int) * 1099511627776 - (1030762462517 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G019082F01LogUp - q11EdgeS003G019082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1030762462517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1030762462517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1030762462517 : Int) = (1 : Int) * 1099511627776 * (1030762462517 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G019082F01LogUp - q11EdgeS003G019082F01LogDown) / q11EdgeS003G019082F01LogDown) = N3.frac (1) (1030762462517) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (175391506228546015032939409559655731206557416098423587531799998001155140753722899993849582420958581496128416713682785716347435658476017605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9293488251954866993626732230907242352832963101420047882542252244932098309152934639417472442152488421930372412413460398326493081537466723736032070704459298111488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3577992977002623792546291908899288305840690794046718434778767114298857849023879836175726890228708042443193378779182253355699836391924688638372347221216829772922880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-11324560071007531765363875687795970536072006236368990150760779152897872646496219032104802557035743701364456907540220301316057306141904776 : Int) * 9293488251954866993626732230907242352832963101420047882542252244932098309152934639417472442152488421930372412413460398326493081537466723736032070704459298111488 - (766437211679187093945402094740657176137193330403641905839759041265943411232479804166041086815094433750088718015632753291516390007650067011579 : Int) * 175391506228546015032939409559655731206557416098423587531799998001155140753722899993849582420958581496128416713682785716347435658476017605) * (3577992977002623792546291908899288305840690794046718434778767114298857849023879836175726890228708042443193378779182253355699836391924688638372347221216829772922880 : Int) = (-231021428990468080795476340886174609189060495674734085890470289721713897811567114797911690454327227656108454047872203055714689177699361786694078354529151420059771 : Int) * 175391506228546015032939409559655731206557416098423587531799998001155140753722899993849582420958581496128416713682785716347435658476017605 * 9293488251954866993626732230907242352832963101420047882542252244932098309152934639417472442152488421930372412413460398326493081537466723736032070704459298111488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G019082F01LogY * q11EdgeS003G019082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G019082F01LogY) * q11EdgeS003G019082F01LogP6) / ((1 : Rat) - (q11EdgeS003G019082F01LogY ^ 2))))) = N3.frac (-231021428990468080795476340886174609189060495674734085890470289721713897811567114797911690454327227656108454047872203055714689177699361786694078354529151420059771) (3577992977002623792546291908899288305840690794046718434778767114298857849023879836175726890228708042443193378779182253355699836391924688638372347221216829772922880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G019082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3577992977002623792546291908899288305840690794046718434778767114298857849023879836175726890228708042443193378779182253355699836391924688638372347221216829772922880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (341224000644934062246922675027779417594975547222778171041371070318113121893299087159702958128805927509612405660551286063737853659813374389493212434884722688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-231021428990468080795476340886174609189060495674734085890470289721713897811567114797911690454327227656108454047872203055714689177699361786694078354529151420059771 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 3577992977002623792546291908899288305840690794046718434778767114298857849023879836175726890228708042443193378779182253355699836391924688638372347221216829772922880) * (341224000644934062246922675027779417594975547222778171041371070318113121893299087159702958128805927509612405660551286063737853659813374389493212434884722688000000000000000000000 : Int) = (924041895608916053316148878336713555194016569340444749767231732268614657049840715669999932131905132783048174249841406243017232818829255563524192557338631536356891545839508014709 : Int) * 3577992977002623792546291908899288305840690794046718434778767114298857849023879836175726890228708042443193378779182253355699836391924688638372347221216829772922880 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G019082F01LogY * q11EdgeS003G019082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G019082F01LogY) * q11EdgeS003G019082F01LogP6) / ((1 : Rat) - (q11EdgeS003G019082F01LogY ^ 2))))) + ((q11EdgeS003G019082F01LogK : Rat) * L2.lo)) = N3.frac (924041895608916053316148878336713555194016569340444749767231732268614657049840715669999932131905132783048174249841406243017232818829255563524192557338631536356891545839508014709) (341224000644934062246922675027779417594975547222778171041371070318113121893299087159702958128805927509612405660551286063737853659813374389493212434884722688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (175391506228546015032939409559655731206557416098423587531799998001155140753722899993849582420958581496128416713682785716347435658476017605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9293488251954866993626732230907242352832963101420047882542252244932098309152934639417472442152488421930372412413460398326493081537466723736032070704459298111488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3577992977002623792546291908899288305840690794046718434778767114298857849023879836175726890228708042443193378779182253355699836391924688638372347221216829772922880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-11324560071007531765363875687795970536072006236368990150760779152897872646496219032104802557035743701364456907540220301316057306141904776 : Int) * 9293488251954866993626732230907242352832963101420047882542252244932098309152934639417472442152488421930372412413460398326493081537466723736032070704459298111488 + (766437211679187093945402094740657176137193330403641905839759041265943411232479804166041086815094433750088718015632753291516390007650067011579 : Int) * 175391506228546015032939409559655731206557416098423587531799998001155140753722899993849582420958581496128416713682785716347435658476017605) * (3577992977002623792546291908899288305840690794046718434778767114298857849023879836175726890228708042443193378779182253355699836391924688638372347221216829772922880 : Int) = (-231021428990468080205319687893200546851100882724428060264831425310909630314952653023135263805317778448256817200249489068146376305662141752226458048638599821143941 : Int) * 175391506228546015032939409559655731206557416098423587531799998001155140753722899993849582420958581496128416713682785716347435658476017605 * 9293488251954866993626732230907242352832963101420047882542252244932098309152934639417472442152488421930372412413460398326493081537466723736032070704459298111488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G019082F01LogY * q11EdgeS003G019082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082F01LogY) * q11EdgeS003G019082F01LogP6) / ((1 : Rat) - (q11EdgeS003G019082F01LogY ^ 2))))) = N3.frac (-231021428990468080205319687893200546851100882724428060264831425310909630314952653023135263805317778448256817200249489068146376305662141752226458048638599821143941) (3577992977002623792546291908899288305840690794046718434778767114298857849023879836175726890228708042443193378779182253355699836391924688638372347221216829772922880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3577992977002623792546291908899288305840690794046718434778767114298857849023879836175726890228708042443193378779182253355699836391924688638372347221216829772922880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1030762462517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3577992977002623792546291908899288305840690794046718434778767114298857849023879836175726890228708042443193378779182253355699836391924688638372347221216829772922880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-231021428990468080205319687893200546851100882724428060264831425310909630314952653023135263805317778448256817200249489068146376305662141752226458048638599821143941 : Int) * 1030762462517 + (1 : Int) * 3577992977002623792546291908899288305840690794046718434778767114298857849023879836175726890228708042443193378779182253355699836391924688638372347221216829772922880) * (3577992977002623792546291908899288305840690794046718434778767114298857849023879836175726890228708042443193378779182253355699836391924688638372347221216829772922880 : Int) = (-231021428986996870196113892603202010074768369373280449893758944527326055703573227590643411101840651782645828393865975107896138229077697070734198983128631327207301 : Int) * 3577992977002623792546291908899288305840690794046718434778767114298857849023879836175726890228708042443193378779182253355699836391924688638372347221216829772922880 * 1030762462517 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G019082F01LogY * q11EdgeS003G019082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082F01LogY) * q11EdgeS003G019082F01LogP6) / ((1 : Rat) - (q11EdgeS003G019082F01LogY ^ 2))))) + ((q11EdgeS003G019082F01LogUp - q11EdgeS003G019082F01LogDown) / q11EdgeS003G019082F01LogDown)) = N3.frac (-231021428986996870196113892603202010074768369373280449893758944527326055703573227590643411101840651782645828393865975107896138229077697070734198983128631327207301) (3577992977002623792546291908899288305840690794046718434778767114298857849023879836175726890228708042443193378779182253355699836391924688638372347221216829772922880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G019082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3577992977002623792546291908899288305840690794046718434778767114298857849023879836175726890228708042443193378779182253355699836391924688638372347221216829772922880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (341224000644934062246922675027779417594975547222778171041371070318113121893299087159702958128805927509612405660551286063737853659813374389493212434884722688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-231021428986996870196113892603202010074768369373280449893758944527326055703573227590643411101840651782645828393865975107896138229077697070734198983128631327207301 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 3577992977002623792546291908899288305840690794046718434778767114298857849023879836175726890228708042443193378779182253355699836391924688638372347221216829772922880) * (341224000644934062246922675027779417594975547222778171041371070318113121893299087159702958128805927509612405660551286063737853659813374389493212434884722688000000000000000000000 : Int) = (924041895609247093757058685560127317695206496817046425680095855457641939368633912888366908941271558794912410434430893330037279478655381064144336325360045229537544105967230499211 : Int) * 3577992977002623792546291908899288305840690794046718434778767114298857849023879836175726890228708042443193378779182253355699836391924688638372347221216829772922880 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G019082F01LogY * q11EdgeS003G019082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082F01LogY) * q11EdgeS003G019082F01LogP6) / ((1 : Rat) - (q11EdgeS003G019082F01LogY ^ 2))))) + ((q11EdgeS003G019082F01LogUp - q11EdgeS003G019082F01LogDown) / q11EdgeS003G019082F01LogDown)) + ((q11EdgeS003G019082F01LogK : Rat) * L2.hi)) = N3.frac (924041895609247093757058685560127317695206496817046425680095855457641939368633912888366908941271558794912410434430893330037279478655381064144336325360045229537544105967230499211) (341224000644934062246922675027779417594975547222778171041371070318113121893299087159702958128805927509612405660551286063737853659813374389493212434884722688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (341224000644934062246922675027779417594975547222778171041371070318113121893299087159702958128805927509612405660551286063737853659813374389493212434884722688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2977501016499 : Int) * 341224000644934062246922675027779417594975547222778171041371070318113121893299087159702958128805927509612405660551286063737853659813374389493212434884722688000000000000000000000 ≤ (924041895608916053316148878336713555194016569340444749767231732268614657049840715669999932131905132783048174249841406243017232818829255563524192557338631536356891545839508014709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33354565534851137691045541827279920156800845891511797231299120394035813198059248743654357331273680675816488603574514691294095909495559545254323582325919129490377703690740957184 rfl
  have hInt115 : (924041895608916053316148878336713555194016569340444749767231732268614657049840715669999932131905132783048174249841406243017232818829255563524192557338631536356891545839508014709 : Int) * 1099511627776 < ((2977501016499 : Int)+1) * 341224000644934062246922675027779417594975547222778171041371070318113121893299087159702958128805927509612405660551286063737853659813374389493212434884722688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 307869435110082924555877133200499497438174701331266373810071949924077308695239838416048600797532246833795917056976771372443757750317814844238888852558803558509622296309259042815 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G019082F01LogY * q11EdgeS003G019082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G019082F01LogY) * q11EdgeS003G019082F01LogP6) / ((1 : Rat) - (q11EdgeS003G019082F01LogY ^ 2))))) + ((q11EdgeS003G019082F01LogK : Rat) * L2.lo))) = N3.frac (2977501016499) 1099511627776 := root129_rdn_cert (2977501016499 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (341224000644934062246922675027779417594975547222778171041371070318113121893299087159702958128805927509612405660551286063737853659813374389493212434884722688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2977501016501 : Int)-1) * 341224000644934062246922675027779417594975547222778171041371070318113121893299087159702958128805927509612405660551286063737853659813374389493212434884722688000000000000000000000 < (924041895609247093757058685560127317695206496817046425680095855457641939368633912888366908941271558794912410434430893330037279478655381064144336325360045229537544105967230499211 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56113378934343958062151774043506799295522134391576452068303374485734720786830157774473306750781968803110636329367292716451236567799356988127815761196323657424241102079693684735 rfl
  have hInt119 : (924041895609247093757058685560127317695206496817046425680095855457641939368633912888366908941271558794912410434430893330037279478655381064144336325360045229537544105967230499211 : Int) * 1099511627776 ≤ (2977501016501 : Int) * 341224000644934062246922675027779417594975547222778171041371070318113121893299087159702958128805927509612405660551286063737853659813374389493212434884722688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 285110621710590104184770900984272618299453412831201718973067695832378401106468929385229651378023958706501769331183993347286617092014017401365396673688399030575758897920306315264 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G019082F01LogY * q11EdgeS003G019082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082F01LogY) * q11EdgeS003G019082F01LogP6) / ((1 : Rat) - (q11EdgeS003G019082F01LogY ^ 2))))) + ((q11EdgeS003G019082F01LogUp - q11EdgeS003G019082F01LogDown) / q11EdgeS003G019082F01LogDown)) + ((q11EdgeS003G019082F01LogK : Rat) * L2.hi))) = N3.frac (2977501016501) 1099511627776 := root129_rup_cert (2977501016501 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G019082F01LogPositive.lo = N3.frac (2977501016499) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G019082F01LogPositive.hi = N3.frac (2977501016501) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2977501016499 : Int) * 1099511627776 = (2977501016499 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G019082F01LogY * q11EdgeS003G019082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G019082F01LogY) * q11EdgeS003G019082F01LogP6) / ((1 : Rat) - (q11EdgeS003G019082F01LogY ^ 2))))) + ((q11EdgeS003G019082F01LogK : Rat) * L2.lo))) = q11EdgeS003G019082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2977501016501 : Int) * 1099511627776 = (2977501016501 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G019082F01LogY * q11EdgeS003G019082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082F01LogY) * q11EdgeS003G019082F01LogP6) / ((1 : Rat) - (q11EdgeS003G019082F01LogY ^ 2))))) + ((q11EdgeS003G019082F01LogUp - q11EdgeS003G019082F01LogDown) / q11EdgeS003G019082F01LogDown)) + ((q11EdgeS003G019082F01LogK : Rat) * L2.hi))) = q11EdgeS003G019082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G019082F01LogValue : QI := ⟨((2977501016499 : Rat) / 1099511627776), ((2977501016501 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G019082F01LogValue_exact : logI q11EdgeS003G019082F01LogArgument = q11EdgeS003G019082F01LogValue := by
  refine q11LogI082_exact q11EdgeS003G019082F01LogArgument q11EdgeS003G019082F01LogK q11EdgeS003G019082F01LogPositive q11EdgeS003G019082F01LogValue q11EdgeS003G019082F01LogK_exact q11EdgeS003G019082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082F01LogArgument = N3.frac (24289300112865252369363747762047382453176761) (1619333313675035703899554933184694025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1619333313675035703899554933184694025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1619333313675035703899554933184694024999999 rfl
  have hInt7 : (0 : Int) * 1619333313675035703899554933184694025000000 < (24289300112865252369363747762047382453176761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24289300112865252369363747762047382453176760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G019082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G019082F01LogPositive.lo = N3.frac (2977501016499) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G019082F01LogPositive.hi = N3.frac (2977501016501) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G019082F01LogValue.lo = N3.frac (2977501016499) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G019082F01LogValue.hi = N3.frac (2977501016501) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2977501016499 : Int) * 1099511627776 = (2977501016499 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G019082F01LogPositive.lo = q11EdgeS003G019082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2977501016501 : Int) * 1099511627776 = (2977501016501 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G019082F01LogPositive.hi = q11EdgeS003G019082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G019082F01AtanMagnitude : Rat := ((4913411372027880412181 : Rat) / 384303008175000000000)
def q11EdgeS003G019082F01AtanReduced : Rat := ((384303008175000000000 : Rat) / 4913411372027880412181)
def q11EdgeS003G019082F01AtanRatio : Rat := ((384303008175000000000 : Rat) / 4913411372027880412181)
def q11EdgeS003G019082F01AtanDown : Rat := ((42999211147 : Rat) / 549755813888)
def q11EdgeS003G019082F01AtanUp : Rat := ((85998422295 : Rat) / 1099511627776)
def q11EdgeS003G019082F01AtanIndex : Nat := 0
theorem q11EdgeS003G019082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G019082F01AtanArgument = q11EdgeS003G019082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G019082F01AtanArgument = N3.frac (4913411372027880412181) (384303008175000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (384303008175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384303008174999999999 rfl
  have hInt5 : (0 : Int) * 384303008175000000000 ≤ (4913411372027880412181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4913411372027880412181 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G019082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G019082F01AtanMagnitude = N3.frac (4913411372027880412181) (384303008175000000000) := rfl
  have hInt8 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4913411372027880412181 : Int) * 384303008175000000000 = (4913411372027880412181 : Int) * 384303008175000000000 := rfl
  have hBridge11 : q11EdgeS003G019082F01AtanArgument = q11EdgeS003G019082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G019082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G019082F01AtanMagnitude = q11EdgeS003G019082F01AtanReduced := by
  have hBridge1 : q11EdgeS003G019082F01AtanMagnitude = N3.frac (4913411372027880412181) (384303008175000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (384303008175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384303008174999999999 rfl
  have hInt5 : (1 : Int) * 384303008175000000000 < (4913411372027880412181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4529108363852880412180 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G019082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4913411372027880412181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4913411372027880412181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 384303008175000000000 * (4913411372027880412181 : Int) = (384303008175000000000 : Int) * 1 * (4913411372027880412181 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G019082F01AtanMagnitude) = N3.frac (384303008175000000000) (4913411372027880412181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G019082F01AtanReduced = N3.frac (384303008175000000000) (4913411372027880412181) := rfl
  have hInt14 : (4913411372027880412181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4913411372027880412181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (384303008175000000000 : Int) * 4913411372027880412181 = (384303008175000000000 : Int) * 4913411372027880412181 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G019082F01AtanMagnitude) = q11EdgeS003G019082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G019082F01AtanIndex_exact : atIdx q11EdgeS003G019082F01AtanReduced = q11EdgeS003G019082F01AtanIndex := by
  have hBridge1 : q11EdgeS003G019082F01AtanReduced = N3.frac (384303008175000000000) (4913411372027880412181) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4913411372027880412181 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4913411372027880412180 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (384303008175000000000 : Int) * 8 < (1 : Int) * 4913411372027880412181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1838987306627880412180 rfl
  have hBridge13 : q11EdgeS003G019082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G019082F01AtanIndex]
theorem q11EdgeS003G019082F01AtanRatio_exact : (q11EdgeS003G019082F01AtanReduced - (q11EdgeS003G019082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G019082F01AtanReduced * ((q11EdgeS003G019082F01AtanIndex : Rat) / 4)) = q11EdgeS003G019082F01AtanRatio := by
  have hBridge1 : q11EdgeS003G019082F01AtanReduced = N3.frac (384303008175000000000) (4913411372027880412181) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G019082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G019082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G019082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G019082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4913411372027880412181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4913411372027880412181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((384303008175000000000 : Int) * 1 - (0 : Int) * 4913411372027880412181) * (4913411372027880412181 : Int) = (384303008175000000000 : Int) * 4913411372027880412181 * 1 := rfl
  have hBridge16 : (q11EdgeS003G019082F01AtanReduced - ((q11EdgeS003G019082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (384303008175000000000) (4913411372027880412181) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4913411372027880412181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (384303008175000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4913411372027880412181 * 1 := rfl
  have hBridge22 : (q11EdgeS003G019082F01AtanReduced * ((q11EdgeS003G019082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G019082F01AtanReduced * ((q11EdgeS003G019082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4913411372027880412181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4913411372027880412181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (384303008175000000000 : Int) * 1 * (4913411372027880412181 : Int) = (384303008175000000000 : Int) * 4913411372027880412181 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G019082F01AtanReduced - ((q11EdgeS003G019082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G019082F01AtanReduced * ((q11EdgeS003G019082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (384303008175000000000) (4913411372027880412181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G019082F01AtanRatio = N3.frac (384303008175000000000) (4913411372027880412181) := rfl
  have hInt35 : (4913411372027880412181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4913411372027880412181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (384303008175000000000 : Int) * 4913411372027880412181 = (384303008175000000000 : Int) * 4913411372027880412181 := rfl
  have hBridge38 : ((q11EdgeS003G019082F01AtanReduced - ((q11EdgeS003G019082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G019082F01AtanReduced * ((q11EdgeS003G019082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G019082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G019082F01AtanDown_exact : rdn q11EdgeS003G019082F01AtanRatio = q11EdgeS003G019082F01AtanDown := by
  have hBridge1 : q11EdgeS003G019082F01AtanRatio = N3.frac (384303008175000000000) (4913411372027880412181) := rfl
  have hInt2 : 0 < (4913411372027880412181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (85998422294 : Int) * 4913411372027880412181 ≤ (384303008175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1912086240327580436786 rfl
  have hInt4 : (384303008175000000000 : Int) * 1099511627776 < ((85998422294 : Int)+1) * 4913411372027880412181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3001325131700299975394 rfl
  have hBridge5 : (rdn q11EdgeS003G019082F01AtanRatio) = N3.frac (85998422294) 1099511627776 := root129_rdn_cert (85998422294 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G019082F01AtanDown = N3.frac (42999211147) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (85998422294 : Int) * 549755813888 = (42999211147 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G019082F01AtanRatio) = q11EdgeS003G019082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G019082F01AtanUp_exact : rup q11EdgeS003G019082F01AtanRatio = q11EdgeS003G019082F01AtanUp := by
  have hBridge1 : q11EdgeS003G019082F01AtanRatio = N3.frac (384303008175000000000) (4913411372027880412181) := rfl
  have hInt2 : 0 < (4913411372027880412181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((85998422295 : Int)-1) * 4913411372027880412181 < (384303008175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1912086240327580436785 rfl
  have hInt4 : (384303008175000000000 : Int) * 1099511627776 ≤ (85998422295 : Int) * 4913411372027880412181 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3001325131700299975395 rfl
  have hBridge5 : (rup q11EdgeS003G019082F01AtanRatio) = N3.frac (85998422295) 1099511627776 := root129_rup_cert (85998422295 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G019082F01AtanUp = N3.frac (85998422295) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (85998422295 : Int) * 1099511627776 = (85998422295 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G019082F01AtanRatio) = q11EdgeS003G019082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G019082F01AtanH0 : Rat := ((8720035903295167361482027170265588196228058168107544000057790672660814670900628571574020150209580509906185562652655677437 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G019082F01AtanH1 : Rat := ((9601753492316594115932618188464535904649568020653994272460713423014376894436392470010226060153947 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G019082F01AtanH2 : Rat := ((19048436811609985359813321219885640584967205273824885613196521160906666637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G019082F01AtanH3 : Rat := ((9000228729491653479310847469855626513279857327375 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G019082F01AtanH4 : Rat := ((3307905614506851628941503 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G019082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G019082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G019082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G019082F01AtanP1 : Rat := ((1848932159264289055609 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G019082F01AtanP2 : Rat := ((3418550129561706349444287564576697094360881 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G019082F01AtanP3 : Rat := ((6320667272603740829695923021174854182167488309389170598923231529 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G019082F01AtanP4 : Rat := ((11686484988326359268021290687399555457448977780949508700638465451412050884089863096161 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G019082F01AtanP5 : Rat := ((21607517923675955318985793529046845597459466068769616513890332731330461569230794128077345782773491443417049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G019082F01AtanP6 : Rat := ((39950834770964011790422795692984449162129629646390451191601808183216364119822529370736644209803600850281655659319125140139677841 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G019082F01AtanH6_exact : hsum (-q11EdgeS003G019082F01AtanDown ^ 2) 6 0 = q11EdgeS003G019082F01AtanH6 := by
  have hBridge1 : q11EdgeS003G019082F01AtanDown = N3.frac (42999211147) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42999211147 : Int) * (42999211147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1848932159264289055609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G019082F01AtanDown * q11EdgeS003G019082F01AtanDown) = N3.frac (1848932159264289055609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F01AtanDown ^ 2) = (q11EdgeS003G019082F01AtanDown * q11EdgeS003G019082F01AtanDown) := pow_two q11EdgeS003G019082F01AtanDown
  have hBridge8 : (q11EdgeS003G019082F01AtanDown ^ 2) = N3.frac (1848932159264289055609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082F01AtanDown ^ 2)) = N3.frac (-1848932159264289055609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1848932159264289055609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G019082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G019082F01AtanH5_exact : hsum (-q11EdgeS003G019082F01AtanDown ^ 2) 5 1 = q11EdgeS003G019082F01AtanH5 := by
  have hBridge1 : q11EdgeS003G019082F01AtanDown = N3.frac (42999211147) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42999211147 : Int) * (42999211147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1848932159264289055609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G019082F01AtanDown * q11EdgeS003G019082F01AtanDown) = N3.frac (1848932159264289055609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F01AtanDown ^ 2) = (q11EdgeS003G019082F01AtanDown * q11EdgeS003G019082F01AtanDown) := pow_two q11EdgeS003G019082F01AtanDown
  have hBridge8 : (q11EdgeS003G019082F01AtanDown ^ 2) = N3.frac (1848932159264289055609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082F01AtanDown ^ 2)) = N3.frac (-1848932159264289055609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1848932159264289055609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1848932159264289055609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G019082F01AtanDown ^ 2)) * q11EdgeS003G019082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G019082F01AtanDown ^ 2)) * q11EdgeS003G019082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G019082F01AtanDown ^ 2)) * q11EdgeS003G019082F01AtanH6)) = q11EdgeS003G019082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082F01AtanDown ^ 2) 5 0 q11EdgeS003G019082F01AtanH6 q11EdgeS003G019082F01AtanH5 q11EdgeS003G019082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7c25b213af155fbe : q11EdgeS003G019082F01AtanH4 = N3.frac (3307905614506851628941503) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G019082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F01AtanH4_exact : hsum (-q11EdgeS003G019082F01AtanDown ^ 2) 4 2 = q11EdgeS003G019082F01AtanH4 := by
  have hBridge1 : q11EdgeS003G019082F01AtanDown = N3.frac (42999211147) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42999211147 : Int) * (42999211147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1848932159264289055609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G019082F01AtanDown * q11EdgeS003G019082F01AtanDown) = N3.frac (1848932159264289055609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F01AtanDown ^ 2) = (q11EdgeS003G019082F01AtanDown * q11EdgeS003G019082F01AtanDown) := pow_two q11EdgeS003G019082F01AtanDown
  have hBridge8 : (q11EdgeS003G019082F01AtanDown ^ 2) = N3.frac (1848932159264289055609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082F01AtanDown ^ 2)) = N3.frac (-1848932159264289055609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1848932159264289055609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082F01AtanH4 = N3.frac (3307905614506851628941503) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7c25b213af155fbe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1848932159264289055609 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1848932159264289055609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G019082F01AtanDown ^ 2)) * q11EdgeS003G019082F01AtanH5) = N3.frac (-1848932159264289055609) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1848932159264289055609 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3307905614506851628941503 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G019082F01AtanDown ^ 2)) * q11EdgeS003G019082F01AtanH5)) = N3.frac (3307905614506851628941503) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3307905614506851628941503 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3307905614506851628941503 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G019082F01AtanDown ^ 2)) * q11EdgeS003G019082F01AtanH5)) = q11EdgeS003G019082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082F01AtanDown ^ 2) 4 1 q11EdgeS003G019082F01AtanH5 q11EdgeS003G019082F01AtanH4 q11EdgeS003G019082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4dd320e82961529f : q11EdgeS003G019082F01AtanH3 = N3.frac (9000228729491653479310847469855626513279857327375) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G019082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F01AtanH3_exact : hsum (-q11EdgeS003G019082F01AtanDown ^ 2) 3 3 = q11EdgeS003G019082F01AtanH3 := by
  have hBridge1 : q11EdgeS003G019082F01AtanDown = N3.frac (42999211147) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42999211147 : Int) * (42999211147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1848932159264289055609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G019082F01AtanDown * q11EdgeS003G019082F01AtanDown) = N3.frac (1848932159264289055609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F01AtanDown ^ 2) = (q11EdgeS003G019082F01AtanDown * q11EdgeS003G019082F01AtanDown) := pow_two q11EdgeS003G019082F01AtanDown
  have hBridge8 : (q11EdgeS003G019082F01AtanDown ^ 2) = N3.frac (1848932159264289055609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082F01AtanDown ^ 2)) = N3.frac (-1848932159264289055609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1848932159264289055609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082F01AtanH3 = N3.frac (9000228729491653479310847469855626513279857327375) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4dd320e82961529f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082F01AtanH4 = N3.frac (3307905614506851628941503) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7c25b213af155fbe
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1848932159264289055609 : Int) * (3307905614506851628941503 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-6116093070472618153493204653767810120175040327 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082F01AtanDown ^ 2)) * q11EdgeS003G019082F01AtanH4) = N3.frac (-6116093070472618153493204653767810120175040327) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-6116093070472618153493204653767810120175040327 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9000228729491653479310847469855626513279857327375 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G019082F01AtanDown ^ 2)) * q11EdgeS003G019082F01AtanH4)) = N3.frac (9000228729491653479310847469855626513279857327375) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9000228729491653479310847469855626513279857327375 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9000228729491653479310847469855626513279857327375 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G019082F01AtanDown ^ 2)) * q11EdgeS003G019082F01AtanH4)) = q11EdgeS003G019082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082F01AtanDown ^ 2) 3 2 q11EdgeS003G019082F01AtanH4 q11EdgeS003G019082F01AtanH3 q11EdgeS003G019082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_19dc119ec2b809d3 : q11EdgeS003G019082F01AtanH2 = N3.frac (19048436811609985359813321219885640584967205273824885613196521160906666637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G019082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F01AtanH2_exact : hsum (-q11EdgeS003G019082F01AtanDown ^ 2) 2 4 = q11EdgeS003G019082F01AtanH2 := by
  have hBridge1 : q11EdgeS003G019082F01AtanDown = N3.frac (42999211147) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42999211147 : Int) * (42999211147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1848932159264289055609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G019082F01AtanDown * q11EdgeS003G019082F01AtanDown) = N3.frac (1848932159264289055609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F01AtanDown ^ 2) = (q11EdgeS003G019082F01AtanDown * q11EdgeS003G019082F01AtanDown) := pow_two q11EdgeS003G019082F01AtanDown
  have hBridge8 : (q11EdgeS003G019082F01AtanDown ^ 2) = N3.frac (1848932159264289055609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082F01AtanDown ^ 2)) = N3.frac (-1848932159264289055609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1848932159264289055609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082F01AtanH2 = N3.frac (19048436811609985359813321219885640584967205273824885613196521160906666637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_19dc119ec2b809d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082F01AtanH3 = N3.frac (9000228729491653479310847469855626513279857327375) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4dd320e82961529f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1848932159264289055609 : Int) * (9000228729491653479310847469855626513279857327375 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-16640812338691491791164406069254793845453759406285183542799197492996375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082F01AtanDown ^ 2)) * q11EdgeS003G019082F01AtanH3) = N3.frac (-16640812338691491791164406069254793845453759406285183542799197492996375) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-16640812338691491791164406069254793845453759406285183542799197492996375 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19048436811609985359813321219885640584967205273824885613196521160906666637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G019082F01AtanDown ^ 2)) * q11EdgeS003G019082F01AtanH3)) = N3.frac (19048436811609985359813321219885640584967205273824885613196521160906666637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19048436811609985359813321219885640584967205273824885613196521160906666637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19048436811609985359813321219885640584967205273824885613196521160906666637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G019082F01AtanDown ^ 2)) * q11EdgeS003G019082F01AtanH3)) = q11EdgeS003G019082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082F01AtanDown ^ 2) 2 3 q11EdgeS003G019082F01AtanH3 q11EdgeS003G019082F01AtanH2 q11EdgeS003G019082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ecd3c7dbd73cfe9a : q11EdgeS003G019082F01AtanH1 = N3.frac (9601753492316594115932618188464535904649568020653994272460713423014376894436392470010226060153947) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G019082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F01AtanH1_exact : hsum (-q11EdgeS003G019082F01AtanDown ^ 2) 1 5 = q11EdgeS003G019082F01AtanH1 := by
  have hBridge1 : q11EdgeS003G019082F01AtanDown = N3.frac (42999211147) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42999211147 : Int) * (42999211147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1848932159264289055609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G019082F01AtanDown * q11EdgeS003G019082F01AtanDown) = N3.frac (1848932159264289055609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F01AtanDown ^ 2) = (q11EdgeS003G019082F01AtanDown * q11EdgeS003G019082F01AtanDown) := pow_two q11EdgeS003G019082F01AtanDown
  have hBridge8 : (q11EdgeS003G019082F01AtanDown ^ 2) = N3.frac (1848932159264289055609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082F01AtanDown ^ 2)) = N3.frac (-1848932159264289055609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1848932159264289055609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082F01AtanH1 = N3.frac (9601753492316594115932618188464535904649568020653994272460713423014376894436392470010226060153947) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ecd3c7dbd73cfe9a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082F01AtanH2 = N3.frac (19048436811609985359813321219885640584967205273824885613196521160906666637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_19dc119ec2b809d3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1848932159264289055609 : Int) * (19048436811609985359813321219885640584967205273824885613196521160906666637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-35219267404699419873046149917623049905602773572310216948790706027278508987981886538684918016933 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082F01AtanDown ^ 2)) * q11EdgeS003G019082F01AtanH2) = N3.frac (-35219267404699419873046149917623049905602773572310216948790706027278508987981886538684918016933) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-35219267404699419873046149917623049905602773572310216948790706027278508987981886538684918016933 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9601753492316594115932618188464535904649568020653994272460713423014376894436392470010226060153947 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G019082F01AtanDown ^ 2)) * q11EdgeS003G019082F01AtanH2)) = N3.frac (9601753492316594115932618188464535904649568020653994272460713423014376894436392470010226060153947) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9601753492316594115932618188464535904649568020653994272460713423014376894436392470010226060153947 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9601753492316594115932618188464535904649568020653994272460713423014376894436392470010226060153947 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G019082F01AtanDown ^ 2)) * q11EdgeS003G019082F01AtanH2)) = q11EdgeS003G019082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082F01AtanDown ^ 2) 1 4 q11EdgeS003G019082F01AtanH2 q11EdgeS003G019082F01AtanH1 q11EdgeS003G019082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_71d793b3da22f4ad : q11EdgeS003G019082F01AtanH0 = N3.frac (8720035903295167361482027170265588196228058168107544000057790672660814670900628571574020150209580509906185562652655677437) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G019082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F01AtanH0_exact : hsum (-q11EdgeS003G019082F01AtanDown ^ 2) 0 6 = q11EdgeS003G019082F01AtanH0 := by
  have hBridge1 : q11EdgeS003G019082F01AtanDown = N3.frac (42999211147) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42999211147 : Int) * (42999211147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1848932159264289055609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G019082F01AtanDown * q11EdgeS003G019082F01AtanDown) = N3.frac (1848932159264289055609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F01AtanDown ^ 2) = (q11EdgeS003G019082F01AtanDown * q11EdgeS003G019082F01AtanDown) := pow_two q11EdgeS003G019082F01AtanDown
  have hBridge8 : (q11EdgeS003G019082F01AtanDown ^ 2) = N3.frac (1848932159264289055609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082F01AtanDown ^ 2)) = N3.frac (-1848932159264289055609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1848932159264289055609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082F01AtanH0 = N3.frac (8720035903295167361482027170265588196228058168107544000057790672660814670900628571574020150209580509906185562652655677437) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_71d793b3da22f4ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082F01AtanH1 = N3.frac (9601753492316594115932618188464535904649568020653994272460713423014376894436392470010226060153947) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ecd3c7dbd73cfe9a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1848932159264289055609 : Int) * (9601753492316594115932618188464535904649568020653994272460713423014376894436392470010226060153947 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-17752990817272348632972762342259601186424812510873453026422872664716589146592853613207534473698382599092260477783838723 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082F01AtanDown ^ 2)) * q11EdgeS003G019082F01AtanH1) = N3.frac (-17752990817272348632972762342259601186424812510873453026422872664716589146592853613207534473698382599092260477783838723) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-17752990817272348632972762342259601186424812510873453026422872664716589146592853613207534473698382599092260477783838723 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8720035903295167361482027170265588196228058168107544000057790672660814670900628571574020150209580509906185562652655677437 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G019082F01AtanDown ^ 2)) * q11EdgeS003G019082F01AtanH1)) = N3.frac (8720035903295167361482027170265588196228058168107544000057790672660814670900628571574020150209580509906185562652655677437) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8720035903295167361482027170265588196228058168107544000057790672660814670900628571574020150209580509906185562652655677437 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8720035903295167361482027170265588196228058168107544000057790672660814670900628571574020150209580509906185562652655677437 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G019082F01AtanDown ^ 2)) * q11EdgeS003G019082F01AtanH1)) = q11EdgeS003G019082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082F01AtanDown ^ 2) 0 5 q11EdgeS003G019082F01AtanH1 q11EdgeS003G019082F01AtanH0 q11EdgeS003G019082F01AtanH1_exact hBridge33
theorem q11EdgeS003G019082F01AtanP0_exact : (q11EdgeS003G019082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G019082F01AtanP0 := by
  have hBridge1 : q11EdgeS003G019082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G019082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9007a5472fe8757d : q11EdgeS003G019082F01AtanP1 = N3.frac (1848932159264289055609) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G019082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F01AtanP1_exact : (q11EdgeS003G019082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G019082F01AtanP1 := by
  have hBridge1 : q11EdgeS003G019082F01AtanP1 = N3.frac (1848932159264289055609) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9007a5472fe8757d
  have hBridge2 : q11EdgeS003G019082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G019082F01AtanDown = N3.frac (42999211147) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42999211147 : Int) * (42999211147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1848932159264289055609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G019082F01AtanDown * q11EdgeS003G019082F01AtanDown) = N3.frac (1848932159264289055609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F01AtanDown ^ 2) = (q11EdgeS003G019082F01AtanDown * q11EdgeS003G019082F01AtanDown) := pow_two q11EdgeS003G019082F01AtanDown
  have hBridge10 : (q11EdgeS003G019082F01AtanDown ^ 2) = N3.frac (1848932159264289055609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1848932159264289055609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1848932159264289055609 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082F01AtanP0 * (q11EdgeS003G019082F01AtanDown ^ 2)) = N3.frac (1848932159264289055609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1848932159264289055609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1848932159264289055609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082F01AtanP0 * (q11EdgeS003G019082F01AtanDown ^ 2)) = q11EdgeS003G019082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F01AtanDown ^ 2) 0 q11EdgeS003G019082F01AtanP0 q11EdgeS003G019082F01AtanP1 q11EdgeS003G019082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_05d672dbb6751c7f : q11EdgeS003G019082F01AtanP2 = N3.frac (3418550129561706349444287564576697094360881) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G019082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F01AtanP2_exact : (q11EdgeS003G019082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G019082F01AtanP2 := by
  have hBridge1 : q11EdgeS003G019082F01AtanP2 = N3.frac (3418550129561706349444287564576697094360881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_05d672dbb6751c7f
  have hBridge2 : q11EdgeS003G019082F01AtanP1 = N3.frac (1848932159264289055609) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9007a5472fe8757d
  have hBridge3 : q11EdgeS003G019082F01AtanDown = N3.frac (42999211147) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42999211147 : Int) * (42999211147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1848932159264289055609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G019082F01AtanDown * q11EdgeS003G019082F01AtanDown) = N3.frac (1848932159264289055609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F01AtanDown ^ 2) = (q11EdgeS003G019082F01AtanDown * q11EdgeS003G019082F01AtanDown) := pow_two q11EdgeS003G019082F01AtanDown
  have hBridge10 : (q11EdgeS003G019082F01AtanDown ^ 2) = N3.frac (1848932159264289055609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1848932159264289055609 : Int) * (1848932159264289055609 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3418550129561706349444287564576697094360881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082F01AtanP1 * (q11EdgeS003G019082F01AtanDown ^ 2)) = N3.frac (3418550129561706349444287564576697094360881) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3418550129561706349444287564576697094360881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3418550129561706349444287564576697094360881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082F01AtanP1 * (q11EdgeS003G019082F01AtanDown ^ 2)) = q11EdgeS003G019082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F01AtanDown ^ 2) 1 q11EdgeS003G019082F01AtanP1 q11EdgeS003G019082F01AtanP2 q11EdgeS003G019082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6c88336e2245e559 : q11EdgeS003G019082F01AtanP3 = N3.frac (6320667272603740829695923021174854182167488309389170598923231529) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G019082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F01AtanP3_exact : (q11EdgeS003G019082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G019082F01AtanP3 := by
  have hBridge1 : q11EdgeS003G019082F01AtanP3 = N3.frac (6320667272603740829695923021174854182167488309389170598923231529) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6c88336e2245e559
  have hBridge2 : q11EdgeS003G019082F01AtanP2 = N3.frac (3418550129561706349444287564576697094360881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_05d672dbb6751c7f
  have hBridge3 : q11EdgeS003G019082F01AtanDown = N3.frac (42999211147) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42999211147 : Int) * (42999211147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1848932159264289055609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G019082F01AtanDown * q11EdgeS003G019082F01AtanDown) = N3.frac (1848932159264289055609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F01AtanDown ^ 2) = (q11EdgeS003G019082F01AtanDown * q11EdgeS003G019082F01AtanDown) := pow_two q11EdgeS003G019082F01AtanDown
  have hBridge10 : (q11EdgeS003G019082F01AtanDown ^ 2) = N3.frac (1848932159264289055609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3418550129561706349444287564576697094360881 : Int) * (1848932159264289055609 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (6320667272603740829695923021174854182167488309389170598923231529 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082F01AtanP2 * (q11EdgeS003G019082F01AtanDown ^ 2)) = N3.frac (6320667272603740829695923021174854182167488309389170598923231529) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6320667272603740829695923021174854182167488309389170598923231529 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (6320667272603740829695923021174854182167488309389170598923231529 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082F01AtanP2 * (q11EdgeS003G019082F01AtanDown ^ 2)) = q11EdgeS003G019082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F01AtanDown ^ 2) 2 q11EdgeS003G019082F01AtanP2 q11EdgeS003G019082F01AtanP3 q11EdgeS003G019082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a11362cbee374754 : q11EdgeS003G019082F01AtanP4 = N3.frac (11686484988326359268021290687399555457448977780949508700638465451412050884089863096161) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G019082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F01AtanP4_exact : (q11EdgeS003G019082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G019082F01AtanP4 := by
  have hBridge1 : q11EdgeS003G019082F01AtanP4 = N3.frac (11686484988326359268021290687399555457448977780949508700638465451412050884089863096161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a11362cbee374754
  have hBridge2 : q11EdgeS003G019082F01AtanP3 = N3.frac (6320667272603740829695923021174854182167488309389170598923231529) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6c88336e2245e559
  have hBridge3 : q11EdgeS003G019082F01AtanDown = N3.frac (42999211147) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42999211147 : Int) * (42999211147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1848932159264289055609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G019082F01AtanDown * q11EdgeS003G019082F01AtanDown) = N3.frac (1848932159264289055609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F01AtanDown ^ 2) = (q11EdgeS003G019082F01AtanDown * q11EdgeS003G019082F01AtanDown) := pow_two q11EdgeS003G019082F01AtanDown
  have hBridge10 : (q11EdgeS003G019082F01AtanDown ^ 2) = N3.frac (1848932159264289055609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6320667272603740829695923021174854182167488309389170598923231529 : Int) * (1848932159264289055609 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (11686484988326359268021290687399555457448977780949508700638465451412050884089863096161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082F01AtanP3 * (q11EdgeS003G019082F01AtanDown ^ 2)) = N3.frac (11686484988326359268021290687399555457448977780949508700638465451412050884089863096161) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11686484988326359268021290687399555457448977780949508700638465451412050884089863096161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (11686484988326359268021290687399555457448977780949508700638465451412050884089863096161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082F01AtanP3 * (q11EdgeS003G019082F01AtanDown ^ 2)) = q11EdgeS003G019082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F01AtanDown ^ 2) 3 q11EdgeS003G019082F01AtanP3 q11EdgeS003G019082F01AtanP4 q11EdgeS003G019082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7ff3050bbe758242 : q11EdgeS003G019082F01AtanP5 = N3.frac (21607517923675955318985793529046845597459466068769616513890332731330461569230794128077345782773491443417049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G019082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F01AtanP5_exact : (q11EdgeS003G019082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G019082F01AtanP5 := by
  have hBridge1 : q11EdgeS003G019082F01AtanP5 = N3.frac (21607517923675955318985793529046845597459466068769616513890332731330461569230794128077345782773491443417049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7ff3050bbe758242
  have hBridge2 : q11EdgeS003G019082F01AtanP4 = N3.frac (11686484988326359268021290687399555457448977780949508700638465451412050884089863096161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a11362cbee374754
  have hBridge3 : q11EdgeS003G019082F01AtanDown = N3.frac (42999211147) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42999211147 : Int) * (42999211147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1848932159264289055609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G019082F01AtanDown * q11EdgeS003G019082F01AtanDown) = N3.frac (1848932159264289055609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F01AtanDown ^ 2) = (q11EdgeS003G019082F01AtanDown * q11EdgeS003G019082F01AtanDown) := pow_two q11EdgeS003G019082F01AtanDown
  have hBridge10 : (q11EdgeS003G019082F01AtanDown ^ 2) = N3.frac (1848932159264289055609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11686484988326359268021290687399555457448977780949508700638465451412050884089863096161 : Int) * (1848932159264289055609 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (21607517923675955318985793529046845597459466068769616513890332731330461569230794128077345782773491443417049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082F01AtanP4 * (q11EdgeS003G019082F01AtanDown ^ 2)) = N3.frac (21607517923675955318985793529046845597459466068769616513890332731330461569230794128077345782773491443417049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21607517923675955318985793529046845597459466068769616513890332731330461569230794128077345782773491443417049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (21607517923675955318985793529046845597459466068769616513890332731330461569230794128077345782773491443417049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082F01AtanP4 * (q11EdgeS003G019082F01AtanDown ^ 2)) = q11EdgeS003G019082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F01AtanDown ^ 2) 4 q11EdgeS003G019082F01AtanP4 q11EdgeS003G019082F01AtanP5 q11EdgeS003G019082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ef2ad8391fabbe00 : q11EdgeS003G019082F01AtanP6 = N3.frac (39950834770964011790422795692984449162129629646390451191601808183216364119822529370736644209803600850281655659319125140139677841) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G019082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F01AtanP6_exact : (q11EdgeS003G019082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G019082F01AtanP6 := by
  have hBridge1 : q11EdgeS003G019082F01AtanP6 = N3.frac (39950834770964011790422795692984449162129629646390451191601808183216364119822529370736644209803600850281655659319125140139677841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ef2ad8391fabbe00
  have hBridge2 : q11EdgeS003G019082F01AtanP5 = N3.frac (21607517923675955318985793529046845597459466068769616513890332731330461569230794128077345782773491443417049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7ff3050bbe758242
  have hBridge3 : q11EdgeS003G019082F01AtanDown = N3.frac (42999211147) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42999211147 : Int) * (42999211147 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1848932159264289055609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G019082F01AtanDown * q11EdgeS003G019082F01AtanDown) = N3.frac (1848932159264289055609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F01AtanDown ^ 2) = (q11EdgeS003G019082F01AtanDown * q11EdgeS003G019082F01AtanDown) := pow_two q11EdgeS003G019082F01AtanDown
  have hBridge10 : (q11EdgeS003G019082F01AtanDown ^ 2) = N3.frac (1848932159264289055609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21607517923675955318985793529046845597459466068769616513890332731330461569230794128077345782773491443417049 : Int) * (1848932159264289055609 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (39950834770964011790422795692984449162129629646390451191601808183216364119822529370736644209803600850281655659319125140139677841 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082F01AtanP5 * (q11EdgeS003G019082F01AtanDown ^ 2)) = N3.frac (39950834770964011790422795692984449162129629646390451191601808183216364119822529370736644209803600850281655659319125140139677841) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39950834770964011790422795692984449162129629646390451191601808183216364119822529370736644209803600850281655659319125140139677841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (39950834770964011790422795692984449162129629646390451191601808183216364119822529370736644209803600850281655659319125140139677841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082F01AtanP5 * (q11EdgeS003G019082F01AtanDown ^ 2)) = q11EdgeS003G019082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F01AtanDown ^ 2) 5 q11EdgeS003G019082F01AtanP5 q11EdgeS003G019082F01AtanP6 q11EdgeS003G019082F01AtanP5_exact hBridge19
def q11EdgeS003G019082F01AtanSeries : QI := ⟨((1473200221095977948718459157414088729403378618355734795761824324634653432273008131814578710593841682934413924090775897806577586050790630682585915089087484653 : Rat) / (45045 * 2 ^ 507)), ((1473200221113155278675017318285216820694574067625994347926669589479579060597127942761378922150006352042744208528562587831722698076996616303010420336472501523 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G019082F01AtanShifted : QI := ⟨((1473200221095977948718459157414088729403378618355734795761824324634653432273008131814578710593841682934413924090775897806577586050790630682585915089087484653 : Rat) / (45045 * 2 ^ 507)), ((1473200221113155278675017318285216820694574067625994347926669589479579060597127942761378922150006352042744208528562587831722698076996616303010420336472501523 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G019082F01AtanPositive : QI := ⟨((537364143205953231653030062205934394916059492763650353358644328854777734694658091975739225214116086156086008620237147770183004335622033420907638698504536189664091057913721 : Rat) / (859165191650390625 * 2 ^ 507)), ((537364143206280863222910091579638244442148811847859090590933993982758766771058385729160437096630195785071396446688100601276155314961300949356411657124512952230768102899847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS003G019082F01AtanValue : QI := ⟨((820642565531 : Rat) / 549755813888), ((205160641383 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_af169fc26fb82d96 : q11EdgeS003G019082F01AtanSeries.lo = N3.frac (1473200221095977948718459157414088729403378618355734795761824324634653432273008131814578710593841682934413924090775897806577586050790630682585915089087484653) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G019082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_44c49a1ae4a58163 : q11EdgeS003G019082F01AtanSeries.hi = N3.frac (1473200221113155278675017318285216820694574067625994347926669589479579060597127942761378922150006352042744208528562587831722698076996616303010420336472501523) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G019082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F01AtanSeries_exact : atser q11EdgeS003G019082F01AtanRatio = q11EdgeS003G019082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G019082F01AtanRatio q11EdgeS003G019082F01AtanDown q11EdgeS003G019082F01AtanUp q11EdgeS003G019082F01AtanH0 q11EdgeS003G019082F01AtanP6 q11EdgeS003G019082F01AtanSeries
    q11EdgeS003G019082F01AtanDown_exact q11EdgeS003G019082F01AtanUp_exact q11EdgeS003G019082F01AtanH0_exact q11EdgeS003G019082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082F01AtanDown = N3.frac (42999211147) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G019082F01AtanUp = N3.frac (85998422295) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G019082F01AtanH0 = N3.frac (8720035903295167361482027170265588196228058168107544000057790672660814670900628571574020150209580509906185562652655677437) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_71d793b3da22f4ad
  have hBridge7 : q11EdgeS003G019082F01AtanP6 = N3.frac (39950834770964011790422795692984449162129629646390451191601808183216364119822529370736644209803600850281655659319125140139677841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ef2ad8391fabbe00
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (42999211147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42999211147 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G019082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (42999211147 : Int) * (8720035903295167361482027170265588196228058168107544000057790672660814670900628571574020150209580509906185562652655677437 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (374954665015209774441068561139840946917761142136254305862077921336069530347091444604132294578494408647751998169864538894401886790239 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G019082F01AtanDown * q11EdgeS003G019082F01AtanH0) = N3.frac (374954665015209774441068561139840946917761142136254305862077921336069530347091444604132294578494408647751998169864538894401886790239) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (42999211147 : Int) * (39950834770964011790422795692984449162129629646390451191601808183216364119822529370736644209803600850281655659319125140139677841 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1717854379815590927714587304404680516109899181350053957192283903217112902373883748579914007307560000362169646115810560156181972557716093627 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G019082F01AtanDown * q11EdgeS003G019082F01AtanP6) = N3.frac (1717854379815590927714587304404680516109899181350053957192283903217112902373883748579914007307560000362169646115810560156181972557716093627) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1717854379815590927714587304404680516109899181350053957192283903217112902373883748579914007307560000362169646115810560156181972557716093627 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1717854379815590927714587304404680516109899181350053957192283903217112902373883748579914007307560000362169646115810560156181972557716093627 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G019082F01AtanDown * q11EdgeS003G019082F01AtanP6) / (13 : Rat)) = N3.frac (1717854379815590927714587304404680516109899181350053957192283903217112902373883748579914007307560000362169646115810560156181972557716093627) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((374954665015209774441068561139840946917761142136254305862077921336069530347091444604132294578494408647751998169864538894401886790239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1717854379815590927714587304404680516109899181350053957192283903217112902373883748579914007307560000362169646115810560156181972557716093627 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1473200221095977948718459157414088729403378618355734795761824324634653432273008131814578710593841682934413924090775897806577586050790630682585915089087484653 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G019082F01AtanDown * q11EdgeS003G019082F01AtanH0) - ((q11EdgeS003G019082F01AtanDown * q11EdgeS003G019082F01AtanP6) / (13 : Rat))) = N3.frac (1473200221095977948718459157414088729403378618355734795761824324634653432273008131814578710593841682934413924090775897806577586050790630682585915089087484653) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((374954665015209774441068561139840946917761142136254305862077921336069530347091444604132294578494408647751998169864538894401886790239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1717854379815590927714587304404680516109899181350053957192283903217112902373883748579914007307560000362169646115810560156181972557716093627 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1473200221095989853449311279459217791493398142791711437363151080508576774800457426406992161608219341738484565481578407642225168617972513023655740061616319763 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G019082F01AtanDown * q11EdgeS003G019082F01AtanH0) + ((q11EdgeS003G019082F01AtanDown * q11EdgeS003G019082F01AtanP6) / (13 : Rat))) = N3.frac (1473200221095989853449311279459217791493398142791711437363151080508576774800457426406992161608219341738484565481578407642225168617972513023655740061616319763) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((85998422295 : Int) * 549755813888 - (42999211147 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G019082F01AtanUp - q11EdgeS003G019082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1473200221095989853449311279459217791493398142791711437363151080508576774800457426406992161608219341738484565481578407642225168617972513023655740061616319763 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1473200221113155278675017318285216820694574067625994347926669589479579060597127942761378922150006352042744208528562587831722698076996616303010420336472501523 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G019082F01AtanDown * q11EdgeS003G019082F01AtanH0) + ((q11EdgeS003G019082F01AtanDown * q11EdgeS003G019082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G019082F01AtanUp - q11EdgeS003G019082F01AtanDown)) = N3.frac (1473200221113155278675017318285216820694574067625994347926669589479579060597127942761378922150006352042744208528562587831722698076996616303010420336472501523) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G019082F01AtanSeries.lo = N3.frac (1473200221095977948718459157414088729403378618355734795761824324634653432273008131814578710593841682934413924090775897806577586050790630682585915089087484653) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_af169fc26fb82d96
  have hBridge52 : q11EdgeS003G019082F01AtanSeries.hi = N3.frac (1473200221113155278675017318285216820694574067625994347926669589479579060597127942761378922150006352042744208528562587831722698076996616303010420336472501523) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_44c49a1ae4a58163
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1473200221095977948718459157414088729403378618355734795761824324634653432273008131814578710593841682934413924090775897806577586050790630682585915089087484653 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1473200221095977948718459157414088729403378618355734795761824324634653432273008131814578710593841682934413924090775897806577586050790630682585915089087484653 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G019082F01AtanDown * q11EdgeS003G019082F01AtanH0) - ((q11EdgeS003G019082F01AtanDown * q11EdgeS003G019082F01AtanP6) / (13 : Rat))) = q11EdgeS003G019082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1473200221113155278675017318285216820694574067625994347926669589479579060597127942761378922150006352042744208528562587831722698076996616303010420336472501523 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1473200221113155278675017318285216820694574067625994347926669589479579060597127942761378922150006352042744208528562587831722698076996616303010420336472501523 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G019082F01AtanDown * q11EdgeS003G019082F01AtanH0) + ((q11EdgeS003G019082F01AtanDown * q11EdgeS003G019082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G019082F01AtanUp - q11EdgeS003G019082F01AtanDown)) = q11EdgeS003G019082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d60406457676ec8a : q11EdgeS003G019082F01AtanShifted.lo = N3.frac (1473200221095977948718459157414088729403378618355734795761824324634653432273008131814578710593841682934413924090775897806577586050790630682585915089087484653) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G019082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0b61ee2426c6824d : q11EdgeS003G019082F01AtanShifted.hi = N3.frac (1473200221113155278675017318285216820694574067625994347926669589479579060597127942761378922150006352042744208528562587831722698076996616303010420336472501523) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G019082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F01AtanShifted_exact : atanS q11EdgeS003G019082F01AtanReduced = q11EdgeS003G019082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G019082F01AtanReduced q11EdgeS003G019082F01AtanRatio q11EdgeS003G019082F01AtanIndex q11EdgeS003G019082F01AtanSeries q11EdgeS003G019082F01AtanShifted
    q11EdgeS003G019082F01AtanIndex_exact q11EdgeS003G019082F01AtanRatio_exact q11EdgeS003G019082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082F01AtanSeries.lo = N3.frac (1473200221095977948718459157414088729403378618355734795761824324634653432273008131814578710593841682934413924090775897806577586050790630682585915089087484653) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_af169fc26fb82d96
  have hBridge5 : q11EdgeS003G019082F01AtanSeries.hi = N3.frac (1473200221113155278675017318285216820694574067625994347926669589479579060597127942761378922150006352042744208528562587831722698076996616303010420336472501523) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_44c49a1ae4a58163
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1473200221095977948718459157414088729403378618355734795761824324634653432273008131814578710593841682934413924090775897806577586050790630682585915089087484653 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1473200221095977948718459157414088729403378618355734795761824324634653432273008131814578710593841682934413924090775897806577586050790630682585915089087484653 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G019082F01AtanSeries.lo) = N3.frac (1473200221095977948718459157414088729403378618355734795761824324634653432273008131814578710593841682934413924090775897806577586050790630682585915089087484653) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1473200221113155278675017318285216820694574067625994347926669589479579060597127942761378922150006352042744208528562587831722698076996616303010420336472501523 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1473200221113155278675017318285216820694574067625994347926669589479579060597127942761378922150006352042744208528562587831722698076996616303010420336472501523 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G019082F01AtanSeries.hi) = N3.frac (1473200221113155278675017318285216820694574067625994347926669589479579060597127942761378922150006352042744208528562587831722698076996616303010420336472501523) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G019082F01AtanShifted.lo = N3.frac (1473200221095977948718459157414088729403378618355734795761824324634653432273008131814578710593841682934413924090775897806577586050790630682585915089087484653) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d60406457676ec8a
  have hBridge17 : q11EdgeS003G019082F01AtanShifted.hi = N3.frac (1473200221113155278675017318285216820694574067625994347926669589479579060597127942761378922150006352042744208528562587831722698076996616303010420336472501523) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0b61ee2426c6824d
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1473200221095977948718459157414088729403378618355734795761824324634653432273008131814578710593841682934413924090775897806577586050790630682585915089087484653 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1473200221095977948718459157414088729403378618355734795761824324634653432273008131814578710593841682934413924090775897806577586050790630682585915089087484653 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G019082F01AtanSeries.lo) = q11EdgeS003G019082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1473200221113155278675017318285216820694574067625994347926669589479579060597127942761378922150006352042744208528562587831722698076996616303010420336472501523 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1473200221113155278675017318285216820694574067625994347926669589479579060597127942761378922150006352042744208528562587831722698076996616303010420336472501523 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G019082F01AtanSeries.hi) = q11EdgeS003G019082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G019082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_772b55353c1ce508 : q11EdgeS003G019082F01AtanPositive.lo = N3.frac (537364143205953231653030062205934394916059492763650353358644328854777734694658091975739225214116086156086008620237147770183004335622033420907638698504536189664091057913721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G019082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5a7387b07068ab69 : q11EdgeS003G019082F01AtanPositive.hi = N3.frac (537364143206280863222910091579638244442148811847859090590933993982758766771058385729160437096630195785071396446688100601276155314961300949356411657124512952230768102899847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G019082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F01AtanPositive_exact : atanP q11EdgeS003G019082F01AtanMagnitude = q11EdgeS003G019082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G019082F01AtanMagnitude q11EdgeS003G019082F01AtanReduced q11EdgeS003G019082F01AtanShifted q11EdgeS003G019082F01AtanPositive
    q11EdgeS003G019082F01AtanReduced_exact q11EdgeS003G019082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082F01AtanMagnitude = N3.frac (4913411372027880412181) (384303008175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (384303008175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384303008174999999999 rfl
  have hInt7 : (1 : Int) * 384303008175000000000 < (4913411372027880412181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4529108363852880412180 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G019082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G019082F01AtanShifted.lo = N3.frac (1473200221095977948718459157414088729403378618355734795761824324634653432273008131814578710593841682934413924090775897806577586050790630682585915089087484653) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d60406457676ec8a
  have hBridge24 : q11EdgeS003G019082F01AtanShifted.hi = N3.frac (1473200221113155278675017318285216820694574067625994347926669589479579060597127942761378922150006352042744208528562587831722698076996616303010420336472501523) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0b61ee2426c6824d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1473200221113155278675017318285216820694574067625994347926669589479579060597127942761378922150006352042744208528562587831722698076996616303010420336472501523 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (537364143205953231653030062205934394916059492763650353358644328854777734694658091975739225214116086156086008620237147770183004335622033420907638698504536189664091057913721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G019082F01AtanShifted.hi) = N3.frac (537364143205953231653030062205934394916059492763650353358644328854777734694658091975739225214116086156086008620237147770183004335622033420907638698504536189664091057913721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1473200221095977948718459157414088729403378618355734795761824324634653432273008131814578710593841682934413924090775897806577586050790630682585915089087484653 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (537364143206280863222910091579638244442148811847859090590933993982758766771058385729160437096630195785071396446688100601276155314961300949356411657124512952230768102899847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G019082F01AtanShifted.lo) = N3.frac (537364143206280863222910091579638244442148811847859090590933993982758766771058385729160437096630195785071396446688100601276155314961300949356411657124512952230768102899847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G019082F01AtanPositive.lo = N3.frac (537364143205953231653030062205934394916059492763650353358644328854777734694658091975739225214116086156086008620237147770183004335622033420907638698504536189664091057913721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_772b55353c1ce508
  have hBridge46 : q11EdgeS003G019082F01AtanPositive.hi = N3.frac (537364143206280863222910091579638244442148811847859090590933993982758766771058385729160437096630195785071396446688100601276155314961300949356411657124512952230768102899847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5a7387b07068ab69
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (537364143205953231653030062205934394916059492763650353358644328854777734694658091975739225214116086156086008620237147770183004335622033420907638698504536189664091057913721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (537364143205953231653030062205934394916059492763650353358644328854777734694658091975739225214116086156086008620237147770183004335622033420907638698504536189664091057913721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G019082F01AtanShifted.hi) = q11EdgeS003G019082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (537364143206280863222910091579638244442148811847859090590933993982758766771058385729160437096630195785071396446688100601276155314961300949356411657124512952230768102899847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (537364143206280863222910091579638244442148811847859090590933993982758766771058385729160437096630195785071396446688100601276155314961300949356411657124512952230768102899847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G019082F01AtanShifted.lo) = q11EdgeS003G019082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G019082F01AtanValue_exact : atanI q11EdgeS003G019082F01AtanArgument = q11EdgeS003G019082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G019082F01AtanArgument q11EdgeS003G019082F01AtanMagnitude q11EdgeS003G019082F01AtanPositive q11EdgeS003G019082F01AtanValue
    q11EdgeS003G019082F01AtanMagnitude_exact q11EdgeS003G019082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082F01AtanArgument = N3.frac (4913411372027880412181) (384303008175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (384303008175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384303008174999999999 rfl
  have hInt7 : (0 : Int) * 384303008175000000000 ≤ (4913411372027880412181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4913411372027880412181 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G019082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G019082F01AtanPositive.lo = N3.frac (537364143205953231653030062205934394916059492763650353358644328854777734694658091975739225214116086156086008620237147770183004335622033420907638698504536189664091057913721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_772b55353c1ce508
  have hBridge10 : q11EdgeS003G019082F01AtanPositive.hi = N3.frac (537364143206280863222910091579638244442148811847859090590933993982758766771058385729160437096630195785071396446688100601276155314961300949356411657124512952230768102899847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5a7387b07068ab69
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1641285131062 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (537364143205953231653030062205934394916059492763650353358644328854777734694658091975739225214116086156086008620237147770183004335622033420907638698504536189664091057913721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 175823664986566580674499665356651268419278577816198444407510874317682546848738437809658346622102747765543826804742831237550353786296223843710095550803025742201263275114496 rfl
  have hInt13 : (537364143205953231653030062205934394916059492763650353358644328854777734694658091975739225214116086156086008620237147770183004335622033420907638698504536189664091057913721 : Int) * 1099511627776 < ((1641285131062 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 184161393442832126685715495516393662761382166724841236848042982312909120287610598627638775713884441587145847722908397762962808618756040634041817352672174257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS003G019082F01AtanPositive.lo) = N3.frac (1641285131062) 1099511627776 := root129_rdn_cert (1641285131062 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1641285131064 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (537364143206280863222910091579638244442148811847859090590933993982758766771058385729160437096630195785071396446688100601276155314961300949356411657124512952230768102899847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 176073327266765263030097907071439743084428124511425495560324960462447059101110847282043173739154758792595888618517621015283776541494703328060323448309567210190240871350271 rfl
  have hInt17 : (537364143206280863222910091579638244442148811847859090590933993982758766771058385729160437096630195785071396446688100601276155314961300949356411657124512952230768102899847 : Int) * 1099511627776 ≤ (1641285131064 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 183911731162633444330117253801605188096232620029614185695228896168144608035238189155253948596832430560093785909133607985229385863557561149691589455165632789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS003G019082F01AtanPositive.hi) = N3.frac (1641285131064) 1099511627776 := root129_rup_cert (1641285131064 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G019082F01AtanValue.lo = N3.frac (820642565531) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G019082F01AtanValue.hi = N3.frac (205160641383) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1641285131062 : Int) * 549755813888 = (820642565531 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G019082F01AtanPositive.lo) = q11EdgeS003G019082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1641285131064 : Int) * 137438953472 = (205160641383 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G019082F01AtanPositive.hi) = q11EdgeS003G019082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G019082F01 : EV := ⟨⟨((499642640089 : Rat) / 274877906944), ((1998570560361 : Rat) / 1099511627776)⟩, ⟨((2977501016499 : Rat) / 2199023255552), ((2977501016501 : Rat) / 2199023255552)⟩, ⟨((820642565531 : Rat) / 549755813888), ((205160641383 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS003G019082F01AtU_exact : edge q11EdgeS003G019082F01U q11EdgeS003G019082Y = q11EdgeS003G019082F01 := by
  refine q11Edge082_exact q11EdgeS003G019082F01U q11EdgeS003G019082Y q11EdgeS003G019082F01LogArgument q11EdgeS003G019082F01AtanArgument q11EdgeS003G019082F01LogValue q11EdgeS003G019082F01AtanValue q11EdgeS003G019082F01
    q11EdgeS003G019082F01LogArgument_exact q11EdgeS003G019082F01AtanArgument_exact q11EdgeS003G019082F01LogValue_exact q11EdgeS003G019082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082F01U = N3.frac (4913411372027880412181) (1272530280062142845000) := rfl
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
  have hInt18 : (0 : Int) * 1272530280062142845000 ≤ (4913411372027880412181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4913411372027880412181 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G019082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (254506056012428569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254506056012428568 rfl
  have hInt22 : (0 : Int) * 254506056012428569 ≤ (76860601635000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76860601635000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G019082F01LogValue.lo = N3.frac (2977501016499) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G019082F01LogValue.hi = N3.frac (2977501016501) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2977501016499 : Int) * (2199023255552 : Int) = (2977501016499 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F01LogValue.lo) = N3.frac (2977501016499) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2977501016501 : Int) * (2199023255552 : Int) = (2977501016501 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F01LogValue.hi) = N3.frac (2977501016501) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G019082F01AtanValue.lo = N3.frac (820642565531) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G019082F01AtanValue.hi = N3.frac (205160641383) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2977501016499 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (778477760947 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F01LogValue.lo) - (1 : Rat)) = N3.frac (778477760947) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2798323679250751675881163325440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4913411372027880412181 : Int) * (778477760947 : Int) * (2798323679250751675881163325440000 : Int) = (3824981483507791570132944344895407 : Int) * 1272530280062142845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F01LogValue.lo) - (1 : Rat))) = N3.frac (3824981483507791570132944344895407) (2798323679250751675881163325440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2186190374414649746782158848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (76860601635000000 : Int) * (820642565531 : Int) * (2186190374414649746782158848 : Int) = (985548145531290206924765625 : Int) * 254506056012428569 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G019082Y * q11EdgeS003G019082F01AtanValue.lo) = N3.frac (985548145531290206924765625) (2186190374414649746782158848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2798323679250751675881163325440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2186190374414649746782158848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2798323679250751675881163325440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3824981483507791570132944344895407 : Int) * 2186190374414649746782158848 + (985548145531290206924765625 : Int) * 2798323679250751675881163325440000) * (2798323679250751675881163325440000 : Int) = (5086483109787843034996644344895407 : Int) * 2798323679250751675881163325440000 * 2186190374414649746782158848 := rfl
  have hBridge57 : ((q11EdgeS003G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082F01AtanValue.lo)) = N3.frac (5086483109787843034996644344895407) (2798323679250751675881163325440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2977501016501 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (778477760949 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F01LogValue.hi) - (1 : Rat)) = N3.frac (778477760949) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2798323679250751675881163325440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4913411372027880412181 : Int) * (778477760949 : Int) * (2798323679250751675881163325440000 : Int) = (3824981483517618392877000105719769 : Int) * 1272530280062142845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F01LogValue.hi) - (1 : Rat))) = N3.frac (3824981483517618392877000105719769) (2798323679250751675881163325440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (546547593603662436695539712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (76860601635000000 : Int) * (205160641383 : Int) * (546547593603662436695539712 : Int) = (246387036383122788456328125 : Int) * 254506056012428569 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS003G019082Y * q11EdgeS003G019082F01AtanValue.hi) = N3.frac (246387036383122788456328125) (546547593603662436695539712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2798323679250751675881163325440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (546547593603662436695539712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2798323679250751675881163325440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3824981483517618392877000105719769 : Int) * 546547593603662436695539712 + (246387036383122788456328125 : Int) * 2798323679250751675881163325440000) * (2798323679250751675881163325440000 : Int) = (5086483109799207069773400105719769 : Int) * 2798323679250751675881163325440000 * 546547593603662436695539712 := rfl
  have hBridge77 : ((q11EdgeS003G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082F01AtanValue.hi)) = N3.frac (5086483109799207069773400105719769) (2798323679250751675881163325440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2798323679250751675881163325440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1998570560356 : Int) * 2798323679250751675881163325440000 ≤ (5086483109787843034996644344895407 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 323426325121880963916916779384832 rfl
  have hInt80 : (5086483109787843034996644344895407 : Int) * 1099511627776 < ((1998570560356 : Int)+1) * 2798323679250751675881163325440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2474897354128870711964246546055167 rfl
  have hBridge81 : (rdn ((q11EdgeS003G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082F01AtanValue.lo))) = N3.frac (1998570560356) 1099511627776 := root129_rdn_cert (1998570560356 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2798323679250751675881163325440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1998570560361 : Int)-1) * 2798323679250751675881163325440000 < (5086483109799207069773400105719769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1625019983612673612771857734303743 rfl
  have hInt84 : (5086483109799207069773400105719769 : Int) * 1099511627776 ≤ (1998570560361 : Int) * 2798323679250751675881163325440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1173303695638078063109305591136256 rfl
  have hBridge85 : (rup ((q11EdgeS003G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082F01AtanValue.hi))) = N3.frac (1998570560361) 1099511627776 := root129_rup_cert (1998570560361 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G019082F01.g.lo = N3.frac (499642640089) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1998570560356 : Int) * 274877906944 = (499642640089 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082F01AtanValue.lo))) = q11EdgeS003G019082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G019082F01.g.hi = N3.frac (1998570560361) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1998570560361 : Int) * 1099511627776 = (1998570560361 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082F01AtanValue.hi))) = q11EdgeS003G019082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G019082F01.l.lo = N3.frac (2977501016499) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2977501016499 : Int) * 2199023255552 = (2977501016499 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F01LogValue.lo) = q11EdgeS003G019082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G019082F01.l.hi = N3.frac (2977501016501) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2977501016501 : Int) * 2199023255552 = (2977501016501 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F01LogValue.hi) = q11EdgeS003G019082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G019082F01.a.lo = N3.frac (820642565531) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (820642565531 : Int) * 549755813888 = (820642565531 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G019082F01AtanValue.lo = q11EdgeS003G019082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G019082F01.a.hi = N3.frac (205160641383) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (205160641383 : Int) * 137438953472 = (205160641383 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS003G019082F01AtanValue.hi = q11EdgeS003G019082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G019082F01_exact : edge (q11EdgeS003G019082X + frequencyEdge 1) q11EdgeS003G019082Y = q11EdgeS003G019082F01 := by
  rw [q11EdgeS003G019082F01U_exact]
  exact q11EdgeS003G019082F01AtU_exact

end Li2Lean.P0.Q11Data
end
