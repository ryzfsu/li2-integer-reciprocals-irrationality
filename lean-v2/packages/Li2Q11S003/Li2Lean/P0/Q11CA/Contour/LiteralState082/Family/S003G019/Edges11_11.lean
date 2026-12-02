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
def q11EdgeS003G019082F02U : Rat := ((6185941652090023257181 : Rat) / 1272530280062142845000)
def q11EdgeS003G019082F02LogArgument : Rat := ((38413562925154600453328041192857476468066761 : Rat) / 1619333313675035703899554933184694025000000)
def q11EdgeS003G019082F02AtanArgument : Rat := ((6185941652090023257181 : Rat) / 384303008175000000000)
theorem q11EdgeS003G019082F02U_exact : q11EdgeS003G019082X + frequencyEdge 2 = q11EdgeS003G019082F02U := by
  have hBridge1 : q11EdgeS003G019082X = N3.frac (3004615951934666144681) (1272530280062142845000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3004615951934666144681 : Int) * 2 + (5 : Int) * 1272530280062142845000) * (1272530280062142845000 : Int) = (6185941652090023257181 : Int) * 1272530280062142845000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G019082X + frequencyEdge 2) = N3.frac (6185941652090023257181) (1272530280062142845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G019082F02U = N3.frac (6185941652090023257181) (1272530280062142845000) := rfl
  have hInt9 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6185941652090023257181 : Int) * 1272530280062142845000 = (6185941652090023257181 : Int) * 1272530280062142845000 := rfl
  have hBridge12 : (q11EdgeS003G019082X + frequencyEdge 2) = q11EdgeS003G019082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G019082F02LogArgument_exact : q11EdgeS003G019082F02U ^ 2 + q11EdgeS003G019082Y ^ 2 = q11EdgeS003G019082F02LogArgument := by
  have hBridge1 : q11EdgeS003G019082F02U = N3.frac (6185941652090023257181) (1272530280062142845000) := rfl
  have hInt2 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6185941652090023257181 : Int) * (6185941652090023257181 : Int) * (1619333313675035703899554933184694025000000 : Int) = (38265874123062246336497416192857476468066761 : Int) * 1272530280062142845000 * 1272530280062142845000 := rfl
  have hBridge6 : (q11EdgeS003G019082F02U * q11EdgeS003G019082F02U) = N3.frac (38265874123062246336497416192857476468066761) (1619333313675035703899554933184694025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F02U ^ 2) = (q11EdgeS003G019082F02U * q11EdgeS003G019082F02U) := pow_two q11EdgeS003G019082F02U
  have hBridge8 : (q11EdgeS003G019082F02U ^ 2) = N3.frac (38265874123062246336497416192857476468066761) (1619333313675035703899554933184694025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((38265874123062246336497416192857476468066761 : Int) * 64773332547001428155982197327387761 + (5907552083694164673225000000000000 : Int) * 1619333313675035703899554933184694025000000) * (1619333313675035703899554933184694025000000 : Int) = (38413562925154600453328041192857476468066761 : Int) * 1619333313675035703899554933184694025000000 * 64773332547001428155982197327387761 := rfl
  have hBridge21 : ((q11EdgeS003G019082F02U ^ 2) + (q11EdgeS003G019082Y ^ 2)) = N3.frac (38413562925154600453328041192857476468066761) (1619333313675035703899554933184694025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G019082F02LogArgument = N3.frac (38413562925154600453328041192857476468066761) (1619333313675035703899554933184694025000000) := rfl
  have hInt23 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38413562925154600453328041192857476468066761 : Int) * 1619333313675035703899554933184694025000000 = (38413562925154600453328041192857476468066761 : Int) * 1619333313675035703899554933184694025000000 := rfl
  have hBridge26 : ((q11EdgeS003G019082F02U ^ 2) + (q11EdgeS003G019082Y ^ 2)) = q11EdgeS003G019082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G019082F02AtanArgument_exact : q11EdgeS003G019082F02U / q11EdgeS003G019082Y = q11EdgeS003G019082F02AtanArgument := by
  have hBridge1 : q11EdgeS003G019082F02U = N3.frac (6185941652090023257181) (1272530280062142845000) := rfl
  have hBridge2 : q11EdgeS003G019082Y = N3.frac (76860601635000000) (254506056012428569) := rfl
  have hInt3 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (76860601635000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6185941652090023257181 : Int) * 254506056012428569 * (384303008175000000000 : Int) = (6185941652090023257181 : Int) * 1272530280062142845000 * (76860601635000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G019082F02U / q11EdgeS003G019082Y) = N3.frac (6185941652090023257181) (384303008175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G019082F02AtanArgument = N3.frac (6185941652090023257181) (384303008175000000000) := rfl
  have hInt10 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6185941652090023257181 : Int) * 384303008175000000000 = (6185941652090023257181 : Int) * 384303008175000000000 := rfl
  have hBridge13 : (q11EdgeS003G019082F02U / q11EdgeS003G019082Y) = q11EdgeS003G019082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G019082F02LogK : Int := 5
def q11EdgeS003G019082F02LogDown : Rat := ((407538077783 : Rat) / 549755813888)
def q11EdgeS003G019082F02LogUp : Rat := ((815076155567 : Rat) / 1099511627776)
def q11EdgeS003G019082F02LogY : Rat := ((-142217736105 : Rat) / 957293891671)
theorem q11EdgeS003G019082F02LogK_exact : logRed q11EdgeS003G019082F02LogArgument = q11EdgeS003G019082F02LogK := by
  have hBridge1 : q11EdgeS003G019082F02LogArgument = N3.frac (38413562925154600453328041192857476468066761) (1619333313675035703899554933184694025000000) := rfl
  have hInt2 : (1619333313675035703899554933184694025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (753345007777321361453632618110688479214841 : Int) * 38413562925154600453328041192857476468066761 + (-17870728414108674766480858750982863878965218 : Int) * 1619333313675035703899554933184694025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G019082F02LogArgument.num = (38413562925154600453328041192857476468066761 : Int) ∧ q11EdgeS003G019082F02LogArgument.den = (1619333313675035703899554933184694025000000 : Nat) := N3.canonical hInt2 (753345007777321361453632618110688479214841) (-17870728414108674766480858750982863878965218) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 38413562925154600453328041192857476468066761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (38413562925154600453328041192857476468066761 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 38413562925154600453328041192857476468066761 = 144 := N3.log2 hInt5 hInt6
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
  have hInt21 : (38413562925154600453328041192857476468066761 : Int) * 1 * (25909333018800571262392878930955104400000000 : Int) = (38413562925154600453328041192857476468066761 : Int) * 1619333313675035703899554933184694025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G019082F02LogArgument / pow2z (4 : Int)) = N3.frac (38413562925154600453328041192857476468066761) (25909333018800571262392878930955104400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25909333018800571262392878930955104400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25909333018800571262392878930955104399999999 rfl
  have hInt41 : (4 : Int) * 25909333018800571262392878930955104400000000 < (38413562925154600453328041192857476468066761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11603356700261516310412607854752011804200282 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G019082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G019082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G019082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 38413562925154600453328041192857476468066761 : Int) - (Nat.log2 1619333313675035703899554933184694025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G019082F02LogArgument (4) he hBridge42
theorem q11EdgeS003G019082F02LogDown_exact : rdn (q11EdgeS003G019082F02LogArgument / pow2z q11EdgeS003G019082F02LogK) = q11EdgeS003G019082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G019082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G019082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G019082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082F02LogArgument = N3.frac (38413562925154600453328041192857476468066761) (1619333313675035703899554933184694025000000) := rfl
  have hInt10 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (51818666037601142524785757861910208800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38413562925154600453328041192857476468066761 : Int) * 1 * (51818666037601142524785757861910208800000000 : Int) = (38413562925154600453328041192857476468066761 : Int) * 1619333313675035703899554933184694025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082F02LogArgument / pow2z q11EdgeS003G019082F02LogK) = N3.frac (38413562925154600453328041192857476468066761) (51818666037601142524785757861910208800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (51818666037601142524785757861910208800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (815076155566 : Int) * 51818666037601142524785757861910208800000000 ≤ (38413562925154600453328041192857476468066761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26149150902007702588771802383357490149953536 rfl
  have hInt18 : (38413562925154600453328041192857476468066761 : Int) * 1099511627776 < ((815076155566 : Int)+1) * 51818666037601142524785757861910208800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25669515135593439936013955478552718650046463 rfl
  have hBridge19 : (rdn (q11EdgeS003G019082F02LogArgument / pow2z q11EdgeS003G019082F02LogK)) = N3.frac (815076155566) 1099511627776 := root129_rdn_cert (815076155566 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G019082F02LogDown = N3.frac (407538077783) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (815076155566 : Int) * 549755813888 = (407538077783 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G019082F02LogArgument / pow2z q11EdgeS003G019082F02LogK)) = q11EdgeS003G019082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G019082F02LogUp_exact : rup (q11EdgeS003G019082F02LogArgument / pow2z q11EdgeS003G019082F02LogK) = q11EdgeS003G019082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G019082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G019082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G019082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082F02LogArgument = N3.frac (38413562925154600453328041192857476468066761) (1619333313675035703899554933184694025000000) := rfl
  have hInt10 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (51818666037601142524785757861910208800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38413562925154600453328041192857476468066761 : Int) * 1 * (51818666037601142524785757861910208800000000 : Int) = (38413562925154600453328041192857476468066761 : Int) * 1619333313675035703899554933184694025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082F02LogArgument / pow2z q11EdgeS003G019082F02LogK) = N3.frac (38413562925154600453328041192857476468066761) (51818666037601142524785757861910208800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (51818666037601142524785757861910208800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((815076155567 : Int)-1) * 51818666037601142524785757861910208800000000 < (38413562925154600453328041192857476468066761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26149150902007702588771802383357490149953535 rfl
  have hInt18 : (38413562925154600453328041192857476468066761 : Int) * 1099511627776 ≤ (815076155567 : Int) * 51818666037601142524785757861910208800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25669515135593439936013955478552718650046464 rfl
  have hBridge19 : (rup (q11EdgeS003G019082F02LogArgument / pow2z q11EdgeS003G019082F02LogK)) = N3.frac (815076155567) 1099511627776 := root129_rup_cert (815076155567 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G019082F02LogUp = N3.frac (815076155567) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (815076155567 : Int) * 1099511627776 = (815076155567 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G019082F02LogArgument / pow2z q11EdgeS003G019082F02LogK)) = q11EdgeS003G019082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G019082F02LogY_exact : logCoordinate q11EdgeS003G019082F02LogDown = q11EdgeS003G019082F02LogY := by
  have hBridge1 : q11EdgeS003G019082F02LogDown = N3.frac (407538077783) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((407538077783 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-142217736105 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G019082F02LogDown - (1 : Rat)) = N3.frac (-142217736105) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((407538077783 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (957293891671 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G019082F02LogDown + (1 : Rat)) = N3.frac (957293891671) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (957293891671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (957293891671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-142217736105 : Int) * 549755813888 * (957293891671 : Int) = (-142217736105 : Int) * 549755813888 * (957293891671 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G019082F02LogDown - (1 : Rat)) / (q11EdgeS003G019082F02LogDown + (1 : Rat))) = N3.frac (-142217736105) (957293891671) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G019082F02LogDown = ((q11EdgeS003G019082F02LogDown - (1 : Rat)) / (q11EdgeS003G019082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G019082F02LogDown = N3.frac (-142217736105) (957293891671) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G019082F02LogY = N3.frac (-142217736105) (957293891671) := rfl
  have hInt23 : (957293891671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (957293891671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-142217736105 : Int) * 957293891671 = (-142217736105 : Int) * 957293891671 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G019082F02LogDown = q11EdgeS003G019082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G019082F02LogH0 : Rat := ((50138304963389375078770636724430662263114453991658524207767582976446484788816281521027360695108967588929355318535988527452 : Rat) / 49767245336327827961955281768466922936053625841239447323916108900271457215853484227714071138949250521177804217004855744477)
def q11EdgeS003G019082F02LogH1 : Rat := ((55037340059481754481808699660235591982398156541254164338852206790620152288965106929715677047327277 : Rat) / 162919955202003728207557322560307028186733969295728922932189765157821985099547982431458703949479591)
def q11EdgeS003G019082F02LogH2 : Rat := ((60210661147540798587105904075910324276373851601884520584621405190505104992 : Rat) / 296300548948136085699534606807543573868454514376384589101195865924145505585)
def q11EdgeS003G019082F02LogH3 : Rat := ((9399355164520838060428738786474369462776507949591 : Rat) / 64665386286003856907793234077200741051203618080237)
def q11EdgeS003G019082F02LogH4 : Rat := ((10262560505502173900033876 : Rat) / 90724747908030220034051859)
def q11EdgeS003G019082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G019082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G019082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G019082F02LogP1 : Rat := ((20225884462831420571025 : Rat) / 916411595030608283172241)
def q11EdgeS003G019082F02LogP2 : Rat := ((409086402303805462262454689993023537069550625 : Rat) / 839810211506543596205106936067542091574072962081)
def q11EdgeS003G019082F02LogP3 : Rat := ((8274134308312142752846902493273685813587493981966519785777645640625 : Rat) / 769611815449704118700089887811801490567414323055544387275833417984793521)
def q11EdgeS003G019082F02LogP4 : Rat := ((167351684549870971022086496535046588525869227088114496689661006482382434280958539437890625 : Rat) / 705281191350665490076005725369294494314865667946878454251903745271956645452588668534453263850561)
def q11EdgeS003G019082F02LogP5 : Rat := ((3384835836365900370030920921905470016147596003762600909242440539887598580488234095395350290386769755958994140625 : Rat) / 646327861510751012492925737252817180987709426509603211998910505198330613192902392567715209596743513262049405415647477201)
def q11EdgeS003G019082F02LogP6 : Rat := ((68461298551988060984745674280407928502203816423051733507083060003173005469428186864980948200268430838985819176620857273633066650390625 : Rat) / 592302346479789431213737032819798382678962363677297276043922410993070163846123543114333593902359454591375625334246903368207067843600793003577441)
theorem q11EdgeS003G019082F02LogH6_exact : hsum (q11EdgeS003G019082F02LogY ^ 2) 6 0 = q11EdgeS003G019082F02LogH6 := by
  have hBridge1 : q11EdgeS003G019082F02LogY = N3.frac (-142217736105) (957293891671) := rfl
  have hInt2 : (957293891671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957293891671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (916411595030608283172241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142217736105 : Int) * (-142217736105 : Int) * (916411595030608283172241 : Int) = (20225884462831420571025 : Int) * 957293891671 * 957293891671 := rfl
  have hBridge6 : (q11EdgeS003G019082F02LogY * q11EdgeS003G019082F02LogY) = N3.frac (20225884462831420571025) (916411595030608283172241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F02LogY ^ 2) = (q11EdgeS003G019082F02LogY * q11EdgeS003G019082F02LogY) := pow_two q11EdgeS003G019082F02LogY
  have hBridge8 : (q11EdgeS003G019082F02LogY ^ 2) = N3.frac (20225884462831420571025) (916411595030608283172241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G019082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G019082F02LogH5_exact : hsum (q11EdgeS003G019082F02LogY ^ 2) 5 1 = q11EdgeS003G019082F02LogH5 := by
  have hBridge1 : q11EdgeS003G019082F02LogY = N3.frac (-142217736105) (957293891671) := rfl
  have hInt2 : (957293891671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957293891671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (916411595030608283172241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142217736105 : Int) * (-142217736105 : Int) * (916411595030608283172241 : Int) = (20225884462831420571025 : Int) * 957293891671 * 957293891671 := rfl
  have hBridge6 : (q11EdgeS003G019082F02LogY * q11EdgeS003G019082F02LogY) = N3.frac (20225884462831420571025) (916411595030608283172241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F02LogY ^ 2) = (q11EdgeS003G019082F02LogY * q11EdgeS003G019082F02LogY) := pow_two q11EdgeS003G019082F02LogY
  have hBridge8 : (q11EdgeS003G019082F02LogY ^ 2) = N3.frac (20225884462831420571025) (916411595030608283172241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (916411595030608283172241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20225884462831420571025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 916411595030608283172241 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G019082F02LogY ^ 2) * q11EdgeS003G019082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G019082F02LogY ^ 2) * q11EdgeS003G019082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G019082F02LogY ^ 2) * q11EdgeS003G019082F02LogH6)) = q11EdgeS003G019082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082F02LogY ^ 2) 5 0 q11EdgeS003G019082F02LogH6 q11EdgeS003G019082F02LogH5 q11EdgeS003G019082F02LogH6_exact hBridge32
theorem q11EdgeS003G019082F02LogH4_exact : hsum (q11EdgeS003G019082F02LogY ^ 2) 4 2 = q11EdgeS003G019082F02LogH4 := by
  have hBridge1 : q11EdgeS003G019082F02LogY = N3.frac (-142217736105) (957293891671) := rfl
  have hInt2 : (957293891671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957293891671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (916411595030608283172241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142217736105 : Int) * (-142217736105 : Int) * (916411595030608283172241 : Int) = (20225884462831420571025 : Int) * 957293891671 * 957293891671 := rfl
  have hBridge6 : (q11EdgeS003G019082F02LogY * q11EdgeS003G019082F02LogY) = N3.frac (20225884462831420571025) (916411595030608283172241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F02LogY ^ 2) = (q11EdgeS003G019082F02LogY * q11EdgeS003G019082F02LogY) := pow_two q11EdgeS003G019082F02LogY
  have hBridge8 : (q11EdgeS003G019082F02LogY ^ 2) = N3.frac (20225884462831420571025) (916411595030608283172241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082F02LogH4 = N3.frac (10262560505502173900033876) (90724747908030220034051859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (916411595030608283172241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10080527545336691114894651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20225884462831420571025 : Int) * (1 : Int) * (10080527545336691114894651 : Int) = (20225884462831420571025 : Int) * 916411595030608283172241 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G019082F02LogY ^ 2) * q11EdgeS003G019082F02LogH5) = N3.frac (20225884462831420571025) (10080527545336691114894651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10080527545336691114894651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (90724747908030220034051859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10080527545336691114894651 + (20225884462831420571025 : Int) * 9) * (90724747908030220034051859 : Int) = (10262560505502173900033876 : Int) * 9 * 10080527545336691114894651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G019082F02LogY ^ 2) * q11EdgeS003G019082F02LogH5)) = N3.frac (10262560505502173900033876) (90724747908030220034051859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (90724747908030220034051859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90724747908030220034051859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10262560505502173900033876 : Int) * 90724747908030220034051859 = (10262560505502173900033876 : Int) * 90724747908030220034051859 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G019082F02LogY ^ 2) * q11EdgeS003G019082F02LogH5)) = q11EdgeS003G019082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082F02LogY ^ 2) 4 1 q11EdgeS003G019082F02LogH5 q11EdgeS003G019082F02LogH4 q11EdgeS003G019082F02LogH5_exact hBridge32
theorem q11EdgeS003G019082F02LogH3_exact : hsum (q11EdgeS003G019082F02LogY ^ 2) 3 3 = q11EdgeS003G019082F02LogH3 := by
  have hBridge1 : q11EdgeS003G019082F02LogY = N3.frac (-142217736105) (957293891671) := rfl
  have hInt2 : (957293891671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957293891671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (916411595030608283172241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142217736105 : Int) * (-142217736105 : Int) * (916411595030608283172241 : Int) = (20225884462831420571025 : Int) * 957293891671 * 957293891671 := rfl
  have hBridge6 : (q11EdgeS003G019082F02LogY * q11EdgeS003G019082F02LogY) = N3.frac (20225884462831420571025) (916411595030608283172241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F02LogY ^ 2) = (q11EdgeS003G019082F02LogY * q11EdgeS003G019082F02LogY) := pow_two q11EdgeS003G019082F02LogY
  have hBridge8 : (q11EdgeS003G019082F02LogY ^ 2) = N3.frac (20225884462831420571025) (916411595030608283172241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082F02LogH3 = N3.frac (9399355164520838060428738786474369462776507949591) (64665386286003856907793234077200741051203618080237) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082F02LogH4 = N3.frac (10262560505502173900033876) (90724747908030220034051859) := rfl
  have hInt19 : (916411595030608283172241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90724747908030220034051859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9237912326571979558256176296742963007314802582891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20225884462831420571025 : Int) * (10262560505502173900033876 : Int) * (9237912326571979558256176296742963007314802582891 : Int) = (23063262564122643167508927104486636494529338100 : Int) * 916411595030608283172241 * 90724747908030220034051859 := rfl
  have hBridge23 : ((q11EdgeS003G019082F02LogY ^ 2) * q11EdgeS003G019082F02LogH4) = N3.frac (23063262564122643167508927104486636494529338100) (9237912326571979558256176296742963007314802582891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9237912326571979558256176296742963007314802582891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (64665386286003856907793234077200741051203618080237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9237912326571979558256176296742963007314802582891 + (23063262564122643167508927104486636494529338100 : Int) * 7) * (64665386286003856907793234077200741051203618080237 : Int) = (9399355164520838060428738786474369462776507949591 : Int) * 7 * 9237912326571979558256176296742963007314802582891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G019082F02LogY ^ 2) * q11EdgeS003G019082F02LogH4)) = N3.frac (9399355164520838060428738786474369462776507949591) (64665386286003856907793234077200741051203618080237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (64665386286003856907793234077200741051203618080237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (64665386286003856907793234077200741051203618080237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9399355164520838060428738786474369462776507949591 : Int) * 64665386286003856907793234077200741051203618080237 = (9399355164520838060428738786474369462776507949591 : Int) * 64665386286003856907793234077200741051203618080237 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G019082F02LogY ^ 2) * q11EdgeS003G019082F02LogH4)) = q11EdgeS003G019082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082F02LogY ^ 2) 3 2 q11EdgeS003G019082F02LogH4 q11EdgeS003G019082F02LogH3 q11EdgeS003G019082F02LogH4_exact hBridge32
theorem q11EdgeS003G019082F02LogH2_exact : hsum (q11EdgeS003G019082F02LogY ^ 2) 2 4 = q11EdgeS003G019082F02LogH2 := by
  have hBridge1 : q11EdgeS003G019082F02LogY = N3.frac (-142217736105) (957293891671) := rfl
  have hInt2 : (957293891671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957293891671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (916411595030608283172241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142217736105 : Int) * (-142217736105 : Int) * (916411595030608283172241 : Int) = (20225884462831420571025 : Int) * 957293891671 * 957293891671 := rfl
  have hBridge6 : (q11EdgeS003G019082F02LogY * q11EdgeS003G019082F02LogY) = N3.frac (20225884462831420571025) (916411595030608283172241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F02LogY ^ 2) = (q11EdgeS003G019082F02LogY * q11EdgeS003G019082F02LogY) := pow_two q11EdgeS003G019082F02LogY
  have hBridge8 : (q11EdgeS003G019082F02LogY ^ 2) = N3.frac (20225884462831420571025) (916411595030608283172241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082F02LogH2 = N3.frac (60210661147540798587105904075910324276373851601884520584621405190505104992) (296300548948136085699534606807543573868454514376384589101195865924145505585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082F02LogH3 = N3.frac (9399355164520838060428738786474369462776507949591) (64665386286003856907793234077200741051203618080237) := rfl
  have hInt19 : (916411595030608283172241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64665386286003856907793234077200741051203618080237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59260109789627217139906921361508714773690902875276917820239173184829101117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20225884462831420571025 : Int) * (9399355164520838060428738786474369462776507949591 : Int) * (59260109789627217139906921361508714773690902875276917820239173184829101117 : Int) = (190110271582716289439796542880321900536589745321520552876446401135200775 : Int) * 916411595030608283172241 * 64665386286003856907793234077200741051203618080237 := rfl
  have hBridge23 : ((q11EdgeS003G019082F02LogY ^ 2) * q11EdgeS003G019082F02LogH3) = N3.frac (190110271582716289439796542880321900536589745321520552876446401135200775) (59260109789627217139906921361508714773690902875276917820239173184829101117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59260109789627217139906921361508714773690902875276917820239173184829101117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (296300548948136085699534606807543573868454514376384589101195865924145505585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 59260109789627217139906921361508714773690902875276917820239173184829101117 + (190110271582716289439796542880321900536589745321520552876446401135200775 : Int) * 5) * (296300548948136085699534606807543573868454514376384589101195865924145505585 : Int) = (60210661147540798587105904075910324276373851601884520584621405190505104992 : Int) * 5 * 59260109789627217139906921361508714773690902875276917820239173184829101117 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G019082F02LogY ^ 2) * q11EdgeS003G019082F02LogH3)) = N3.frac (60210661147540798587105904075910324276373851601884520584621405190505104992) (296300548948136085699534606807543573868454514376384589101195865924145505585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (296300548948136085699534606807543573868454514376384589101195865924145505585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (296300548948136085699534606807543573868454514376384589101195865924145505585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60210661147540798587105904075910324276373851601884520584621405190505104992 : Int) * 296300548948136085699534606807543573868454514376384589101195865924145505585 = (60210661147540798587105904075910324276373851601884520584621405190505104992 : Int) * 296300548948136085699534606807543573868454514376384589101195865924145505585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G019082F02LogY ^ 2) * q11EdgeS003G019082F02LogH3)) = q11EdgeS003G019082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082F02LogY ^ 2) 2 3 q11EdgeS003G019082F02LogH3 q11EdgeS003G019082F02LogH2 q11EdgeS003G019082F02LogH3_exact hBridge32
theorem q11EdgeS003G019082F02LogH1_exact : hsum (q11EdgeS003G019082F02LogY ^ 2) 1 5 = q11EdgeS003G019082F02LogH1 := by
  have hBridge1 : q11EdgeS003G019082F02LogY = N3.frac (-142217736105) (957293891671) := rfl
  have hInt2 : (957293891671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957293891671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (916411595030608283172241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142217736105 : Int) * (-142217736105 : Int) * (916411595030608283172241 : Int) = (20225884462831420571025 : Int) * 957293891671 * 957293891671 := rfl
  have hBridge6 : (q11EdgeS003G019082F02LogY * q11EdgeS003G019082F02LogY) = N3.frac (20225884462831420571025) (916411595030608283172241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F02LogY ^ 2) = (q11EdgeS003G019082F02LogY * q11EdgeS003G019082F02LogY) := pow_two q11EdgeS003G019082F02LogY
  have hBridge8 : (q11EdgeS003G019082F02LogY ^ 2) = N3.frac (20225884462831420571025) (916411595030608283172241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082F02LogH1 = N3.frac (55037340059481754481808699660235591982398156541254164338852206790620152288965106929715677047327277) (162919955202003728207557322560307028186733969295728922932189765157821985099547982431458703949479591) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082F02LogH2 = N3.frac (60210661147540798587105904075910324276373851601884520584621405190505104992) (296300548948136085699534606807543573868454514376384589101195865924145505585) := rfl
  have hInt19 : (916411595030608283172241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (296300548948136085699534606807543573868454514376384589101195865924145505585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54306651734001242735852440853435676062244656431909640977396588385940661699849327477152901316493197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20225884462831420571025 : Int) * (60210661147540798587105904075910324276373851601884520584621405190505104992 : Int) * (54306651734001242735852440853435676062244656431909640977396588385940661699849327477152901316493197 : Int) = (243562775160170581985419602266638640051166703114841120485206134893163529705259817520925243611360 : Int) * 916411595030608283172241 * 296300548948136085699534606807543573868454514376384589101195865924145505585 := rfl
  have hBridge23 : ((q11EdgeS003G019082F02LogY ^ 2) * q11EdgeS003G019082F02LogH2) = N3.frac (243562775160170581985419602266638640051166703114841120485206134893163529705259817520925243611360) (54306651734001242735852440853435676062244656431909640977396588385940661699849327477152901316493197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54306651734001242735852440853435676062244656431909640977396588385940661699849327477152901316493197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (162919955202003728207557322560307028186733969295728922932189765157821985099547982431458703949479591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54306651734001242735852440853435676062244656431909640977396588385940661699849327477152901316493197 + (243562775160170581985419602266638640051166703114841120485206134893163529705259817520925243611360 : Int) * 3) * (162919955202003728207557322560307028186733969295728922932189765157821985099547982431458703949479591 : Int) = (55037340059481754481808699660235591982398156541254164338852206790620152288965106929715677047327277 : Int) * 3 * 54306651734001242735852440853435676062244656431909640977396588385940661699849327477152901316493197 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G019082F02LogY ^ 2) * q11EdgeS003G019082F02LogH2)) = N3.frac (55037340059481754481808699660235591982398156541254164338852206790620152288965106929715677047327277) (162919955202003728207557322560307028186733969295728922932189765157821985099547982431458703949479591) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (162919955202003728207557322560307028186733969295728922932189765157821985099547982431458703949479591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (162919955202003728207557322560307028186733969295728922932189765157821985099547982431458703949479591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55037340059481754481808699660235591982398156541254164338852206790620152288965106929715677047327277 : Int) * 162919955202003728207557322560307028186733969295728922932189765157821985099547982431458703949479591 = (55037340059481754481808699660235591982398156541254164338852206790620152288965106929715677047327277 : Int) * 162919955202003728207557322560307028186733969295728922932189765157821985099547982431458703949479591 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G019082F02LogY ^ 2) * q11EdgeS003G019082F02LogH2)) = q11EdgeS003G019082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082F02LogY ^ 2) 1 4 q11EdgeS003G019082F02LogH2 q11EdgeS003G019082F02LogH1 q11EdgeS003G019082F02LogH2_exact hBridge32
theorem q11EdgeS003G019082F02LogH0_exact : hsum (q11EdgeS003G019082F02LogY ^ 2) 0 6 = q11EdgeS003G019082F02LogH0 := by
  have hBridge1 : q11EdgeS003G019082F02LogY = N3.frac (-142217736105) (957293891671) := rfl
  have hInt2 : (957293891671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957293891671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (916411595030608283172241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142217736105 : Int) * (-142217736105 : Int) * (916411595030608283172241 : Int) = (20225884462831420571025 : Int) * 957293891671 * 957293891671 := rfl
  have hBridge6 : (q11EdgeS003G019082F02LogY * q11EdgeS003G019082F02LogY) = N3.frac (20225884462831420571025) (916411595030608283172241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F02LogY ^ 2) = (q11EdgeS003G019082F02LogY * q11EdgeS003G019082F02LogY) := pow_two q11EdgeS003G019082F02LogY
  have hBridge8 : (q11EdgeS003G019082F02LogY ^ 2) = N3.frac (20225884462831420571025) (916411595030608283172241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082F02LogH0 = N3.frac (50138304963389375078770636724430662263114453991658524207767582976446484788816281521027360695108967588929355318535988527452) (49767245336327827961955281768466922936053625841239447323916108900271457215853484227714071138949250521177804217004855744477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082F02LogH1 = N3.frac (55037340059481754481808699660235591982398156541254164338852206790620152288965106929715677047327277) (162919955202003728207557322560307028186733969295728922932189765157821985099547982431458703949479591) := rfl
  have hInt19 : (916411595030608283172241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (162919955202003728207557322560307028186733969295728922932189765157821985099547982431458703949479591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49767245336327827961955281768466922936053625841239447323916108900271457215853484227714071138949250521177804217004855744477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20225884462831420571025 : Int) * (55037340059481754481808699660235591982398156541254164338852206790620152288965106929715677047327277 : Int) * (49767245336327827961955281768466922936053625841239447323916108900271457215853484227714071138949250521177804217004855744477 : Int) = (371059627061547116815354955963739327060828150419076883851474076175027572962797293313289556159717067751551101531132782975 : Int) * 916411595030608283172241 * 162919955202003728207557322560307028186733969295728922932189765157821985099547982431458703949479591 := rfl
  have hBridge23 : ((q11EdgeS003G019082F02LogY ^ 2) * q11EdgeS003G019082F02LogH1) = N3.frac (371059627061547116815354955963739327060828150419076883851474076175027572962797293313289556159717067751551101531132782975) (49767245336327827961955281768466922936053625841239447323916108900271457215853484227714071138949250521177804217004855744477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49767245336327827961955281768466922936053625841239447323916108900271457215853484227714071138949250521177804217004855744477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (49767245336327827961955281768466922936053625841239447323916108900271457215853484227714071138949250521177804217004855744477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49767245336327827961955281768466922936053625841239447323916108900271457215853484227714071138949250521177804217004855744477 + (371059627061547116815354955963739327060828150419076883851474076175027572962797293313289556159717067751551101531132782975 : Int) * 1) * (49767245336327827961955281768466922936053625841239447323916108900271457215853484227714071138949250521177804217004855744477 : Int) = (50138304963389375078770636724430662263114453991658524207767582976446484788816281521027360695108967588929355318535988527452 : Int) * 1 * 49767245336327827961955281768466922936053625841239447323916108900271457215853484227714071138949250521177804217004855744477 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G019082F02LogY ^ 2) * q11EdgeS003G019082F02LogH1)) = N3.frac (50138304963389375078770636724430662263114453991658524207767582976446484788816281521027360695108967588929355318535988527452) (49767245336327827961955281768466922936053625841239447323916108900271457215853484227714071138949250521177804217004855744477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49767245336327827961955281768466922936053625841239447323916108900271457215853484227714071138949250521177804217004855744477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49767245336327827961955281768466922936053625841239447323916108900271457215853484227714071138949250521177804217004855744477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50138304963389375078770636724430662263114453991658524207767582976446484788816281521027360695108967588929355318535988527452 : Int) * 49767245336327827961955281768466922936053625841239447323916108900271457215853484227714071138949250521177804217004855744477 = (50138304963389375078770636724430662263114453991658524207767582976446484788816281521027360695108967588929355318535988527452 : Int) * 49767245336327827961955281768466922936053625841239447323916108900271457215853484227714071138949250521177804217004855744477 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G019082F02LogY ^ 2) * q11EdgeS003G019082F02LogH1)) = q11EdgeS003G019082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082F02LogY ^ 2) 0 5 q11EdgeS003G019082F02LogH1 q11EdgeS003G019082F02LogH0 q11EdgeS003G019082F02LogH1_exact hBridge32
theorem q11EdgeS003G019082F02LogP0_exact : (q11EdgeS003G019082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G019082F02LogP0 := by
  have hBridge1 : q11EdgeS003G019082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G019082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G019082F02LogP1_exact : (q11EdgeS003G019082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G019082F02LogP1 := by
  have hBridge1 : q11EdgeS003G019082F02LogP1 = N3.frac (20225884462831420571025) (916411595030608283172241) := rfl
  have hBridge2 : q11EdgeS003G019082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G019082F02LogY = N3.frac (-142217736105) (957293891671) := rfl
  have hInt4 : (957293891671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957293891671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916411595030608283172241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142217736105 : Int) * (-142217736105 : Int) * (916411595030608283172241 : Int) = (20225884462831420571025 : Int) * 957293891671 * 957293891671 := rfl
  have hBridge8 : (q11EdgeS003G019082F02LogY * q11EdgeS003G019082F02LogY) = N3.frac (20225884462831420571025) (916411595030608283172241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F02LogY ^ 2) = (q11EdgeS003G019082F02LogY * q11EdgeS003G019082F02LogY) := pow_two q11EdgeS003G019082F02LogY
  have hBridge10 : (q11EdgeS003G019082F02LogY ^ 2) = N3.frac (20225884462831420571025) (916411595030608283172241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (916411595030608283172241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (916411595030608283172241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (20225884462831420571025 : Int) * (916411595030608283172241 : Int) = (20225884462831420571025 : Int) * 1 * 916411595030608283172241 := rfl
  have hBridge15 : (q11EdgeS003G019082F02LogP0 * (q11EdgeS003G019082F02LogY ^ 2)) = N3.frac (20225884462831420571025) (916411595030608283172241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (916411595030608283172241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (916411595030608283172241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20225884462831420571025 : Int) * 916411595030608283172241 = (20225884462831420571025 : Int) * 916411595030608283172241 := rfl
  have hBridge19 : (q11EdgeS003G019082F02LogP0 * (q11EdgeS003G019082F02LogY ^ 2)) = q11EdgeS003G019082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F02LogY ^ 2) 0 q11EdgeS003G019082F02LogP0 q11EdgeS003G019082F02LogP1 q11EdgeS003G019082F02LogP0_exact hBridge19
theorem q11EdgeS003G019082F02LogP2_exact : (q11EdgeS003G019082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G019082F02LogP2 := by
  have hBridge1 : q11EdgeS003G019082F02LogP2 = N3.frac (409086402303805462262454689993023537069550625) (839810211506543596205106936067542091574072962081) := rfl
  have hBridge2 : q11EdgeS003G019082F02LogP1 = N3.frac (20225884462831420571025) (916411595030608283172241) := rfl
  have hBridge3 : q11EdgeS003G019082F02LogY = N3.frac (-142217736105) (957293891671) := rfl
  have hInt4 : (957293891671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957293891671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916411595030608283172241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142217736105 : Int) * (-142217736105 : Int) * (916411595030608283172241 : Int) = (20225884462831420571025 : Int) * 957293891671 * 957293891671 := rfl
  have hBridge8 : (q11EdgeS003G019082F02LogY * q11EdgeS003G019082F02LogY) = N3.frac (20225884462831420571025) (916411595030608283172241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F02LogY ^ 2) = (q11EdgeS003G019082F02LogY * q11EdgeS003G019082F02LogY) := pow_two q11EdgeS003G019082F02LogY
  have hBridge10 : (q11EdgeS003G019082F02LogY ^ 2) = N3.frac (20225884462831420571025) (916411595030608283172241) := hBridge9.trans hBridge8
  have hInt11 : (916411595030608283172241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (916411595030608283172241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (839810211506543596205106936067542091574072962081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20225884462831420571025 : Int) * (20225884462831420571025 : Int) * (839810211506543596205106936067542091574072962081 : Int) = (409086402303805462262454689993023537069550625 : Int) * 916411595030608283172241 * 916411595030608283172241 := rfl
  have hBridge15 : (q11EdgeS003G019082F02LogP1 * (q11EdgeS003G019082F02LogY ^ 2)) = N3.frac (409086402303805462262454689993023537069550625) (839810211506543596205106936067542091574072962081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (839810211506543596205106936067542091574072962081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (839810211506543596205106936067542091574072962081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (409086402303805462262454689993023537069550625 : Int) * 839810211506543596205106936067542091574072962081 = (409086402303805462262454689993023537069550625 : Int) * 839810211506543596205106936067542091574072962081 := rfl
  have hBridge19 : (q11EdgeS003G019082F02LogP1 * (q11EdgeS003G019082F02LogY ^ 2)) = q11EdgeS003G019082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F02LogY ^ 2) 1 q11EdgeS003G019082F02LogP1 q11EdgeS003G019082F02LogP2 q11EdgeS003G019082F02LogP1_exact hBridge19
theorem q11EdgeS003G019082F02LogP3_exact : (q11EdgeS003G019082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G019082F02LogP3 := by
  have hBridge1 : q11EdgeS003G019082F02LogP3 = N3.frac (8274134308312142752846902493273685813587493981966519785777645640625) (769611815449704118700089887811801490567414323055544387275833417984793521) := rfl
  have hBridge2 : q11EdgeS003G019082F02LogP2 = N3.frac (409086402303805462262454689993023537069550625) (839810211506543596205106936067542091574072962081) := rfl
  have hBridge3 : q11EdgeS003G019082F02LogY = N3.frac (-142217736105) (957293891671) := rfl
  have hInt4 : (957293891671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957293891671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916411595030608283172241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142217736105 : Int) * (-142217736105 : Int) * (916411595030608283172241 : Int) = (20225884462831420571025 : Int) * 957293891671 * 957293891671 := rfl
  have hBridge8 : (q11EdgeS003G019082F02LogY * q11EdgeS003G019082F02LogY) = N3.frac (20225884462831420571025) (916411595030608283172241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F02LogY ^ 2) = (q11EdgeS003G019082F02LogY * q11EdgeS003G019082F02LogY) := pow_two q11EdgeS003G019082F02LogY
  have hBridge10 : (q11EdgeS003G019082F02LogY ^ 2) = N3.frac (20225884462831420571025) (916411595030608283172241) := hBridge9.trans hBridge8
  have hInt11 : (839810211506543596205106936067542091574072962081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (916411595030608283172241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (769611815449704118700089887811801490567414323055544387275833417984793521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (409086402303805462262454689993023537069550625 : Int) * (20225884462831420571025 : Int) * (769611815449704118700089887811801490567414323055544387275833417984793521 : Int) = (8274134308312142752846902493273685813587493981966519785777645640625 : Int) * 839810211506543596205106936067542091574072962081 * 916411595030608283172241 := rfl
  have hBridge15 : (q11EdgeS003G019082F02LogP2 * (q11EdgeS003G019082F02LogY ^ 2)) = N3.frac (8274134308312142752846902493273685813587493981966519785777645640625) (769611815449704118700089887811801490567414323055544387275833417984793521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (769611815449704118700089887811801490567414323055544387275833417984793521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (769611815449704118700089887811801490567414323055544387275833417984793521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8274134308312142752846902493273685813587493981966519785777645640625 : Int) * 769611815449704118700089887811801490567414323055544387275833417984793521 = (8274134308312142752846902493273685813587493981966519785777645640625 : Int) * 769611815449704118700089887811801490567414323055544387275833417984793521 := rfl
  have hBridge19 : (q11EdgeS003G019082F02LogP2 * (q11EdgeS003G019082F02LogY ^ 2)) = q11EdgeS003G019082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F02LogY ^ 2) 2 q11EdgeS003G019082F02LogP2 q11EdgeS003G019082F02LogP3 q11EdgeS003G019082F02LogP2_exact hBridge19
theorem q11EdgeS003G019082F02LogP4_exact : (q11EdgeS003G019082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G019082F02LogP4 := by
  have hBridge1 : q11EdgeS003G019082F02LogP4 = N3.frac (167351684549870971022086496535046588525869227088114496689661006482382434280958539437890625) (705281191350665490076005725369294494314865667946878454251903745271956645452588668534453263850561) := rfl
  have hBridge2 : q11EdgeS003G019082F02LogP3 = N3.frac (8274134308312142752846902493273685813587493981966519785777645640625) (769611815449704118700089887811801490567414323055544387275833417984793521) := rfl
  have hBridge3 : q11EdgeS003G019082F02LogY = N3.frac (-142217736105) (957293891671) := rfl
  have hInt4 : (957293891671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957293891671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916411595030608283172241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142217736105 : Int) * (-142217736105 : Int) * (916411595030608283172241 : Int) = (20225884462831420571025 : Int) * 957293891671 * 957293891671 := rfl
  have hBridge8 : (q11EdgeS003G019082F02LogY * q11EdgeS003G019082F02LogY) = N3.frac (20225884462831420571025) (916411595030608283172241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F02LogY ^ 2) = (q11EdgeS003G019082F02LogY * q11EdgeS003G019082F02LogY) := pow_two q11EdgeS003G019082F02LogY
  have hBridge10 : (q11EdgeS003G019082F02LogY ^ 2) = N3.frac (20225884462831420571025) (916411595030608283172241) := hBridge9.trans hBridge8
  have hInt11 : (769611815449704118700089887811801490567414323055544387275833417984793521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (916411595030608283172241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (705281191350665490076005725369294494314865667946878454251903745271956645452588668534453263850561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8274134308312142752846902493273685813587493981966519785777645640625 : Int) * (20225884462831420571025 : Int) * (705281191350665490076005725369294494314865667946878454251903745271956645452588668534453263850561 : Int) = (167351684549870971022086496535046588525869227088114496689661006482382434280958539437890625 : Int) * 769611815449704118700089887811801490567414323055544387275833417984793521 * 916411595030608283172241 := rfl
  have hBridge15 : (q11EdgeS003G019082F02LogP3 * (q11EdgeS003G019082F02LogY ^ 2)) = N3.frac (167351684549870971022086496535046588525869227088114496689661006482382434280958539437890625) (705281191350665490076005725369294494314865667946878454251903745271956645452588668534453263850561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (705281191350665490076005725369294494314865667946878454251903745271956645452588668534453263850561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (705281191350665490076005725369294494314865667946878454251903745271956645452588668534453263850561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (167351684549870971022086496535046588525869227088114496689661006482382434280958539437890625 : Int) * 705281191350665490076005725369294494314865667946878454251903745271956645452588668534453263850561 = (167351684549870971022086496535046588525869227088114496689661006482382434280958539437890625 : Int) * 705281191350665490076005725369294494314865667946878454251903745271956645452588668534453263850561 := rfl
  have hBridge19 : (q11EdgeS003G019082F02LogP3 * (q11EdgeS003G019082F02LogY ^ 2)) = q11EdgeS003G019082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F02LogY ^ 2) 3 q11EdgeS003G019082F02LogP3 q11EdgeS003G019082F02LogP4 q11EdgeS003G019082F02LogP3_exact hBridge19
theorem q11EdgeS003G019082F02LogP5_exact : (q11EdgeS003G019082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G019082F02LogP5 := by
  have hBridge1 : q11EdgeS003G019082F02LogP5 = N3.frac (3384835836365900370030920921905470016147596003762600909242440539887598580488234095395350290386769755958994140625) (646327861510751012492925737252817180987709426509603211998910505198330613192902392567715209596743513262049405415647477201) := rfl
  have hBridge2 : q11EdgeS003G019082F02LogP4 = N3.frac (167351684549870971022086496535046588525869227088114496689661006482382434280958539437890625) (705281191350665490076005725369294494314865667946878454251903745271956645452588668534453263850561) := rfl
  have hBridge3 : q11EdgeS003G019082F02LogY = N3.frac (-142217736105) (957293891671) := rfl
  have hInt4 : (957293891671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957293891671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916411595030608283172241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142217736105 : Int) * (-142217736105 : Int) * (916411595030608283172241 : Int) = (20225884462831420571025 : Int) * 957293891671 * 957293891671 := rfl
  have hBridge8 : (q11EdgeS003G019082F02LogY * q11EdgeS003G019082F02LogY) = N3.frac (20225884462831420571025) (916411595030608283172241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F02LogY ^ 2) = (q11EdgeS003G019082F02LogY * q11EdgeS003G019082F02LogY) := pow_two q11EdgeS003G019082F02LogY
  have hBridge10 : (q11EdgeS003G019082F02LogY ^ 2) = N3.frac (20225884462831420571025) (916411595030608283172241) := hBridge9.trans hBridge8
  have hInt11 : (705281191350665490076005725369294494314865667946878454251903745271956645452588668534453263850561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (916411595030608283172241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (646327861510751012492925737252817180987709426509603211998910505198330613192902392567715209596743513262049405415647477201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (167351684549870971022086496535046588525869227088114496689661006482382434280958539437890625 : Int) * (20225884462831420571025 : Int) * (646327861510751012492925737252817180987709426509603211998910505198330613192902392567715209596743513262049405415647477201 : Int) = (3384835836365900370030920921905470016147596003762600909242440539887598580488234095395350290386769755958994140625 : Int) * 705281191350665490076005725369294494314865667946878454251903745271956645452588668534453263850561 * 916411595030608283172241 := rfl
  have hBridge15 : (q11EdgeS003G019082F02LogP4 * (q11EdgeS003G019082F02LogY ^ 2)) = N3.frac (3384835836365900370030920921905470016147596003762600909242440539887598580488234095395350290386769755958994140625) (646327861510751012492925737252817180987709426509603211998910505198330613192902392567715209596743513262049405415647477201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (646327861510751012492925737252817180987709426509603211998910505198330613192902392567715209596743513262049405415647477201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (646327861510751012492925737252817180987709426509603211998910505198330613192902392567715209596743513262049405415647477201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3384835836365900370030920921905470016147596003762600909242440539887598580488234095395350290386769755958994140625 : Int) * 646327861510751012492925737252817180987709426509603211998910505198330613192902392567715209596743513262049405415647477201 = (3384835836365900370030920921905470016147596003762600909242440539887598580488234095395350290386769755958994140625 : Int) * 646327861510751012492925737252817180987709426509603211998910505198330613192902392567715209596743513262049405415647477201 := rfl
  have hBridge19 : (q11EdgeS003G019082F02LogP4 * (q11EdgeS003G019082F02LogY ^ 2)) = q11EdgeS003G019082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F02LogY ^ 2) 4 q11EdgeS003G019082F02LogP4 q11EdgeS003G019082F02LogP5 q11EdgeS003G019082F02LogP4_exact hBridge19
theorem q11EdgeS003G019082F02LogP6_exact : (q11EdgeS003G019082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G019082F02LogP6 := by
  have hBridge1 : q11EdgeS003G019082F02LogP6 = N3.frac (68461298551988060984745674280407928502203816423051733507083060003173005469428186864980948200268430838985819176620857273633066650390625) (592302346479789431213737032819798382678962363677297276043922410993070163846123543114333593902359454591375625334246903368207067843600793003577441) := rfl
  have hBridge2 : q11EdgeS003G019082F02LogP5 = N3.frac (3384835836365900370030920921905470016147596003762600909242440539887598580488234095395350290386769755958994140625) (646327861510751012492925737252817180987709426509603211998910505198330613192902392567715209596743513262049405415647477201) := rfl
  have hBridge3 : q11EdgeS003G019082F02LogY = N3.frac (-142217736105) (957293891671) := rfl
  have hInt4 : (957293891671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957293891671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916411595030608283172241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142217736105 : Int) * (-142217736105 : Int) * (916411595030608283172241 : Int) = (20225884462831420571025 : Int) * 957293891671 * 957293891671 := rfl
  have hBridge8 : (q11EdgeS003G019082F02LogY * q11EdgeS003G019082F02LogY) = N3.frac (20225884462831420571025) (916411595030608283172241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F02LogY ^ 2) = (q11EdgeS003G019082F02LogY * q11EdgeS003G019082F02LogY) := pow_two q11EdgeS003G019082F02LogY
  have hBridge10 : (q11EdgeS003G019082F02LogY ^ 2) = N3.frac (20225884462831420571025) (916411595030608283172241) := hBridge9.trans hBridge8
  have hInt11 : (646327861510751012492925737252817180987709426509603211998910505198330613192902392567715209596743513262049405415647477201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (916411595030608283172241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (592302346479789431213737032819798382678962363677297276043922410993070163846123543114333593902359454591375625334246903368207067843600793003577441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3384835836365900370030920921905470016147596003762600909242440539887598580488234095395350290386769755958994140625 : Int) * (20225884462831420571025 : Int) * (592302346479789431213737032819798382678962363677297276043922410993070163846123543114333593902359454591375625334246903368207067843600793003577441 : Int) = (68461298551988060984745674280407928502203816423051733507083060003173005469428186864980948200268430838985819176620857273633066650390625 : Int) * 646327861510751012492925737252817180987709426509603211998910505198330613192902392567715209596743513262049405415647477201 * 916411595030608283172241 := rfl
  have hBridge15 : (q11EdgeS003G019082F02LogP5 * (q11EdgeS003G019082F02LogY ^ 2)) = N3.frac (68461298551988060984745674280407928502203816423051733507083060003173005469428186864980948200268430838985819176620857273633066650390625) (592302346479789431213737032819798382678962363677297276043922410993070163846123543114333593902359454591375625334246903368207067843600793003577441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (592302346479789431213737032819798382678962363677297276043922410993070163846123543114333593902359454591375625334246903368207067843600793003577441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (592302346479789431213737032819798382678962363677297276043922410993070163846123543114333593902359454591375625334246903368207067843600793003577441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68461298551988060984745674280407928502203816423051733507083060003173005469428186864980948200268430838985819176620857273633066650390625 : Int) * 592302346479789431213737032819798382678962363677297276043922410993070163846123543114333593902359454591375625334246903368207067843600793003577441 = (68461298551988060984745674280407928502203816423051733507083060003173005469428186864980948200268430838985819176620857273633066650390625 : Int) * 592302346479789431213737032819798382678962363677297276043922410993070163846123543114333593902359454591375625334246903368207067843600793003577441 := rfl
  have hBridge19 : (q11EdgeS003G019082F02LogP5 * (q11EdgeS003G019082F02LogY ^ 2)) = q11EdgeS003G019082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F02LogY ^ 2) 5 q11EdgeS003G019082F02LogP5 q11EdgeS003G019082F02LogP6 q11EdgeS003G019082F02LogP5_exact hBridge19
def q11EdgeS003G019082F02LogPositive : QI := ⟨((3481489295573 : Rat) / 1099511627776), ((3481489295653 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G019082F02LogPositive_exact : logPos q11EdgeS003G019082F02LogArgument q11EdgeS003G019082F02LogK = q11EdgeS003G019082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G019082F02LogArgument q11EdgeS003G019082F02LogK q11EdgeS003G019082F02LogDown q11EdgeS003G019082F02LogUp q11EdgeS003G019082F02LogY q11EdgeS003G019082F02LogH0 q11EdgeS003G019082F02LogP6 q11EdgeS003G019082F02LogPositive
    q11EdgeS003G019082F02LogDown_exact q11EdgeS003G019082F02LogUp_exact q11EdgeS003G019082F02LogY_exact q11EdgeS003G019082F02LogH0_exact q11EdgeS003G019082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082F02LogDown = N3.frac (407538077783) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G019082F02LogUp = N3.frac (815076155567) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G019082F02LogY = N3.frac (-142217736105) (957293891671) := rfl
  have hBridge7 : q11EdgeS003G019082F02LogH0 = N3.frac (50138304963389375078770636724430662263114453991658524207767582976446484788816281521027360695108967588929355318535988527452) (49767245336327827961955281768466922936053625841239447323916108900271457215853484227714071138949250521177804217004855744477) := rfl
  have hBridge8 : q11EdgeS003G019082F02LogP6 = N3.frac (68461298551988060984745674280407928502203816423051733507083060003173005469428186864980948200268430838985819176620857273633066650390625) (592302346479789431213737032819798382678962363677297276043922410993070163846123543114333593902359454591375625334246903368207067843600793003577441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (407538077783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 407538077782 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G019082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (957293891671 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 957293891670 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-142217736105 : Int) * 1 < (0 : Int) * 957293891671 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142217736104 rfl
  have hBridge16 : q11EdgeS003G019082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G019082F02LogY) = N3.frac (142217736105) (957293891671) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-142217736105) (957293891671))
  have hInt18 : (957293891671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (49767245336327827961955281768466922936053625841239447323916108900271457215853484227714071138949250521177804217004855744477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47641879965758691701954744214609055828893224956310241730872858401068303306486556594093221112851671417187025201443093351134347294551067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-142217736105 : Int) * (50138304963389375078770636724430662263114453991658524207767582976446484788816281521027360695108967588929355318535988527452 : Int) * (47641879965758691701954744214609055828893224956310241730872858401068303306486556594093221112851671417187025201443093351134347294551067 : Int) = (-7130556224035321831313466001497901532105993493196855867054044306917956604350770580684857191821656516781353174179329431342476084054460 : Int) * 957293891671 * 49767245336327827961955281768466922936053625841239447323916108900271457215853484227714071138949250521177804217004855744477 := rfl
  have hBridge22 : (q11EdgeS003G019082F02LogY * q11EdgeS003G019082F02LogH0) = N3.frac (-7130556224035321831313466001497901532105993493196855867054044306917956604350770580684857191821656516781353174179329431342476084054460) (47641879965758691701954744214609055828893224956310241730872858401068303306486556594093221112851671417187025201443093351134347294551067) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (47641879965758691701954744214609055828893224956310241730872858401068303306486556594093221112851671417187025201443093351134347294551067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47641879965758691701954744214609055828893224956310241730872858401068303306486556594093221112851671417187025201443093351134347294551067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7130556224035321831313466001497901532105993493196855867054044306917956604350770580684857191821656516781353174179329431342476084054460 : Int) * (47641879965758691701954744214609055828893224956310241730872858401068303306486556594093221112851671417187025201443093351134347294551067 : Int) = (-14261112448070643662626932002995803064211986986393711734108088613835913208701541161369714383643313033562706348358658862684952168108920 : Int) * 1 * 47641879965758691701954744214609055828893224956310241730872858401068303306486556594093221112851671417187025201443093351134347294551067 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G019082F02LogY * q11EdgeS003G019082F02LogH0)) = N3.frac (-14261112448070643662626932002995803064211986986393711734108088613835913208701541161369714383643313033562706348358658862684952168108920) (47641879965758691701954744214609055828893224956310241730872858401068303306486556594093221112851671417187025201443093351134347294551067) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (957293891671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (592302346479789431213737032819798382678962363677297276043922410993070163846123543114333593902359454591375625334246903368207067843600793003577441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (567007418307502651955213885143277044612335599744780723775254043947129248960613211795375561408521397874898981449592438279331621829768525108136357520113393911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (142217736105 : Int) * (68461298551988060984745674280407928502203816423051733507083060003173005469428186864980948200268430838985819176620857273633066650390625 : Int) * (567007418307502651955213885143277044612335599744780723775254043947129248960613211795375561408521397874898981449592438279331621829768525108136357520113393911 : Int) = (9736410890872256680239206735351340547476130274977436474673124775847138954510859524812487756998450387221328977497913465380417247487130201416015625 : Int) * 957293891671 * 592302346479789431213737032819798382678962363677297276043922410993070163846123543114333593902359454591375625334246903368207067843600793003577441 := rfl
  have hBridge32 : ((-q11EdgeS003G019082F02LogY) * q11EdgeS003G019082F02LogP6) = N3.frac (9736410890872256680239206735351340547476130274977436474673124775847138954510859524812487756998450387221328977497913465380417247487130201416015625) (567007418307502651955213885143277044612335599744780723775254043947129248960613211795375561408521397874898981449592438279331621829768525108136357520113393911) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (957293891671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (957293891671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (916411595030608283172241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-142217736105 : Int) * (-142217736105 : Int) * (916411595030608283172241 : Int) = (20225884462831420571025 : Int) * 957293891671 * 957293891671 := rfl
  have hBridge37 : (q11EdgeS003G019082F02LogY * q11EdgeS003G019082F02LogY) = N3.frac (20225884462831420571025) (916411595030608283172241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G019082F02LogY ^ 2) = (q11EdgeS003G019082F02LogY * q11EdgeS003G019082F02LogY) := pow_two q11EdgeS003G019082F02LogY
  have hBridge39 : (q11EdgeS003G019082F02LogY ^ 2) = N3.frac (20225884462831420571025) (916411595030608283172241) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (916411595030608283172241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (916411595030608283172241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 916411595030608283172241 - (20225884462831420571025 : Int) * 1) * (916411595030608283172241 : Int) = (896185710567776862601216 : Int) * 1 * 916411595030608283172241 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G019082F02LogY ^ 2)) = N3.frac (896185710567776862601216) (916411595030608283172241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (567007418307502651955213885143277044612335599744780723775254043947129248960613211795375561408521397874898981449592438279331621829768525108136357520113393911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (916411595030608283172241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (554493143505171246064540503390814163596261312918218380179632555969354811865147499509226721533769398725972471119908365691278003812269633378786393026656731136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (896185710567776862601216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (9736410890872256680239206735351340547476130274977436474673124775847138954510859524812487756998450387221328977497913465380417247487130201416015625 : Int) * 916411595030608283172241 * (554493143505171246064540503390814163596261312918218380179632555969354811865147499509226721533769398725972471119908365691278003812269633378786393026656731136 : Int) = (9736410890872256680239206735351340547476130274977436474673124775847138954510859524812487756998450387221328977497913465380417247487130201416015625 : Int) * 567007418307502651955213885143277044612335599744780723775254043947129248960613211795375561408521397874898981449592438279331621829768525108136357520113393911 * (896185710567776862601216 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G019082F02LogY) * q11EdgeS003G019082F02LogP6) / ((1 : Rat) - (q11EdgeS003G019082F02LogY ^ 2))) = N3.frac (9736410890872256680239206735351340547476130274977436474673124775847138954510859524812487756998450387221328977497913465380417247487130201416015625) (554493143505171246064540503390814163596261312918218380179632555969354811865147499509226721533769398725972471119908365691278003812269633378786393026656731136) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (554493143505171246064540503390814163596261312918218380179632555969354811865147499509226721533769398725972471119908365691278003812269633378786393026656731136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (277246571752585623032270251695407081798130656459109190089816277984677405932573749754613360766884699362986235559954182845639001906134816689393196513328365568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (9736410890872256680239206735351340547476130274977436474673124775847138954510859524812487756998450387221328977497913465380417247487130201416015625 : Int) * (277246571752585623032270251695407081798130656459109190089816277984677405932573749754613360766884699362986235559954182845639001906134816689393196513328365568 : Int) = (9736410890872256680239206735351340547476130274977436474673124775847138954510859524812487756998450387221328977497913465380417247487130201416015625 : Int) * 1 * 554493143505171246064540503390814163596261312918218380179632555969354811865147499509226721533769398725972471119908365691278003812269633378786393026656731136 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G019082F02LogY) * q11EdgeS003G019082F02LogP6) / ((1 : Rat) - (q11EdgeS003G019082F02LogY ^ 2)))) = N3.frac (9736410890872256680239206735351340547476130274977436474673124775847138954510859524812487756998450387221328977497913465380417247487130201416015625) (277246571752585623032270251695407081798130656459109190089816277984677405932573749754613360766884699362986235559954182845639001906134816689393196513328365568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS003G019082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G019082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G019082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G019082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((815076155567 : Int) * 549755813888 - (407538077783 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G019082F02LogUp - q11EdgeS003G019082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (815076155566 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (407538077783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (815076155566 : Int) = (1 : Int) * 1099511627776 * (407538077783 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G019082F02LogUp - q11EdgeS003G019082F02LogDown) / q11EdgeS003G019082F02LogDown) = N3.frac (1) (815076155566) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (47641879965758691701954744214609055828893224956310241730872858401068303306486556594093221112851671417187025201443093351134347294551067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (277246571752585623032270251695407081798130656459109190089816277984677405932573749754613360766884699362986235559954182845639001906134816689393196513328365568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (21347986024949092973484809380546345298456060547351407636915853404820160256808178731105228779050121850949940138116472079114203146772380885083276131526284148736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-14261112448070643662626932002995803064211986986393711734108088613835913208701541161369714383643313033562706348358658862684952168108920 : Int) * 277246571752585623032270251695407081798130656459109190089816277984677405932573749754613360766884699362986235559954182845639001906134816689393196513328365568 - (9736410890872256680239206735351340547476130274977436474673124775847138954510859524812487756998450387221328977497913465380417247487130201416015625 : Int) * 47641879965758691701954744214609055828893224956310241730872858401068303306486556594093221112851671417187025201443093351134347294551067) * (21347986024949092973484809380546345298456060547351407636915853404820160256808178731105228779050121850949940138116472079114203146772380885083276131526284148736 : Int) = (-6390302597130282440555671022824549981491673403152362080643123070584632816917120715693949477536377908884363891156914434761389639139933283531596662764439426485 : Int) * 47641879965758691701954744214609055828893224956310241730872858401068303306486556594093221112851671417187025201443093351134347294551067 * 277246571752585623032270251695407081798130656459109190089816277984677405932573749754613360766884699362986235559954182845639001906134816689393196513328365568 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G019082F02LogY * q11EdgeS003G019082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G019082F02LogY) * q11EdgeS003G019082F02LogP6) / ((1 : Rat) - (q11EdgeS003G019082F02LogY ^ 2))))) = N3.frac (-6390302597130282440555671022824549981491673403152362080643123070584632816917120715693949477536377908884363891156914434761389639139933283531596662764439426485) (21347986024949092973484809380546345298456060547351407636915853404820160256808178731105228779050121850949940138116472079114203146772380885083276131526284148736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G019082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (21347986024949092973484809380546345298456060547351407636915853404820160256808178731105228779050121850949940138116472079114203146772380885083276131526284148736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2035902597899350449894410074286112336965185217604771388713441219789520288163011429892084958939563927741045011340758521949215235402334297664954770233753600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6390302597130282440555671022824549981491673403152362080643123070584632816917120715693949477536377908884363891156914434761389639139933283531596662764439426485 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 21347986024949092973484809380546345298456060547351407636915853404820160256808178731105228779050121850949940138116472079114203146772380885083276131526284148736) * (2035902597899350449894410074286112336965185217604771388713441219789520288163011429892084958939563927741045011340758521949215235402334297664954770233753600000000000000000000 : Int) = (6446473982048283381551546066813367973314299326099354883191887569337325216353358430624370353866155256718278959681786171078550603498677749621350032207296582011029687219735131 : Int) * 21347986024949092973484809380546345298456060547351407636915853404820160256808178731105228779050121850949940138116472079114203146772380885083276131526284148736 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G019082F02LogY * q11EdgeS003G019082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G019082F02LogY) * q11EdgeS003G019082F02LogP6) / ((1 : Rat) - (q11EdgeS003G019082F02LogY ^ 2))))) + ((q11EdgeS003G019082F02LogK : Rat) * L2.lo)) = N3.frac (6446473982048283381551546066813367973314299326099354883191887569337325216353358430624370353866155256718278959681786171078550603498677749621350032207296582011029687219735131) (2035902597899350449894410074286112336965185217604771388713441219789520288163011429892084958939563927741045011340758521949215235402334297664954770233753600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (47641879965758691701954744214609055828893224956310241730872858401068303306486556594093221112851671417187025201443093351134347294551067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (277246571752585623032270251695407081798130656459109190089816277984677405932573749754613360766884699362986235559954182845639001906134816689393196513328365568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (21347986024949092973484809380546345298456060547351407636915853404820160256808178731105228779050121850949940138116472079114203146772380885083276131526284148736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-14261112448070643662626932002995803064211986986393711734108088613835913208701541161369714383643313033562706348358658862684952168108920 : Int) * 277246571752585623032270251695407081798130656459109190089816277984677405932573749754613360766884699362986235559954182845639001906134816689393196513328365568 + (9736410890872256680239206735351340547476130274977436474673124775847138954510859524812487756998450387221328977497913465380417247487130201416015625 : Int) * 47641879965758691701954744214609055828893224956310241730872858401068303306486556594093221112851671417187025201443093351134347294551067) * (21347986024949092973484809380546345298456060547351407636915853404820160256808178731105228779050121850949940138116472079114203146772380885083276131526284148736 : Int) = (-6390302595630875163361343494067712144247566958841038018296597853484971601436661316699277110715254794306602531524829772226710965471349027418578611746373020235 : Int) * 47641879965758691701954744214609055828893224956310241730872858401068303306486556594093221112851671417187025201443093351134347294551067 * 277246571752585623032270251695407081798130656459109190089816277984677405932573749754613360766884699362986235559954182845639001906134816689393196513328365568 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G019082F02LogY * q11EdgeS003G019082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082F02LogY) * q11EdgeS003G019082F02LogP6) / ((1 : Rat) - (q11EdgeS003G019082F02LogY ^ 2))))) = N3.frac (-6390302595630875163361343494067712144247566958841038018296597853484971601436661316699277110715254794306602531524829772226710965471349027418578611746373020235) (21347986024949092973484809380546345298456060547351407636915853404820160256808178731105228779050121850949940138116472079114203146772380885083276131526284148736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (21347986024949092973484809380546345298456060547351407636915853404820160256808178731105228779050121850949940138116472079114203146772380885083276131526284148736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (815076155566 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (21347986024949092973484809380546345298456060547351407636915853404820160256808178731105228779050121850949940138116472079114203146772380885083276131526284148736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6390302595630875163361343494067712144247566958841038018296597853484971601436661316699277110715254794306602531524829772226710965471349027418578611746373020235 : Int) * 815076155566 + (1 : Int) * 21347986024949092973484809380546345298456060547351407636915853404820160256808178731105228779050121850949940138116472079114203146772380885083276131526284148736) * (21347986024949092973484809380546345298456060547351407636915853404820160256808178731105228779050121850949940138116472079114203146772380885083276131526284148736 : Int) = (-6390302595604683762865613422939693941921321698014089592944492443300785571309733033286340352285138502280363215808252972795578050533979802953631039040209201739 : Int) * 21347986024949092973484809380546345298456060547351407636915853404820160256808178731105228779050121850949940138116472079114203146772380885083276131526284148736 * 815076155566 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G019082F02LogY * q11EdgeS003G019082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082F02LogY) * q11EdgeS003G019082F02LogP6) / ((1 : Rat) - (q11EdgeS003G019082F02LogY ^ 2))))) + ((q11EdgeS003G019082F02LogUp - q11EdgeS003G019082F02LogDown) / q11EdgeS003G019082F02LogDown)) = N3.frac (-6390302595604683762865613422939693941921321698014089592944492443300785571309733033286340352285138502280363215808252972795578050533979802953631039040209201739) (21347986024949092973484809380546345298456060547351407636915853404820160256808178731105228779050121850949940138116472079114203146772380885083276131526284148736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G019082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (21347986024949092973484809380546345298456060547351407636915853404820160256808178731105228779050121850949940138116472079114203146772380885083276131526284148736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2035902597899350449894410074286112336965185217604771388713441219789520288163011429892084958939563927741045011340758521949215235402334297664954770233753600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6390302595604683762865613422939693941921321698014089592944492443300785571309733033286340352285138502280363215808252972795578050533979802953631039040209201739 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 21347986024949092973484809380546345298456060547351407636915853404820160256808178731105228779050121850949940138116472079114203146772380885083276131526284148736) * (2035902597899350449894410074286112336965185217604771388713441219789520288163011429892084958939563927741045011340758521949215235402334297664954770233753600000000000000000000 : Int) = (6446473982193775809167360040241102491788666062706048552910716812999263338510642876332808266476712841505602608062438796278875738662608245930014033620459970184268096324810149 : Int) * 21347986024949092973484809380546345298456060547351407636915853404820160256808178731105228779050121850949940138116472079114203146772380885083276131526284148736 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G019082F02LogY * q11EdgeS003G019082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082F02LogY) * q11EdgeS003G019082F02LogP6) / ((1 : Rat) - (q11EdgeS003G019082F02LogY ^ 2))))) + ((q11EdgeS003G019082F02LogUp - q11EdgeS003G019082F02LogDown) / q11EdgeS003G019082F02LogDown)) + ((q11EdgeS003G019082F02LogK : Rat) * L2.hi)) = N3.frac (6446473982193775809167360040241102491788666062706048552910716812999263338510642876332808266476712841505602608062438796278875738662608245930014033620459970184268096324810149) (2035902597899350449894410074286112336965185217604771388713441219789520288163011429892084958939563927741045011340758521949215235402334297664954770233753600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2035902597899350449894410074286112336965185217604771388713441219789520288163011429892084958939563927741045011340758521949215235402334297664954770233753600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3481489295573 : Int) * 2035902597899350449894410074286112336965185217604771388713441219789520288163011429892084958939563927741045011340758521949215235402334297664954770233753600000000000000000000 ≤ (6446473982048283381551546066813367973314299326099354883191887569337325216353358430624370353866155256718278959681786171078550603498677749621350032207296582011029687219735131 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1690396119119742614664832658003889832093267906143208878303658902337869610831876687682453278082189121349405097273578830586127932422059764897801739695518180831117677382598656 rfl
  have hInt115 : (6446473982048283381551546066813367973314299326099354883191887569337325216353358430624370353866155256718278959681786171078550603498677749621350032207296582011029687219735131 : Int) * 1099511627776 < ((3481489295573 : Int)+1) * 2035902597899350449894410074286112336965185217604771388713441219789520288163011429892084958939563927741045011340758521949215235402334297664954770233753600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345506478779607835229577416282222504871917311461562510409782317451650677331134742209631680857374806391639914067179691363087302980274532767153030538235419168882322617401343 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G019082F02LogY * q11EdgeS003G019082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G019082F02LogY) * q11EdgeS003G019082F02LogP6) / ((1 : Rat) - (q11EdgeS003G019082F02LogY ^ 2))))) + ((q11EdgeS003G019082F02LogK : Rat) * L2.lo))) = N3.frac (3481489295573) 1099511627776 := root129_rdn_cert (3481489295573 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2035902597899350449894410074286112336965185217604771388713441219789520288163011429892084958939563927741045011340758521949215235402334297664954770233753600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3481489295653 : Int)-1) * 2035902597899350449894410074286112336965185217604771388713441219789520288163011429892084958939563927741045011340758521949215235402334297664954770233753600000000000000000000 < (6446473982193775809167360040241102491788666062706048552910716812999263338510642876332808266476712841505602608062438796278875738662608245930014033620459970184268096324810149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 824706802016533755741227501135529909058439205311131105670318287110320442684440518873549134349998231357283600570783045138560934104365775007216135033694057276770141155098623 rfl
  have hInt119 : (6446473982193775809167360040241102491788666062706048552910716812999263338510642876332808266476712841505602608062438796278875738662608245930014033620459970184268096324810149 : Int) * 1099511627776 ≤ (3481489295653 : Int) * 2035902597899350449894410074286112336965185217604771388713441219789520288163011429892084958939563927741045011340758521949215235402334297664954770233753600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1211195795882816694153182573150582427906746012293640283043122932679199845478570911018535824589565696383761410769975476810654301297968522657738635200059542723229858844901376 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G019082F02LogY * q11EdgeS003G019082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082F02LogY) * q11EdgeS003G019082F02LogP6) / ((1 : Rat) - (q11EdgeS003G019082F02LogY ^ 2))))) + ((q11EdgeS003G019082F02LogUp - q11EdgeS003G019082F02LogDown) / q11EdgeS003G019082F02LogDown)) + ((q11EdgeS003G019082F02LogK : Rat) * L2.hi))) = N3.frac (3481489295653) 1099511627776 := root129_rup_cert (3481489295653 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G019082F02LogPositive.lo = N3.frac (3481489295573) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G019082F02LogPositive.hi = N3.frac (3481489295653) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3481489295573 : Int) * 1099511627776 = (3481489295573 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G019082F02LogY * q11EdgeS003G019082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G019082F02LogY) * q11EdgeS003G019082F02LogP6) / ((1 : Rat) - (q11EdgeS003G019082F02LogY ^ 2))))) + ((q11EdgeS003G019082F02LogK : Rat) * L2.lo))) = q11EdgeS003G019082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3481489295653 : Int) * 1099511627776 = (3481489295653 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G019082F02LogY * q11EdgeS003G019082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082F02LogY) * q11EdgeS003G019082F02LogP6) / ((1 : Rat) - (q11EdgeS003G019082F02LogY ^ 2))))) + ((q11EdgeS003G019082F02LogUp - q11EdgeS003G019082F02LogDown) / q11EdgeS003G019082F02LogDown)) + ((q11EdgeS003G019082F02LogK : Rat) * L2.hi))) = q11EdgeS003G019082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G019082F02LogValue : QI := ⟨((3481489295573 : Rat) / 1099511627776), ((3481489295653 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G019082F02LogValue_exact : logI q11EdgeS003G019082F02LogArgument = q11EdgeS003G019082F02LogValue := by
  refine q11LogI082_exact q11EdgeS003G019082F02LogArgument q11EdgeS003G019082F02LogK q11EdgeS003G019082F02LogPositive q11EdgeS003G019082F02LogValue q11EdgeS003G019082F02LogK_exact q11EdgeS003G019082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082F02LogArgument = N3.frac (38413562925154600453328041192857476468066761) (1619333313675035703899554933184694025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1619333313675035703899554933184694025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1619333313675035703899554933184694024999999 rfl
  have hInt7 : (0 : Int) * 1619333313675035703899554933184694025000000 < (38413562925154600453328041192857476468066761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38413562925154600453328041192857476468066760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G019082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G019082F02LogPositive.lo = N3.frac (3481489295573) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G019082F02LogPositive.hi = N3.frac (3481489295653) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G019082F02LogValue.lo = N3.frac (3481489295573) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G019082F02LogValue.hi = N3.frac (3481489295653) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3481489295573 : Int) * 1099511627776 = (3481489295573 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G019082F02LogPositive.lo = q11EdgeS003G019082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3481489295653 : Int) * 1099511627776 = (3481489295653 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G019082F02LogPositive.hi = q11EdgeS003G019082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G019082F02AtanMagnitude : Rat := ((6185941652090023257181 : Rat) / 384303008175000000000)
def q11EdgeS003G019082F02AtanReduced : Rat := ((384303008175000000000 : Rat) / 6185941652090023257181)
def q11EdgeS003G019082F02AtanRatio : Rat := ((384303008175000000000 : Rat) / 6185941652090023257181)
def q11EdgeS003G019082F02AtanDown : Rat := ((68307405701 : Rat) / 1099511627776)
def q11EdgeS003G019082F02AtanUp : Rat := ((34153702851 : Rat) / 549755813888)
def q11EdgeS003G019082F02AtanIndex : Nat := 0
theorem q11EdgeS003G019082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G019082F02AtanArgument = q11EdgeS003G019082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G019082F02AtanArgument = N3.frac (6185941652090023257181) (384303008175000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (384303008175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384303008174999999999 rfl
  have hInt5 : (0 : Int) * 384303008175000000000 ≤ (6185941652090023257181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6185941652090023257181 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G019082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G019082F02AtanMagnitude = N3.frac (6185941652090023257181) (384303008175000000000) := rfl
  have hInt8 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6185941652090023257181 : Int) * 384303008175000000000 = (6185941652090023257181 : Int) * 384303008175000000000 := rfl
  have hBridge11 : q11EdgeS003G019082F02AtanArgument = q11EdgeS003G019082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G019082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G019082F02AtanMagnitude = q11EdgeS003G019082F02AtanReduced := by
  have hBridge1 : q11EdgeS003G019082F02AtanMagnitude = N3.frac (6185941652090023257181) (384303008175000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (384303008175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384303008174999999999 rfl
  have hInt5 : (1 : Int) * 384303008175000000000 < (6185941652090023257181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5801638643915023257180 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G019082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6185941652090023257181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6185941652090023257181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 384303008175000000000 * (6185941652090023257181 : Int) = (384303008175000000000 : Int) * 1 * (6185941652090023257181 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G019082F02AtanMagnitude) = N3.frac (384303008175000000000) (6185941652090023257181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G019082F02AtanReduced = N3.frac (384303008175000000000) (6185941652090023257181) := rfl
  have hInt14 : (6185941652090023257181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6185941652090023257181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (384303008175000000000 : Int) * 6185941652090023257181 = (384303008175000000000 : Int) * 6185941652090023257181 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G019082F02AtanMagnitude) = q11EdgeS003G019082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G019082F02AtanIndex_exact : atIdx q11EdgeS003G019082F02AtanReduced = q11EdgeS003G019082F02AtanIndex := by
  have hBridge1 : q11EdgeS003G019082F02AtanReduced = N3.frac (384303008175000000000) (6185941652090023257181) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (6185941652090023257181 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6185941652090023257180 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (384303008175000000000 : Int) * 8 < (1 : Int) * 6185941652090023257181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3111517586690023257180 rfl
  have hBridge13 : q11EdgeS003G019082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G019082F02AtanIndex]
theorem q11EdgeS003G019082F02AtanRatio_exact : (q11EdgeS003G019082F02AtanReduced - (q11EdgeS003G019082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G019082F02AtanReduced * ((q11EdgeS003G019082F02AtanIndex : Rat) / 4)) = q11EdgeS003G019082F02AtanRatio := by
  have hBridge1 : q11EdgeS003G019082F02AtanReduced = N3.frac (384303008175000000000) (6185941652090023257181) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G019082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G019082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G019082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G019082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6185941652090023257181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6185941652090023257181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((384303008175000000000 : Int) * 1 - (0 : Int) * 6185941652090023257181) * (6185941652090023257181 : Int) = (384303008175000000000 : Int) * 6185941652090023257181 * 1 := rfl
  have hBridge16 : (q11EdgeS003G019082F02AtanReduced - ((q11EdgeS003G019082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (384303008175000000000) (6185941652090023257181) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6185941652090023257181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (384303008175000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6185941652090023257181 * 1 := rfl
  have hBridge22 : (q11EdgeS003G019082F02AtanReduced * ((q11EdgeS003G019082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G019082F02AtanReduced * ((q11EdgeS003G019082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6185941652090023257181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6185941652090023257181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (384303008175000000000 : Int) * 1 * (6185941652090023257181 : Int) = (384303008175000000000 : Int) * 6185941652090023257181 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G019082F02AtanReduced - ((q11EdgeS003G019082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G019082F02AtanReduced * ((q11EdgeS003G019082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (384303008175000000000) (6185941652090023257181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G019082F02AtanRatio = N3.frac (384303008175000000000) (6185941652090023257181) := rfl
  have hInt35 : (6185941652090023257181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6185941652090023257181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (384303008175000000000 : Int) * 6185941652090023257181 = (384303008175000000000 : Int) * 6185941652090023257181 := rfl
  have hBridge38 : ((q11EdgeS003G019082F02AtanReduced - ((q11EdgeS003G019082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G019082F02AtanReduced * ((q11EdgeS003G019082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G019082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G019082F02AtanDown_exact : rdn q11EdgeS003G019082F02AtanRatio = q11EdgeS003G019082F02AtanDown := by
  have hBridge1 : q11EdgeS003G019082F02AtanRatio = N3.frac (384303008175000000000) (6185941652090023257181) := rfl
  have hInt2 : 0 < (6185941652090023257181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (68307405701 : Int) * 6185941652090023257181 ≤ (384303008175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5680271866011971411119 rfl
  have hInt4 : (384303008175000000000 : Int) * 1099511627776 < ((68307405701 : Int)+1) * 6185941652090023257181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 505669786078051846061 rfl
  have hBridge5 : (rdn q11EdgeS003G019082F02AtanRatio) = N3.frac (68307405701) 1099511627776 := root129_rdn_cert (68307405701 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G019082F02AtanDown = N3.frac (68307405701) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (68307405701 : Int) * 1099511627776 = (68307405701 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G019082F02AtanRatio) = q11EdgeS003G019082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G019082F02AtanUp_exact : rup q11EdgeS003G019082F02AtanRatio = q11EdgeS003G019082F02AtanUp := by
  have hBridge1 : q11EdgeS003G019082F02AtanRatio = N3.frac (384303008175000000000) (6185941652090023257181) := rfl
  have hInt2 : 0 < (6185941652090023257181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((68307405702 : Int)-1) * 6185941652090023257181 < (384303008175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5680271866011971411118 rfl
  have hInt4 : (384303008175000000000 : Int) * 1099511627776 ≤ (68307405702 : Int) * 6185941652090023257181 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 505669786078051846062 rfl
  have hBridge5 : (rup q11EdgeS003G019082F02AtanRatio) = N3.frac (68307405702) 1099511627776 := root129_rup_cert (68307405702 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G019082F02AtanUp = N3.frac (34153702851) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (68307405702 : Int) * 549755813888 = (34153702851 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G019082F02AtanRatio) = q11EdgeS003G019082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G019082F02AtanH0 : Rat := ((8936011327982242882915916374399284404732652036370684692505896545033547925918638305302856304727505298428400966881736046097053 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G019082F02AtanH1 : Rat := ((2461367682450962848067302147007910466093274256349344329694240612920607422215826794808922521936768987 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G019082F02AtanH2 : Rat := ((1221059601389167843071955601788032446339800230418937917092904894744831546093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G019082F02AtanH3 : Rat := ((144255697512595383486159749111667453538048777462735 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G019082F02AtanH4 : Rat := ((13256190900698511856055327 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G019082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G019082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G019082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G019082F02AtanP1 : Rat := ((4665901673601007301401 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G019082F02AtanP2 : Rat := ((21770638427712680875545492064083312456562801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G019082F02AtanP3 : Rat := ((101579658275226999911739324155413248921703485991821970061091784201 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G019082F02AtanP4 : Rat := ((473960697550200069640185302264279706540958231559569079682043396291641056603415256965601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G019082F02AtanP5 : Rat := ((2211454011920579346223638405447003408468844297002144283073790474973916042643974947192477504019559824896107001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G019082F02AtanP6 : Rat := ((10318426975311893122550922946132591294704809191404722915307892249512878149450233356130064059043730797724528487833598036861553208401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G019082F02AtanH6_exact : hsum (-q11EdgeS003G019082F02AtanDown ^ 2) 6 0 = q11EdgeS003G019082F02AtanH6 := by
  have hBridge1 : q11EdgeS003G019082F02AtanDown = N3.frac (68307405701) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68307405701 : Int) * (68307405701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4665901673601007301401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082F02AtanDown * q11EdgeS003G019082F02AtanDown) = N3.frac (4665901673601007301401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F02AtanDown ^ 2) = (q11EdgeS003G019082F02AtanDown * q11EdgeS003G019082F02AtanDown) := pow_two q11EdgeS003G019082F02AtanDown
  have hBridge8 : (q11EdgeS003G019082F02AtanDown ^ 2) = N3.frac (4665901673601007301401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082F02AtanDown ^ 2)) = N3.frac (-4665901673601007301401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4665901673601007301401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G019082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G019082F02AtanH5_exact : hsum (-q11EdgeS003G019082F02AtanDown ^ 2) 5 1 = q11EdgeS003G019082F02AtanH5 := by
  have hBridge1 : q11EdgeS003G019082F02AtanDown = N3.frac (68307405701) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68307405701 : Int) * (68307405701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4665901673601007301401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082F02AtanDown * q11EdgeS003G019082F02AtanDown) = N3.frac (4665901673601007301401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F02AtanDown ^ 2) = (q11EdgeS003G019082F02AtanDown * q11EdgeS003G019082F02AtanDown) := pow_two q11EdgeS003G019082F02AtanDown
  have hBridge8 : (q11EdgeS003G019082F02AtanDown ^ 2) = N3.frac (4665901673601007301401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082F02AtanDown ^ 2)) = N3.frac (-4665901673601007301401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4665901673601007301401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4665901673601007301401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G019082F02AtanDown ^ 2)) * q11EdgeS003G019082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G019082F02AtanDown ^ 2)) * q11EdgeS003G019082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G019082F02AtanDown ^ 2)) * q11EdgeS003G019082F02AtanH6)) = q11EdgeS003G019082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082F02AtanDown ^ 2) 5 0 q11EdgeS003G019082F02AtanH6 q11EdgeS003G019082F02AtanH5 q11EdgeS003G019082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3c129d4db280cecf : q11EdgeS003G019082F02AtanH4 = N3.frac (13256190900698511856055327) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G019082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F02AtanH4_exact : hsum (-q11EdgeS003G019082F02AtanDown ^ 2) 4 2 = q11EdgeS003G019082F02AtanH4 := by
  have hBridge1 : q11EdgeS003G019082F02AtanDown = N3.frac (68307405701) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68307405701 : Int) * (68307405701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4665901673601007301401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082F02AtanDown * q11EdgeS003G019082F02AtanDown) = N3.frac (4665901673601007301401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F02AtanDown ^ 2) = (q11EdgeS003G019082F02AtanDown * q11EdgeS003G019082F02AtanDown) := pow_two q11EdgeS003G019082F02AtanDown
  have hBridge8 : (q11EdgeS003G019082F02AtanDown ^ 2) = N3.frac (4665901673601007301401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082F02AtanDown ^ 2)) = N3.frac (-4665901673601007301401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4665901673601007301401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082F02AtanH4 = N3.frac (13256190900698511856055327) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3c129d4db280cecf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4665901673601007301401 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4665901673601007301401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G019082F02AtanDown ^ 2)) * q11EdgeS003G019082F02AtanH5) = N3.frac (-4665901673601007301401) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4665901673601007301401 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13256190900698511856055327 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G019082F02AtanDown ^ 2)) * q11EdgeS003G019082F02AtanH5)) = N3.frac (13256190900698511856055327) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13256190900698511856055327 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13256190900698511856055327 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G019082F02AtanDown ^ 2)) * q11EdgeS003G019082F02AtanH5)) = q11EdgeS003G019082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082F02AtanDown ^ 2) 4 1 q11EdgeS003G019082F02AtanH5 q11EdgeS003G019082F02AtanH4 q11EdgeS003G019082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d426f42af45afa9d : q11EdgeS003G019082F02AtanH3 = N3.frac (144255697512595383486159749111667453538048777462735) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G019082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F02AtanH3_exact : hsum (-q11EdgeS003G019082F02AtanDown ^ 2) 3 3 = q11EdgeS003G019082F02AtanH3 := by
  have hBridge1 : q11EdgeS003G019082F02AtanDown = N3.frac (68307405701) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68307405701 : Int) * (68307405701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4665901673601007301401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082F02AtanDown * q11EdgeS003G019082F02AtanDown) = N3.frac (4665901673601007301401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F02AtanDown ^ 2) = (q11EdgeS003G019082F02AtanDown * q11EdgeS003G019082F02AtanDown) := pow_two q11EdgeS003G019082F02AtanDown
  have hBridge8 : (q11EdgeS003G019082F02AtanDown ^ 2) = N3.frac (4665901673601007301401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082F02AtanDown ^ 2)) = N3.frac (-4665901673601007301401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4665901673601007301401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082F02AtanH3 = N3.frac (144255697512595383486159749111667453538048777462735) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d426f42af45afa9d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082F02AtanH4 = N3.frac (13256190900698511856055327) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3c129d4db280cecf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4665901673601007301401 : Int) * (13256190900698511856055327 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-61852083309143630857864189606366486841220613127 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082F02AtanDown ^ 2)) * q11EdgeS003G019082F02AtanH4) = N3.frac (-61852083309143630857864189606366486841220613127) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-61852083309143630857864189606366486841220613127 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144255697512595383486159749111667453538048777462735 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G019082F02AtanDown ^ 2)) * q11EdgeS003G019082F02AtanH4)) = N3.frac (144255697512595383486159749111667453538048777462735) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144255697512595383486159749111667453538048777462735 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144255697512595383486159749111667453538048777462735 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G019082F02AtanDown ^ 2)) * q11EdgeS003G019082F02AtanH4)) = q11EdgeS003G019082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082F02AtanDown ^ 2) 3 2 q11EdgeS003G019082F02AtanH4 q11EdgeS003G019082F02AtanH3 q11EdgeS003G019082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_33c52691ac6ba806 : q11EdgeS003G019082F02AtanH2 = N3.frac (1221059601389167843071955601788032446339800230418937917092904894744831546093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G019082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F02AtanH2_exact : hsum (-q11EdgeS003G019082F02AtanDown ^ 2) 2 4 = q11EdgeS003G019082F02AtanH2 := by
  have hBridge1 : q11EdgeS003G019082F02AtanDown = N3.frac (68307405701) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68307405701 : Int) * (68307405701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4665901673601007301401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082F02AtanDown * q11EdgeS003G019082F02AtanDown) = N3.frac (4665901673601007301401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F02AtanDown ^ 2) = (q11EdgeS003G019082F02AtanDown * q11EdgeS003G019082F02AtanDown) := pow_two q11EdgeS003G019082F02AtanDown
  have hBridge8 : (q11EdgeS003G019082F02AtanDown ^ 2) = N3.frac (4665901673601007301401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082F02AtanDown ^ 2)) = N3.frac (-4665901673601007301401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4665901673601007301401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082F02AtanH2 = N3.frac (1221059601389167843071955601788032446339800230418937917092904894744831546093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_33c52691ac6ba806
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082F02AtanH3 = N3.frac (144255697512595383486159749111667453538048777462735) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d426f42af45afa9d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4665901673601007301401 : Int) * (144255697512595383486159749111667453538048777462735 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-673082900450499465853913245362017025729222023173204177073640550190791735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082F02AtanDown ^ 2)) * q11EdgeS003G019082F02AtanH3) = N3.frac (-673082900450499465853913245362017025729222023173204177073640550190791735) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-673082900450499465853913245362017025729222023173204177073640550190791735 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221059601389167843071955601788032446339800230418937917092904894744831546093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G019082F02AtanDown ^ 2)) * q11EdgeS003G019082F02AtanH3)) = N3.frac (1221059601389167843071955601788032446339800230418937917092904894744831546093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221059601389167843071955601788032446339800230418937917092904894744831546093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221059601389167843071955601788032446339800230418937917092904894744831546093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G019082F02AtanDown ^ 2)) * q11EdgeS003G019082F02AtanH3)) = q11EdgeS003G019082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082F02AtanDown ^ 2) 2 3 q11EdgeS003G019082F02AtanH3 q11EdgeS003G019082F02AtanH2 q11EdgeS003G019082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_03ee67db2f35076d : q11EdgeS003G019082F02AtanH1 = N3.frac (2461367682450962848067302147007910466093274256349344329694240612920607422215826794808922521936768987) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G019082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F02AtanH1_exact : hsum (-q11EdgeS003G019082F02AtanDown ^ 2) 1 5 = q11EdgeS003G019082F02AtanH1 := by
  have hBridge1 : q11EdgeS003G019082F02AtanDown = N3.frac (68307405701) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68307405701 : Int) * (68307405701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4665901673601007301401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082F02AtanDown * q11EdgeS003G019082F02AtanDown) = N3.frac (4665901673601007301401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F02AtanDown ^ 2) = (q11EdgeS003G019082F02AtanDown * q11EdgeS003G019082F02AtanDown) := pow_two q11EdgeS003G019082F02AtanDown
  have hBridge8 : (q11EdgeS003G019082F02AtanDown ^ 2) = N3.frac (4665901673601007301401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082F02AtanDown ^ 2)) = N3.frac (-4665901673601007301401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4665901673601007301401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082F02AtanH1 = N3.frac (2461367682450962848067302147007910466093274256349344329694240612920607422215826794808922521936768987) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_03ee67db2f35076d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082F02AtanH2 = N3.frac (1221059601389167843071955601788032446339800230418937917092904894744831546093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_33c52691ac6ba806
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4665901673601007301401 : Int) * (1221059601389167843071955601788032446339800230418937917092904894744831546093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-5697344037688297098947923617922226272849466972589619594592444114056361060813040467598688474976293 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082F02AtanDown ^ 2)) * q11EdgeS003G019082F02AtanH2) = N3.frac (-5697344037688297098947923617922226272849466972589619594592444114056361060813040467598688474976293) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-5697344037688297098947923617922226272849466972589619594592444114056361060813040467598688474976293 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2461367682450962848067302147007910466093274256349344329694240612920607422215826794808922521936768987 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G019082F02AtanDown ^ 2)) * q11EdgeS003G019082F02AtanH2)) = N3.frac (2461367682450962848067302147007910466093274256349344329694240612920607422215826794808922521936768987) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2461367682450962848067302147007910466093274256349344329694240612920607422215826794808922521936768987 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2461367682450962848067302147007910466093274256349344329694240612920607422215826794808922521936768987 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G019082F02AtanDown ^ 2)) * q11EdgeS003G019082F02AtanH2)) = q11EdgeS003G019082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082F02AtanDown ^ 2) 1 4 q11EdgeS003G019082F02AtanH2 q11EdgeS003G019082F02AtanH1 q11EdgeS003G019082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0c6b9236d8f08293 : q11EdgeS003G019082F02AtanH0 = N3.frac (8936011327982242882915916374399284404732652036370684692505896545033547925918638305302856304727505298428400966881736046097053) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G019082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F02AtanH0_exact : hsum (-q11EdgeS003G019082F02AtanDown ^ 2) 0 6 = q11EdgeS003G019082F02AtanH0 := by
  have hBridge1 : q11EdgeS003G019082F02AtanDown = N3.frac (68307405701) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68307405701 : Int) * (68307405701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4665901673601007301401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082F02AtanDown * q11EdgeS003G019082F02AtanDown) = N3.frac (4665901673601007301401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F02AtanDown ^ 2) = (q11EdgeS003G019082F02AtanDown * q11EdgeS003G019082F02AtanDown) := pow_two q11EdgeS003G019082F02AtanDown
  have hBridge8 : (q11EdgeS003G019082F02AtanDown ^ 2) = N3.frac (4665901673601007301401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082F02AtanDown ^ 2)) = N3.frac (-4665901673601007301401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4665901673601007301401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082F02AtanH0 = N3.frac (8936011327982242882915916374399284404732652036370684692505896545033547925918638305302856304727505298428400966881736046097053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0c6b9236d8f08293
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082F02AtanH1 = N3.frac (2461367682450962848067302147007910466093274256349344329694240612920607422215826794808922521936768987) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_03ee67db2f35076d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4665901673601007301401 : Int) * (2461367682450962848067302147007910466093274256349344329694240612920607422215826794808922521936768987 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-11484499588895380241843556591151739819778535782574779452338125379796084369716434088864844388172287497003524003834018450787 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082F02AtanDown ^ 2)) * q11EdgeS003G019082F02AtanH1) = N3.frac (-11484499588895380241843556591151739819778535782574779452338125379796084369716434088864844388172287497003524003834018450787) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-11484499588895380241843556591151739819778535782574779452338125379796084369716434088864844388172287497003524003834018450787 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8936011327982242882915916374399284404732652036370684692505896545033547925918638305302856304727505298428400966881736046097053 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G019082F02AtanDown ^ 2)) * q11EdgeS003G019082F02AtanH1)) = N3.frac (8936011327982242882915916374399284404732652036370684692505896545033547925918638305302856304727505298428400966881736046097053) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8936011327982242882915916374399284404732652036370684692505896545033547925918638305302856304727505298428400966881736046097053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8936011327982242882915916374399284404732652036370684692505896545033547925918638305302856304727505298428400966881736046097053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G019082F02AtanDown ^ 2)) * q11EdgeS003G019082F02AtanH1)) = q11EdgeS003G019082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082F02AtanDown ^ 2) 0 5 q11EdgeS003G019082F02AtanH1 q11EdgeS003G019082F02AtanH0 q11EdgeS003G019082F02AtanH1_exact hBridge33
theorem q11EdgeS003G019082F02AtanP0_exact : (q11EdgeS003G019082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G019082F02AtanP0 := by
  have hBridge1 : q11EdgeS003G019082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G019082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1ad793efa86d0407 : q11EdgeS003G019082F02AtanP1 = N3.frac (4665901673601007301401) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G019082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F02AtanP1_exact : (q11EdgeS003G019082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G019082F02AtanP1 := by
  have hBridge1 : q11EdgeS003G019082F02AtanP1 = N3.frac (4665901673601007301401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1ad793efa86d0407
  have hBridge2 : q11EdgeS003G019082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G019082F02AtanDown = N3.frac (68307405701) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68307405701 : Int) * (68307405701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4665901673601007301401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G019082F02AtanDown * q11EdgeS003G019082F02AtanDown) = N3.frac (4665901673601007301401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F02AtanDown ^ 2) = (q11EdgeS003G019082F02AtanDown * q11EdgeS003G019082F02AtanDown) := pow_two q11EdgeS003G019082F02AtanDown
  have hBridge10 : (q11EdgeS003G019082F02AtanDown ^ 2) = N3.frac (4665901673601007301401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4665901673601007301401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4665901673601007301401 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082F02AtanP0 * (q11EdgeS003G019082F02AtanDown ^ 2)) = N3.frac (4665901673601007301401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4665901673601007301401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4665901673601007301401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082F02AtanP0 * (q11EdgeS003G019082F02AtanDown ^ 2)) = q11EdgeS003G019082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F02AtanDown ^ 2) 0 q11EdgeS003G019082F02AtanP0 q11EdgeS003G019082F02AtanP1 q11EdgeS003G019082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_def126a0325a419f : q11EdgeS003G019082F02AtanP2 = N3.frac (21770638427712680875545492064083312456562801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G019082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F02AtanP2_exact : (q11EdgeS003G019082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G019082F02AtanP2 := by
  have hBridge1 : q11EdgeS003G019082F02AtanP2 = N3.frac (21770638427712680875545492064083312456562801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_def126a0325a419f
  have hBridge2 : q11EdgeS003G019082F02AtanP1 = N3.frac (4665901673601007301401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1ad793efa86d0407
  have hBridge3 : q11EdgeS003G019082F02AtanDown = N3.frac (68307405701) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68307405701 : Int) * (68307405701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4665901673601007301401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G019082F02AtanDown * q11EdgeS003G019082F02AtanDown) = N3.frac (4665901673601007301401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F02AtanDown ^ 2) = (q11EdgeS003G019082F02AtanDown * q11EdgeS003G019082F02AtanDown) := pow_two q11EdgeS003G019082F02AtanDown
  have hBridge10 : (q11EdgeS003G019082F02AtanDown ^ 2) = N3.frac (4665901673601007301401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4665901673601007301401 : Int) * (4665901673601007301401 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (21770638427712680875545492064083312456562801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082F02AtanP1 * (q11EdgeS003G019082F02AtanDown ^ 2)) = N3.frac (21770638427712680875545492064083312456562801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21770638427712680875545492064083312456562801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (21770638427712680875545492064083312456562801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082F02AtanP1 * (q11EdgeS003G019082F02AtanDown ^ 2)) = q11EdgeS003G019082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F02AtanDown ^ 2) 1 q11EdgeS003G019082F02AtanP1 q11EdgeS003G019082F02AtanP2 q11EdgeS003G019082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_62cea72def50fecf : q11EdgeS003G019082F02AtanP3 = N3.frac (101579658275226999911739324155413248921703485991821970061091784201) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G019082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F02AtanP3_exact : (q11EdgeS003G019082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G019082F02AtanP3 := by
  have hBridge1 : q11EdgeS003G019082F02AtanP3 = N3.frac (101579658275226999911739324155413248921703485991821970061091784201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_62cea72def50fecf
  have hBridge2 : q11EdgeS003G019082F02AtanP2 = N3.frac (21770638427712680875545492064083312456562801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_def126a0325a419f
  have hBridge3 : q11EdgeS003G019082F02AtanDown = N3.frac (68307405701) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68307405701 : Int) * (68307405701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4665901673601007301401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G019082F02AtanDown * q11EdgeS003G019082F02AtanDown) = N3.frac (4665901673601007301401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F02AtanDown ^ 2) = (q11EdgeS003G019082F02AtanDown * q11EdgeS003G019082F02AtanDown) := pow_two q11EdgeS003G019082F02AtanDown
  have hBridge10 : (q11EdgeS003G019082F02AtanDown ^ 2) = N3.frac (4665901673601007301401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21770638427712680875545492064083312456562801 : Int) * (4665901673601007301401 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (101579658275226999911739324155413248921703485991821970061091784201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082F02AtanP2 * (q11EdgeS003G019082F02AtanDown ^ 2)) = N3.frac (101579658275226999911739324155413248921703485991821970061091784201) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (101579658275226999911739324155413248921703485991821970061091784201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (101579658275226999911739324155413248921703485991821970061091784201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082F02AtanP2 * (q11EdgeS003G019082F02AtanDown ^ 2)) = q11EdgeS003G019082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F02AtanDown ^ 2) 2 q11EdgeS003G019082F02AtanP2 q11EdgeS003G019082F02AtanP3 q11EdgeS003G019082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c7dffae54ee8d319 : q11EdgeS003G019082F02AtanP4 = N3.frac (473960697550200069640185302264279706540958231559569079682043396291641056603415256965601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G019082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F02AtanP4_exact : (q11EdgeS003G019082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G019082F02AtanP4 := by
  have hBridge1 : q11EdgeS003G019082F02AtanP4 = N3.frac (473960697550200069640185302264279706540958231559569079682043396291641056603415256965601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c7dffae54ee8d319
  have hBridge2 : q11EdgeS003G019082F02AtanP3 = N3.frac (101579658275226999911739324155413248921703485991821970061091784201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_62cea72def50fecf
  have hBridge3 : q11EdgeS003G019082F02AtanDown = N3.frac (68307405701) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68307405701 : Int) * (68307405701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4665901673601007301401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G019082F02AtanDown * q11EdgeS003G019082F02AtanDown) = N3.frac (4665901673601007301401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F02AtanDown ^ 2) = (q11EdgeS003G019082F02AtanDown * q11EdgeS003G019082F02AtanDown) := pow_two q11EdgeS003G019082F02AtanDown
  have hBridge10 : (q11EdgeS003G019082F02AtanDown ^ 2) = N3.frac (4665901673601007301401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (101579658275226999911739324155413248921703485991821970061091784201 : Int) * (4665901673601007301401 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (473960697550200069640185302264279706540958231559569079682043396291641056603415256965601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082F02AtanP3 * (q11EdgeS003G019082F02AtanDown ^ 2)) = N3.frac (473960697550200069640185302264279706540958231559569079682043396291641056603415256965601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (473960697550200069640185302264279706540958231559569079682043396291641056603415256965601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (473960697550200069640185302264279706540958231559569079682043396291641056603415256965601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082F02AtanP3 * (q11EdgeS003G019082F02AtanDown ^ 2)) = q11EdgeS003G019082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F02AtanDown ^ 2) 3 q11EdgeS003G019082F02AtanP3 q11EdgeS003G019082F02AtanP4 q11EdgeS003G019082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7435dfaa0b6d3a7c : q11EdgeS003G019082F02AtanP5 = N3.frac (2211454011920579346223638405447003408468844297002144283073790474973916042643974947192477504019559824896107001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G019082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F02AtanP5_exact : (q11EdgeS003G019082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G019082F02AtanP5 := by
  have hBridge1 : q11EdgeS003G019082F02AtanP5 = N3.frac (2211454011920579346223638405447003408468844297002144283073790474973916042643974947192477504019559824896107001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7435dfaa0b6d3a7c
  have hBridge2 : q11EdgeS003G019082F02AtanP4 = N3.frac (473960697550200069640185302264279706540958231559569079682043396291641056603415256965601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c7dffae54ee8d319
  have hBridge3 : q11EdgeS003G019082F02AtanDown = N3.frac (68307405701) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68307405701 : Int) * (68307405701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4665901673601007301401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G019082F02AtanDown * q11EdgeS003G019082F02AtanDown) = N3.frac (4665901673601007301401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F02AtanDown ^ 2) = (q11EdgeS003G019082F02AtanDown * q11EdgeS003G019082F02AtanDown) := pow_two q11EdgeS003G019082F02AtanDown
  have hBridge10 : (q11EdgeS003G019082F02AtanDown ^ 2) = N3.frac (4665901673601007301401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (473960697550200069640185302264279706540958231559569079682043396291641056603415256965601 : Int) * (4665901673601007301401 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2211454011920579346223638405447003408468844297002144283073790474973916042643974947192477504019559824896107001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082F02AtanP4 * (q11EdgeS003G019082F02AtanDown ^ 2)) = N3.frac (2211454011920579346223638405447003408468844297002144283073790474973916042643974947192477504019559824896107001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2211454011920579346223638405447003408468844297002144283073790474973916042643974947192477504019559824896107001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2211454011920579346223638405447003408468844297002144283073790474973916042643974947192477504019559824896107001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082F02AtanP4 * (q11EdgeS003G019082F02AtanDown ^ 2)) = q11EdgeS003G019082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F02AtanDown ^ 2) 4 q11EdgeS003G019082F02AtanP4 q11EdgeS003G019082F02AtanP5 q11EdgeS003G019082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8c9ad3bf6b50da77 : q11EdgeS003G019082F02AtanP6 = N3.frac (10318426975311893122550922946132591294704809191404722915307892249512878149450233356130064059043730797724528487833598036861553208401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G019082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F02AtanP6_exact : (q11EdgeS003G019082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G019082F02AtanP6 := by
  have hBridge1 : q11EdgeS003G019082F02AtanP6 = N3.frac (10318426975311893122550922946132591294704809191404722915307892249512878149450233356130064059043730797724528487833598036861553208401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8c9ad3bf6b50da77
  have hBridge2 : q11EdgeS003G019082F02AtanP5 = N3.frac (2211454011920579346223638405447003408468844297002144283073790474973916042643974947192477504019559824896107001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7435dfaa0b6d3a7c
  have hBridge3 : q11EdgeS003G019082F02AtanDown = N3.frac (68307405701) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68307405701 : Int) * (68307405701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4665901673601007301401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G019082F02AtanDown * q11EdgeS003G019082F02AtanDown) = N3.frac (4665901673601007301401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F02AtanDown ^ 2) = (q11EdgeS003G019082F02AtanDown * q11EdgeS003G019082F02AtanDown) := pow_two q11EdgeS003G019082F02AtanDown
  have hBridge10 : (q11EdgeS003G019082F02AtanDown ^ 2) = N3.frac (4665901673601007301401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2211454011920579346223638405447003408468844297002144283073790474973916042643974947192477504019559824896107001 : Int) * (4665901673601007301401 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (10318426975311893122550922946132591294704809191404722915307892249512878149450233356130064059043730797724528487833598036861553208401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082F02AtanP5 * (q11EdgeS003G019082F02AtanDown ^ 2)) = N3.frac (10318426975311893122550922946132591294704809191404722915307892249512878149450233356130064059043730797724528487833598036861553208401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10318426975311893122550922946132591294704809191404722915307892249512878149450233356130064059043730797724528487833598036861553208401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (10318426975311893122550922946132591294704809191404722915307892249512878149450233356130064059043730797724528487833598036861553208401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082F02AtanP5 * (q11EdgeS003G019082F02AtanDown ^ 2)) = q11EdgeS003G019082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F02AtanDown ^ 2) 5 q11EdgeS003G019082F02AtanP5 q11EdgeS003G019082F02AtanP6 q11EdgeS003G019082F02AtanP5_exact hBridge19
def q11EdgeS003G019082F02AtanSeries : QI := ⟨((9593001388401249937943145126355952872757945690583816731967901610957659538275986923485508209272663430394938526190587910674556189418177758256891953576758130236099 : Rat) / (45045 * 2 ^ 520)), ((9593001388541873985829223755907073029766586461167004100652468734865970189075990151121578085850118385260203481268720581315223898401155331764091176838367835333949 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G019082F02AtanShifted : QI := ⟨((9593001388401249937943145126355952872757945690583816731967901610957659538275986923485508209272663430394938526190587910674556189418177758256891953576758130236099 : Rat) / (45045 * 2 ^ 520)), ((9593001388541873985829223755907073029766586461167004100652468734865970189075990151121578085850118385260203481268720581315223898401155331764091176838367835333949 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G019082F02AtanPositive : QI := ⟨((4449302614862061811496813426273704671744647654759365732631395791528028332931285611147606617284840629758162172578936147345119117734868718814313912796480438258515156401263186807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4449302614864744002366319130315234869718605480883933541972145940427978334289612279771218102924752729539864532781956638405624955935429302150817983519732311191887529844121562249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G019082F02AtanValue : QI := ⟨((1658889095999 : Rat) / 1099511627776), ((1658889096001 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_27749998fb4c5f3b : q11EdgeS003G019082F02AtanSeries.lo = N3.frac (9593001388401249937943145126355952872757945690583816731967901610957659538275986923485508209272663430394938526190587910674556189418177758256891953576758130236099) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G019082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_41f1e0e227d6dbd3 : q11EdgeS003G019082F02AtanSeries.hi = N3.frac (9593001388541873985829223755907073029766586461167004100652468734865970189075990151121578085850118385260203481268720581315223898401155331764091176838367835333949) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G019082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F02AtanSeries_exact : atser q11EdgeS003G019082F02AtanRatio = q11EdgeS003G019082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G019082F02AtanRatio q11EdgeS003G019082F02AtanDown q11EdgeS003G019082F02AtanUp q11EdgeS003G019082F02AtanH0 q11EdgeS003G019082F02AtanP6 q11EdgeS003G019082F02AtanSeries
    q11EdgeS003G019082F02AtanDown_exact q11EdgeS003G019082F02AtanUp_exact q11EdgeS003G019082F02AtanH0_exact q11EdgeS003G019082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082F02AtanDown = N3.frac (68307405701) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G019082F02AtanUp = N3.frac (34153702851) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G019082F02AtanH0 = N3.frac (8936011327982242882915916374399284404732652036370684692505896545033547925918638305302856304727505298428400966881736046097053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0c6b9236d8f08293
  have hBridge7 : q11EdgeS003G019082F02AtanP6 = N3.frac (10318426975311893122550922946132591294704809191404722915307892249512878149450233356130064059043730797724528487833598036861553208401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8c9ad3bf6b50da77
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (68307405701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68307405701 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G019082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (68307405701 : Int) * (8936011327982242882915916374399284404732652036370684692505896545033547925918638305302856304727505298428400966881736046097053 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (610395751129214838327257341656280929998155547090036166914150709636340774831151519837801305281127388673375862545491408987947036891499153 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G019082F02AtanDown * q11EdgeS003G019082F02AtanH0) = N3.frac (610395751129214838327257341656280929998155547090036166914150709636340774831151519837801305281127388673375862545491408987947036891499153) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (68307405701 : Int) * (10318426975311893122550922946132591294704809191404722915307892249512878149450233356130064059043730797724528487833598036861553208401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (704824977598771794532437605713469082505822254473076170263427659214669687378675199966299101004218937700797735057381623682459267775245308494101 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G019082F02AtanDown * q11EdgeS003G019082F02AtanP6) = N3.frac (704824977598771794532437605713469082505822254473076170263427659214669687378675199966299101004218937700797735057381623682459267775245308494101) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (704824977598771794532437605713469082505822254473076170263427659214669687378675199966299101004218937700797735057381623682459267775245308494101 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (704824977598771794532437605713469082505822254473076170263427659214669687378675199966299101004218937700797735057381623682459267775245308494101 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G019082F02AtanDown * q11EdgeS003G019082F02AtanP6) / (13 : Rat)) = N3.frac (704824977598771794532437605713469082505822254473076170263427659214669687378675199966299101004218937700797735057381623682459267775245308494101) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((610395751129214838327257341656280929998155547090036166914150709636340774831151519837801305281127388673375862545491408987947036891499153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (704824977598771794532437605713469082505822254473076170263427659214669687378675199966299101004218937700797735057381623682459267775245308494101 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9593001388401249937943145126355952872757945690583816731967901610957659538275986923485508209272663430394938526190587910674556189418177758256891953576758130236099 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G019082F02AtanDown * q11EdgeS003G019082F02AtanH0) - ((q11EdgeS003G019082F02AtanDown * q11EdgeS003G019082F02AtanP6) / (13 : Rat))) = N3.frac (9593001388401249937943145126355952872757945690583816731967901610957659538275986923485508209272663430394938526190587910674556189418177758256891953576758130236099) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((610395751129214838327257341656280929998155547090036166914150709636340774831151519837801305281127388673375862545491408987947036891499153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (704824977598771794532437605713469082505822254473076170263427659214669687378675199966299101004218937700797735057381623682459267775245308494101 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9593001388401254822380239885844488982550553284924558497316125109375519463829665281146441743491799196847708485427826177202860137072829877699617636026745994356029 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G019082F02AtanDown * q11EdgeS003G019082F02AtanH0) + ((q11EdgeS003G019082F02AtanDown * q11EdgeS003G019082F02AtanP6) / (13 : Rat))) = N3.frac (9593001388401254822380239885844488982550553284924558497316125109375519463829665281146441743491799196847708485427826177202860137072829877699617636026745994356029) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((34153702851 : Int) * 1099511627776 - (68307405701 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G019082F02AtanUp - q11EdgeS003G019082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((9593001388401254822380239885844488982550553284924558497316125109375519463829665281146441743491799196847708485427826177202860137072829877699617636026745994356029 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9593001388541873985829223755907073029766586461167004100652468734865970189075990151121578085850118385260203481268720581315223898401155331764091176838367835333949 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G019082F02AtanDown * q11EdgeS003G019082F02AtanH0) + ((q11EdgeS003G019082F02AtanDown * q11EdgeS003G019082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G019082F02AtanUp - q11EdgeS003G019082F02AtanDown)) = N3.frac (9593001388541873985829223755907073029766586461167004100652468734865970189075990151121578085850118385260203481268720581315223898401155331764091176838367835333949) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G019082F02AtanSeries.lo = N3.frac (9593001388401249937943145126355952872757945690583816731967901610957659538275986923485508209272663430394938526190587910674556189418177758256891953576758130236099) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27749998fb4c5f3b
  have hBridge52 : q11EdgeS003G019082F02AtanSeries.hi = N3.frac (9593001388541873985829223755907073029766586461167004100652468734865970189075990151121578085850118385260203481268720581315223898401155331764091176838367835333949) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_41f1e0e227d6dbd3
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (9593001388401249937943145126355952872757945690583816731967901610957659538275986923485508209272663430394938526190587910674556189418177758256891953576758130236099 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9593001388401249937943145126355952872757945690583816731967901610957659538275986923485508209272663430394938526190587910674556189418177758256891953576758130236099 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G019082F02AtanDown * q11EdgeS003G019082F02AtanH0) - ((q11EdgeS003G019082F02AtanDown * q11EdgeS003G019082F02AtanP6) / (13 : Rat))) = q11EdgeS003G019082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (9593001388541873985829223755907073029766586461167004100652468734865970189075990151121578085850118385260203481268720581315223898401155331764091176838367835333949 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9593001388541873985829223755907073029766586461167004100652468734865970189075990151121578085850118385260203481268720581315223898401155331764091176838367835333949 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G019082F02AtanDown * q11EdgeS003G019082F02AtanH0) + ((q11EdgeS003G019082F02AtanDown * q11EdgeS003G019082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G019082F02AtanUp - q11EdgeS003G019082F02AtanDown)) = q11EdgeS003G019082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9d38bbd2f7527090 : q11EdgeS003G019082F02AtanShifted.lo = N3.frac (9593001388401249937943145126355952872757945690583816731967901610957659538275986923485508209272663430394938526190587910674556189418177758256891953576758130236099) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G019082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_776c6d86a534fd7a : q11EdgeS003G019082F02AtanShifted.hi = N3.frac (9593001388541873985829223755907073029766586461167004100652468734865970189075990151121578085850118385260203481268720581315223898401155331764091176838367835333949) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G019082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F02AtanShifted_exact : atanS q11EdgeS003G019082F02AtanReduced = q11EdgeS003G019082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G019082F02AtanReduced q11EdgeS003G019082F02AtanRatio q11EdgeS003G019082F02AtanIndex q11EdgeS003G019082F02AtanSeries q11EdgeS003G019082F02AtanShifted
    q11EdgeS003G019082F02AtanIndex_exact q11EdgeS003G019082F02AtanRatio_exact q11EdgeS003G019082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082F02AtanSeries.lo = N3.frac (9593001388401249937943145126355952872757945690583816731967901610957659538275986923485508209272663430394938526190587910674556189418177758256891953576758130236099) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27749998fb4c5f3b
  have hBridge5 : q11EdgeS003G019082F02AtanSeries.hi = N3.frac (9593001388541873985829223755907073029766586461167004100652468734865970189075990151121578085850118385260203481268720581315223898401155331764091176838367835333949) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_41f1e0e227d6dbd3
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9593001388401249937943145126355952872757945690583816731967901610957659538275986923485508209272663430394938526190587910674556189418177758256891953576758130236099 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9593001388401249937943145126355952872757945690583816731967901610957659538275986923485508209272663430394938526190587910674556189418177758256891953576758130236099 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G019082F02AtanSeries.lo) = N3.frac (9593001388401249937943145126355952872757945690583816731967901610957659538275986923485508209272663430394938526190587910674556189418177758256891953576758130236099) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9593001388541873985829223755907073029766586461167004100652468734865970189075990151121578085850118385260203481268720581315223898401155331764091176838367835333949 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9593001388541873985829223755907073029766586461167004100652468734865970189075990151121578085850118385260203481268720581315223898401155331764091176838367835333949 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G019082F02AtanSeries.hi) = N3.frac (9593001388541873985829223755907073029766586461167004100652468734865970189075990151121578085850118385260203481268720581315223898401155331764091176838367835333949) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G019082F02AtanShifted.lo = N3.frac (9593001388401249937943145126355952872757945690583816731967901610957659538275986923485508209272663430394938526190587910674556189418177758256891953576758130236099) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d38bbd2f7527090
  have hBridge17 : q11EdgeS003G019082F02AtanShifted.hi = N3.frac (9593001388541873985829223755907073029766586461167004100652468734865970189075990151121578085850118385260203481268720581315223898401155331764091176838367835333949) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_776c6d86a534fd7a
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (9593001388401249937943145126355952872757945690583816731967901610957659538275986923485508209272663430394938526190587910674556189418177758256891953576758130236099 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9593001388401249937943145126355952872757945690583816731967901610957659538275986923485508209272663430394938526190587910674556189418177758256891953576758130236099 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G019082F02AtanSeries.lo) = q11EdgeS003G019082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (9593001388541873985829223755907073029766586461167004100652468734865970189075990151121578085850118385260203481268720581315223898401155331764091176838367835333949 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9593001388541873985829223755907073029766586461167004100652468734865970189075990151121578085850118385260203481268720581315223898401155331764091176838367835333949 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G019082F02AtanSeries.hi) = q11EdgeS003G019082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G019082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d9d5985b7ee92918 : q11EdgeS003G019082F02AtanPositive.lo = N3.frac (4449302614862061811496813426273704671744647654759365732631395791528028332931285611147606617284840629758162172578936147345119117734868718814313912796480438258515156401263186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G019082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4f8395bc970a9c4d : q11EdgeS003G019082F02AtanPositive.hi = N3.frac (4449302614864744002366319130315234869718605480883933541972145940427978334289612279771218102924752729539864532781956638405624955935429302150817983519732311191887529844121562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G019082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F02AtanPositive_exact : atanP q11EdgeS003G019082F02AtanMagnitude = q11EdgeS003G019082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G019082F02AtanMagnitude q11EdgeS003G019082F02AtanReduced q11EdgeS003G019082F02AtanShifted q11EdgeS003G019082F02AtanPositive
    q11EdgeS003G019082F02AtanReduced_exact q11EdgeS003G019082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082F02AtanMagnitude = N3.frac (6185941652090023257181) (384303008175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (384303008175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384303008174999999999 rfl
  have hInt7 : (1 : Int) * 384303008175000000000 < (6185941652090023257181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5801638643915023257180 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G019082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G019082F02AtanShifted.lo = N3.frac (9593001388401249937943145126355952872757945690583816731967901610957659538275986923485508209272663430394938526190587910674556189418177758256891953576758130236099) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d38bbd2f7527090
  have hBridge24 : q11EdgeS003G019082F02AtanShifted.hi = N3.frac (9593001388541873985829223755907073029766586461167004100652468734865970189075990151121578085850118385260203481268720581315223898401155331764091176838367835333949) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_776c6d86a534fd7a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (9593001388541873985829223755907073029766586461167004100652468734865970189075990151121578085850118385260203481268720581315223898401155331764091176838367835333949 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4449302614862061811496813426273704671744647654759365732631395791528028332931285611147606617284840629758162172578936147345119117734868718814313912796480438258515156401263186807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G019082F02AtanShifted.hi) = N3.frac (4449302614862061811496813426273704671744647654759365732631395791528028332931285611147606617284840629758162172578936147345119117734868718814313912796480438258515156401263186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (9593001388401249937943145126355952872757945690583816731967901610957659538275986923485508209272663430394938526190587910674556189418177758256891953576758130236099 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4449302614864744002366319130315234869718605480883933541972145940427978334289612279771218102924752729539864532781956638405624955935429302150817983519732311191887529844121562249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G019082F02AtanShifted.lo) = N3.frac (4449302614864744002366319130315234869718605480883933541972145940427978334289612279771218102924752729539864532781956638405624955935429302150817983519732311191887529844121562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G019082F02AtanPositive.lo = N3.frac (4449302614862061811496813426273704671744647654759365732631395791528028332931285611147606617284840629758162172578936147345119117734868718814313912796480438258515156401263186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9d5985b7ee92918
  have hBridge46 : q11EdgeS003G019082F02AtanPositive.hi = N3.frac (4449302614864744002366319130315234869718605480883933541972145940427978334289612279771218102924752729539864532781956638405624955935429302150817983519732311191887529844121562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f8395bc970a9c4d
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4449302614862061811496813426273704671744647654759365732631395791528028332931285611147606617284840629758162172578936147345119117734868718814313912796480438258515156401263186807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4449302614862061811496813426273704671744647654759365732631395791528028332931285611147606617284840629758162172578936147345119117734868718814313912796480438258515156401263186807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G019082F02AtanShifted.hi) = q11EdgeS003G019082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4449302614864744002366319130315234869718605480883933541972145940427978334289612279771218102924752729539864532781956638405624955935429302150817983519732311191887529844121562249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4449302614864744002366319130315234869718605480883933541972145940427978334289612279771218102924752729539864532781956638405624955935429302150817983519732311191887529844121562249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G019082F02AtanShifted.lo) = q11EdgeS003G019082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G019082F02AtanValue_exact : atanI q11EdgeS003G019082F02AtanArgument = q11EdgeS003G019082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G019082F02AtanArgument q11EdgeS003G019082F02AtanMagnitude q11EdgeS003G019082F02AtanPositive q11EdgeS003G019082F02AtanValue
    q11EdgeS003G019082F02AtanMagnitude_exact q11EdgeS003G019082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082F02AtanArgument = N3.frac (6185941652090023257181) (384303008175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (384303008175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384303008174999999999 rfl
  have hInt7 : (0 : Int) * 384303008175000000000 ≤ (6185941652090023257181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6185941652090023257181 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G019082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G019082F02AtanPositive.lo = N3.frac (4449302614862061811496813426273704671744647654759365732631395791528028332931285611147606617284840629758162172578936147345119117734868718814313912796480438258515156401263186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9d5985b7ee92918
  have hBridge10 : q11EdgeS003G019082F02AtanPositive.hi = N3.frac (4449302614864744002366319130315234869718605480883933541972145940427978334289612279771218102924752729539864532781956638405624955935429302150817983519732311191887529844121562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f8395bc970a9c4d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1658889095999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4449302614862061811496813426273704671744647654759365732631395791528028332931285611147606617284840629758162172578936147345119117734868718814313912796480438258515156401263186807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1249716770734910959880484386872804303985576847184380589452069939973035774121557121654280009330721609579116530176062116010083349973701509896379973521048745920112748749737951232 rfl
  have hInt13 : (4449302614862061811496813426273704671744647654759365732631395791528028332931285611147606617284840629758162172578936147345119117734868718814313912796480438258515156401263186807 : Int) * 1099511627776 < ((1658889095999 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1699280827918723250814398210999179772246395972095816479393427253544771163059414184840058016845685445598117283554456751962120476448486640705363696984220092479887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G019082F02AtanPositive.lo) = N3.frac (1658889095999) 1099511627776 := root129_rdn_cert (1658889095999 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1658889096001 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4449302614864744002366319130315234869718605480883933541972145940427978334289612279771218102924752729539864532781956638405624955935429302150817983519732311191887529844121562249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1249819221017418200405371669206726887151533820642797186504974504962395306838995858909343807692010881566024674265173913887529263575205321467528724028754224825878453218101428223 rfl
  have hInt17 : (4449302614864744002366319130315234869718605480883933541972145940427978334289612279771218102924752729539864532781956638405624955935429302150817983519732311191887529844121562249 : Int) * 1099511627776 ≤ (1658889096001 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1699178377636216010289510928665257189080438998637399882340522688555411630341975447584994218484396173611209139465344954084674562846982829134214946476514613574121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G019082F02AtanPositive.hi) = N3.frac (1658889096001) 1099511627776 := root129_rup_cert (1658889096001 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G019082F02AtanValue.lo = N3.frac (1658889095999) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G019082F02AtanValue.hi = N3.frac (1658889096001) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1658889095999 : Int) * 1099511627776 = (1658889095999 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G019082F02AtanPositive.lo) = q11EdgeS003G019082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1658889096001 : Int) * 1099511627776 = (1658889096001 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G019082F02AtanPositive.hi) = q11EdgeS003G019082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G019082F02 : EV := ⟨⟨((904525846877 : Rat) / 274877906944), ((452262923463 : Rat) / 137438953472)⟩, ⟨((3481489295573 : Rat) / 2199023255552), ((3481489295653 : Rat) / 2199023255552)⟩, ⟨((1658889095999 : Rat) / 1099511627776), ((1658889096001 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G019082F02AtU_exact : edge q11EdgeS003G019082F02U q11EdgeS003G019082Y = q11EdgeS003G019082F02 := by
  refine q11Edge082_exact q11EdgeS003G019082F02U q11EdgeS003G019082Y q11EdgeS003G019082F02LogArgument q11EdgeS003G019082F02AtanArgument q11EdgeS003G019082F02LogValue q11EdgeS003G019082F02AtanValue q11EdgeS003G019082F02
    q11EdgeS003G019082F02LogArgument_exact q11EdgeS003G019082F02AtanArgument_exact q11EdgeS003G019082F02LogValue_exact q11EdgeS003G019082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082F02U = N3.frac (6185941652090023257181) (1272530280062142845000) := rfl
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
  have hInt18 : (0 : Int) * 1272530280062142845000 ≤ (6185941652090023257181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6185941652090023257181 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G019082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (254506056012428569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254506056012428568 rfl
  have hInt22 : (0 : Int) * 254506056012428569 ≤ (76860601635000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76860601635000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G019082F02LogValue.lo = N3.frac (3481489295573) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G019082F02LogValue.hi = N3.frac (3481489295653) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3481489295573 : Int) * (2199023255552 : Int) = (3481489295573 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F02LogValue.lo) = N3.frac (3481489295573) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3481489295653 : Int) * (2199023255552 : Int) = (3481489295653 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F02LogValue.hi) = N3.frac (3481489295653) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G019082F02AtanValue.lo = N3.frac (1658889095999) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G019082F02AtanValue.hi = N3.frac (1658889096001) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3481489295573 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1282466040021 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F02LogValue.lo) - (1 : Rat)) = N3.frac (1282466040021) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2798323679250751675881163325440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6185941652090023257181 : Int) * (1282466040021 : Int) * (2798323679250751675881163325440000 : Int) = (7933260094356854624838709121640801 : Int) * 1272530280062142845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F02LogValue.lo) - (1 : Rat))) = N3.frac (7933260094356854624838709121640801) (2798323679250751675881163325440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4372380748829299493564317696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (76860601635000000 : Int) * (1658889095999 : Int) * (4372380748829299493564317696 : Int) = (1992237718191006427474453125 : Int) * 254506056012428569 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G019082Y * q11EdgeS003G019082F02AtanValue.lo) = N3.frac (1992237718191006427474453125) (4372380748829299493564317696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2798323679250751675881163325440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4372380748829299493564317696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2798323679250751675881163325440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((7933260094356854624838709121640801 : Int) * 4372380748829299493564317696 + (1992237718191006427474453125 : Int) * 2798323679250751675881163325440000) * (2798323679250751675881163325440000 : Int) = (9208292233999098738422359121640801 : Int) * 2798323679250751675881163325440000 * 4372380748829299493564317696 := rfl
  have hBridge57 : ((q11EdgeS003G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082F02AtanValue.lo)) = N3.frac (9208292233999098738422359121640801) (2798323679250751675881163325440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3481489295653 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1282466040101 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F02LogValue.hi) - (1 : Rat)) = N3.frac (1282466040101) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2798323679250751675881163325440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6185941652090023257181 : Int) * (1282466040101 : Int) * (2798323679250751675881163325440000 : Int) = (7933260094851729957005910982215281 : Int) * 1272530280062142845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F02LogValue.hi) - (1 : Rat))) = N3.frac (7933260094851729957005910982215281) (2798323679250751675881163325440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4372380748829299493564317696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (76860601635000000 : Int) * (1658889096001 : Int) * (4372380748829299493564317696 : Int) = (1992237718193408321275546875 : Int) * 254506056012428569 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G019082Y * q11EdgeS003G019082F02AtanValue.hi) = N3.frac (1992237718193408321275546875) (4372380748829299493564317696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2798323679250751675881163325440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4372380748829299493564317696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2798323679250751675881163325440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7933260094851729957005910982215281 : Int) * 4372380748829299493564317696 + (1992237718193408321275546875 : Int) * 2798323679250751675881163325440000) * (2798323679250751675881163325440000 : Int) = (9208292234495511282622260982215281 : Int) * 2798323679250751675881163325440000 * 4372380748829299493564317696 := rfl
  have hBridge77 : ((q11EdgeS003G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082F02AtanValue.hi)) = N3.frac (9208292234495511282622260982215281) (2798323679250751675881163325440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2798323679250751675881163325440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3618103387508 : Int) * 2798323679250751675881163325440000 ≤ (9208292233999098738422359121640801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 453854138771023407040460882968576 rfl
  have hInt80 : (9208292233999098738422359121640801 : Int) * 1099511627776 < ((3618103387508 : Int)+1) * 2798323679250751675881163325440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2344469540479728268840702442471423 rfl
  have hBridge81 : (rdn ((q11EdgeS003G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082F02AtanValue.lo))) = N3.frac (3618103387508) 1099511627776 := root129_rdn_cert (3618103387508 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2798323679250751675881163325440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3618103387704 : Int)-1) * 2798323679250751675881163325440000 < (9208292234495511282622260982215281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 592101206534088869911115706925055 rfl
  have hInt84 : (9208292234495511282622260982215281 : Int) * 1099511627776 ≤ (3618103387704 : Int) * 2798323679250751675881163325440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2206222472716662805970047618514944 rfl
  have hBridge85 : (rup ((q11EdgeS003G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082F02AtanValue.hi))) = N3.frac (3618103387704) 1099511627776 := root129_rup_cert (3618103387704 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G019082F02.g.lo = N3.frac (904525846877) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3618103387508 : Int) * 274877906944 = (904525846877 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082F02AtanValue.lo))) = q11EdgeS003G019082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G019082F02.g.hi = N3.frac (452262923463) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3618103387704 : Int) * 137438953472 = (452262923463 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082F02AtanValue.hi))) = q11EdgeS003G019082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G019082F02.l.lo = N3.frac (3481489295573) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3481489295573 : Int) * 2199023255552 = (3481489295573 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F02LogValue.lo) = q11EdgeS003G019082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G019082F02.l.hi = N3.frac (3481489295653) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3481489295653 : Int) * 2199023255552 = (3481489295653 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F02LogValue.hi) = q11EdgeS003G019082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G019082F02.a.lo = N3.frac (1658889095999) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1658889095999 : Int) * 1099511627776 = (1658889095999 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G019082F02AtanValue.lo = q11EdgeS003G019082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G019082F02.a.hi = N3.frac (1658889096001) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1658889096001 : Int) * 1099511627776 = (1658889096001 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G019082F02AtanValue.hi = q11EdgeS003G019082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G019082F02_exact : edge (q11EdgeS003G019082X + frequencyEdge 2) q11EdgeS003G019082Y = q11EdgeS003G019082F02 := by
  rw [q11EdgeS003G019082F02U_exact]
  exact q11EdgeS003G019082F02AtU_exact

end Li2Lean.P0.Q11Data
end
