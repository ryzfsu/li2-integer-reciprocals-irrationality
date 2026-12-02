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
def q11EdgeS003G019082P02U : Rat := ((2368350811903594722181 : Rat) / 1272530280062142845000)
def q11EdgeS003G019082P02LogArgument : Rat := ((5756774370336770424832490499535358573396761 : Rat) / 1619333313675035703899554933184694025000000)
def q11EdgeS003G019082P02AtanArgument : Rat := ((2368350811903594722181 : Rat) / 384303008175000000000)
theorem q11EdgeS003G019082P02U_exact : q11EdgeS003G019082X - pinnedEdge 2 = q11EdgeS003G019082P02U := by
  have hBridge1 : q11EdgeS003G019082X = N3.frac (3004615951934666144681) (1272530280062142845000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3004615951934666144681 : Int) * 32 - (16 : Int) * 1272530280062142845000) * (1272530280062142845000 : Int) = (2368350811903594722181 : Int) * 1272530280062142845000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G019082X - pinnedEdge 2) = N3.frac (2368350811903594722181) (1272530280062142845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G019082P02U = N3.frac (2368350811903594722181) (1272530280062142845000) := rfl
  have hInt9 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2368350811903594722181 : Int) * 1272530280062142845000 = (2368350811903594722181 : Int) * 1272530280062142845000 := rfl
  have hBridge12 : (q11EdgeS003G019082X - pinnedEdge 2) = q11EdgeS003G019082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G019082P02LogArgument_exact : q11EdgeS003G019082P02U ^ 2 + q11EdgeS003G019082Y ^ 2 = q11EdgeS003G019082P02LogArgument := by
  have hBridge1 : q11EdgeS003G019082P02U = N3.frac (2368350811903594722181) (1272530280062142845000) := rfl
  have hInt2 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2368350811903594722181 : Int) * (2368350811903594722181 : Int) * (1619333313675035703899554933184694025000000 : Int) = (5609085568244416308001865499535358573396761 : Int) * 1272530280062142845000 * 1272530280062142845000 := rfl
  have hBridge6 : (q11EdgeS003G019082P02U * q11EdgeS003G019082P02U) = N3.frac (5609085568244416308001865499535358573396761) (1619333313675035703899554933184694025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P02U ^ 2) = (q11EdgeS003G019082P02U * q11EdgeS003G019082P02U) := pow_two q11EdgeS003G019082P02U
  have hBridge8 : (q11EdgeS003G019082P02U ^ 2) = N3.frac (5609085568244416308001865499535358573396761) (1619333313675035703899554933184694025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((5609085568244416308001865499535358573396761 : Int) * 64773332547001428155982197327387761 + (5907552083694164673225000000000000 : Int) * 1619333313675035703899554933184694025000000) * (1619333313675035703899554933184694025000000 : Int) = (5756774370336770424832490499535358573396761 : Int) * 1619333313675035703899554933184694025000000 * 64773332547001428155982197327387761 := rfl
  have hBridge21 : ((q11EdgeS003G019082P02U ^ 2) + (q11EdgeS003G019082Y ^ 2)) = N3.frac (5756774370336770424832490499535358573396761) (1619333313675035703899554933184694025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G019082P02LogArgument = N3.frac (5756774370336770424832490499535358573396761) (1619333313675035703899554933184694025000000) := rfl
  have hInt23 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5756774370336770424832490499535358573396761 : Int) * 1619333313675035703899554933184694025000000 = (5756774370336770424832490499535358573396761 : Int) * 1619333313675035703899554933184694025000000 := rfl
  have hBridge26 : ((q11EdgeS003G019082P02U ^ 2) + (q11EdgeS003G019082Y ^ 2)) = q11EdgeS003G019082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G019082P02AtanArgument_exact : q11EdgeS003G019082P02U / q11EdgeS003G019082Y = q11EdgeS003G019082P02AtanArgument := by
  have hBridge1 : q11EdgeS003G019082P02U = N3.frac (2368350811903594722181) (1272530280062142845000) := rfl
  have hBridge2 : q11EdgeS003G019082Y = N3.frac (76860601635000000) (254506056012428569) := rfl
  have hInt3 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (76860601635000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2368350811903594722181 : Int) * 254506056012428569 * (384303008175000000000 : Int) = (2368350811903594722181 : Int) * 1272530280062142845000 * (76860601635000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G019082P02U / q11EdgeS003G019082Y) = N3.frac (2368350811903594722181) (384303008175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G019082P02AtanArgument = N3.frac (2368350811903594722181) (384303008175000000000) := rfl
  have hInt10 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2368350811903594722181 : Int) * 384303008175000000000 = (2368350811903594722181 : Int) * 384303008175000000000 := rfl
  have hBridge13 : (q11EdgeS003G019082P02U / q11EdgeS003G019082Y) = q11EdgeS003G019082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G019082P02LogK : Int := 2
def q11EdgeS003G019082P02LogDown : Rat := ((977198502805 : Rat) / 1099511627776)
def q11EdgeS003G019082P02LogUp : Rat := ((488599251403 : Rat) / 549755813888)
def q11EdgeS003G019082P02LogY : Rat := ((-122313124971 : Rat) / 2076710130581)
theorem q11EdgeS003G019082P02LogK_exact : logRed q11EdgeS003G019082P02LogArgument = q11EdgeS003G019082P02LogK := by
  have hBridge1 : q11EdgeS003G019082P02LogArgument = N3.frac (5756774370336770424832490499535358573396761) (1619333313675035703899554933184694025000000) := rfl
  have hInt2 : (1619333313675035703899554933184694025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-174921321727983164416786063790516668515159 : Int) * 5756774370336770424832490499535358573396761 + (621850099201482246726411302917215303157954 : Int) * 1619333313675035703899554933184694025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G019082P02LogArgument.num = (5756774370336770424832490499535358573396761 : Int) ∧ q11EdgeS003G019082P02LogArgument.den = (1619333313675035703899554933184694025000000 : Nat) := N3.canonical hInt2 (-174921321727983164416786063790516668515159) (621850099201482246726411302917215303157954) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5756774370336770424832490499535358573396761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5756774370336770424832490499535358573396761 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5756774370336770424832490499535358573396761 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1619333313675035703899554933184694025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1619333313675035703899554933184694025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1619333313675035703899554933184694025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6477333254700142815598219732738776100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5756774370336770424832490499535358573396761 : Int) * 1 * (6477333254700142815598219732738776100000000 : Int) = (5756774370336770424832490499535358573396761 : Int) * 1619333313675035703899554933184694025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G019082P02LogArgument / pow2z (2 : Int)) = N3.frac (5756774370336770424832490499535358573396761) (6477333254700142815598219732738776100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6477333254700142815598219732738776100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6477333254700142815598219732738776099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (5756774370336770424832490499535358573396761 : Int) * 3 ≤ (4 : Int) * 6477333254700142815598219732738776100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8639009907790259987895407432349028679809717 rfl
  have hBridge42 : (q11EdgeS003G019082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6477333254700142815598219732738776100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6477333254700142815598219732738776099999999 rfl
  have hInt45 : (2 : Int) * 6477333254700142815598219732738776100000000 ≤ (5756774370336770424832490499535358573396761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4315656601610025643301032033128523520190283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G019082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G019082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G019082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5756774370336770424832490499535358573396761 : Int) - (Nat.log2 1619333313675035703899554933184694025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G019082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G019082P02LogDown_exact : rdn (q11EdgeS003G019082P02LogArgument / pow2z q11EdgeS003G019082P02LogK) = q11EdgeS003G019082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G019082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G019082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G019082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P02LogArgument = N3.frac (5756774370336770424832490499535358573396761) (1619333313675035703899554933184694025000000) := rfl
  have hInt10 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6477333254700142815598219732738776100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5756774370336770424832490499535358573396761 : Int) * 1 * (6477333254700142815598219732738776100000000 : Int) = (5756774370336770424832490499535358573396761 : Int) * 1619333313675035703899554933184694025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P02LogArgument / pow2z q11EdgeS003G019082P02LogK) = N3.frac (5756774370336770424832490499535358573396761) (6477333254700142815598219732738776100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6477333254700142815598219732738776100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (977198502805 : Int) * 6477333254700142815598219732738776100000000 ≤ (5756774370336770424832490499535358573396761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6122610492129158020438229615192896096033536 rfl
  have hInt18 : (5756774370336770424832490499535358573396761 : Int) * 1099511627776 < ((977198502805 : Int)+1) * 6477333254700142815598219732738776100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354722762570984795159990117545880003966463 rfl
  have hBridge19 : (rdn (q11EdgeS003G019082P02LogArgument / pow2z q11EdgeS003G019082P02LogK)) = N3.frac (977198502805) 1099511627776 := root129_rdn_cert (977198502805 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G019082P02LogDown = N3.frac (977198502805) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (977198502805 : Int) * 1099511627776 = (977198502805 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G019082P02LogArgument / pow2z q11EdgeS003G019082P02LogK)) = q11EdgeS003G019082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G019082P02LogUp_exact : rup (q11EdgeS003G019082P02LogArgument / pow2z q11EdgeS003G019082P02LogK) = q11EdgeS003G019082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G019082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G019082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G019082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P02LogArgument = N3.frac (5756774370336770424832490499535358573396761) (1619333313675035703899554933184694025000000) := rfl
  have hInt10 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6477333254700142815598219732738776100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5756774370336770424832490499535358573396761 : Int) * 1 * (6477333254700142815598219732738776100000000 : Int) = (5756774370336770424832490499535358573396761 : Int) * 1619333313675035703899554933184694025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P02LogArgument / pow2z q11EdgeS003G019082P02LogK) = N3.frac (5756774370336770424832490499535358573396761) (6477333254700142815598219732738776100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6477333254700142815598219732738776100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((977198502806 : Int)-1) * 6477333254700142815598219732738776100000000 < (5756774370336770424832490499535358573396761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6122610492129158020438229615192896096033535 rfl
  have hInt18 : (5756774370336770424832490499535358573396761 : Int) * 1099511627776 ≤ (977198502806 : Int) * 6477333254700142815598219732738776100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 354722762570984795159990117545880003966464 rfl
  have hBridge19 : (rup (q11EdgeS003G019082P02LogArgument / pow2z q11EdgeS003G019082P02LogK)) = N3.frac (977198502806) 1099511627776 := root129_rup_cert (977198502806 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G019082P02LogUp = N3.frac (488599251403) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (977198502806 : Int) * 549755813888 = (488599251403 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G019082P02LogArgument / pow2z q11EdgeS003G019082P02LogK)) = q11EdgeS003G019082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G019082P02LogY_exact : logCoordinate q11EdgeS003G019082P02LogDown = q11EdgeS003G019082P02LogY := by
  have hBridge1 : q11EdgeS003G019082P02LogDown = N3.frac (977198502805) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((977198502805 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-122313124971 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G019082P02LogDown - (1 : Rat)) = N3.frac (-122313124971) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((977198502805 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2076710130581 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G019082P02LogDown + (1 : Rat)) = N3.frac (2076710130581) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2076710130581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2076710130581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-122313124971 : Int) * 1099511627776 * (2076710130581 : Int) = (-122313124971 : Int) * 1099511627776 * (2076710130581 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G019082P02LogDown - (1 : Rat)) / (q11EdgeS003G019082P02LogDown + (1 : Rat))) = N3.frac (-122313124971) (2076710130581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G019082P02LogDown = ((q11EdgeS003G019082P02LogDown - (1 : Rat)) / (q11EdgeS003G019082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G019082P02LogDown = N3.frac (-122313124971) (2076710130581) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G019082P02LogY = N3.frac (-122313124971) (2076710130581) := rfl
  have hInt23 : (2076710130581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2076710130581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-122313124971 : Int) * 2076710130581 = (-122313124971 : Int) * 2076710130581 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G019082P02LogDown = q11EdgeS003G019082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G019082P02LogH0 : Rat := ((575072338919711088582021029656661967082816591376985261321358209550783137264184313589798873262449906655990346598802678123647532 : Rat) / 574406762584070034059825757118276182014761020441889847645408564200422226757150914675534726331602200744392950002875944867263385)
def q11EdgeS003G019082P02LogH1 : Rat := ((133466724696918386753176164762906851998043227300759609538003537709365360270881790482306825073146617601 : Rat) / 399566469263532193460107373068228644738712951141000933009656929959843506130207583898319672548681896355)
def q11EdgeS003G019082P02LogH2 : Rat := ((6191896417015140170353907593166242054236792642775336383339134056400578992992 : Rat) / 30882753740087992021100499962619724888877225847633848659169185531658768750185)
def q11EdgeS003G019082P02LogH3 : Rat := ((205149138644606979571534808611810796466153565087751 : Rat) / 1432168940995718770476813293596860943767178189651517)
def q11EdgeS003G019082P02LogH4 : Rat := ((47574619135896837959130740 : Rat) / 426959771679317653068358539)
def q11EdgeS003G019082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G019082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G019082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G019082P02LogP1 : Rat := ((14960500540171463750841 : Rat) / 4312724966457754071397561)
def q11EdgeS003G019082P02LogP2 : Rat := ((223816576412470658674123811726132464528207281 : Rat) / 18599596636308035980218354462296895373599716748721)
def q11EdgeS003G019082P02LogP3 : Rat := ((3348408012318094981520458476019786188353570643658857543845786073321 : Rat) / 80214944779449329924936363539272012698382404799048957556283598783529269481)
def q11EdgeS003G019082P02LogP4 : Rat := ((50093859876999317219946226948288784713024478517772435593344970573143987189543699701412961 : Rat) / 345944995033361206458967422569894930509708182806061413861174831134063641671175397314562487055135841)
def q11EdgeS003G019082P02LogP5 : Rat := ((749429217749121899957250604865364896428025883871701641163457942552719751879035639322071658569583338040552050201 : Rat) / 1491965617101480607947599369138379693544833819329584019858204062858239550018573804352038250211953768167254415591885571083801)
def q11EdgeS003G019082P02LogP6 : Rat := ((11211836216956015713501374623304424706572556775748252494386475028438394768470820727800184590381025993347604148865137902429755987969041 : Rat) / 6434437365970105309073847130164990311014614472801733855999089695684489531214655525090829672977085054026933310831730039084529578322661409429518009361)
theorem q11EdgeS003G019082P02LogH6_exact : hsum (q11EdgeS003G019082P02LogY ^ 2) 6 0 = q11EdgeS003G019082P02LogH6 := by
  have hBridge1 : q11EdgeS003G019082P02LogY = N3.frac (-122313124971) (2076710130581) := rfl
  have hInt2 : (2076710130581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2076710130581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4312724966457754071397561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-122313124971 : Int) * (-122313124971 : Int) * (4312724966457754071397561 : Int) = (14960500540171463750841 : Int) * 2076710130581 * 2076710130581 := rfl
  have hBridge6 : (q11EdgeS003G019082P02LogY * q11EdgeS003G019082P02LogY) = N3.frac (14960500540171463750841) (4312724966457754071397561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P02LogY ^ 2) = (q11EdgeS003G019082P02LogY * q11EdgeS003G019082P02LogY) := pow_two q11EdgeS003G019082P02LogY
  have hBridge8 : (q11EdgeS003G019082P02LogY ^ 2) = N3.frac (14960500540171463750841) (4312724966457754071397561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G019082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G019082P02LogH5_exact : hsum (q11EdgeS003G019082P02LogY ^ 2) 5 1 = q11EdgeS003G019082P02LogH5 := by
  have hBridge1 : q11EdgeS003G019082P02LogY = N3.frac (-122313124971) (2076710130581) := rfl
  have hInt2 : (2076710130581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2076710130581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4312724966457754071397561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-122313124971 : Int) * (-122313124971 : Int) * (4312724966457754071397561 : Int) = (14960500540171463750841 : Int) * 2076710130581 * 2076710130581 := rfl
  have hBridge6 : (q11EdgeS003G019082P02LogY * q11EdgeS003G019082P02LogY) = N3.frac (14960500540171463750841) (4312724966457754071397561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P02LogY ^ 2) = (q11EdgeS003G019082P02LogY * q11EdgeS003G019082P02LogY) := pow_two q11EdgeS003G019082P02LogY
  have hBridge8 : (q11EdgeS003G019082P02LogY ^ 2) = N3.frac (14960500540171463750841) (4312724966457754071397561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4312724966457754071397561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14960500540171463750841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4312724966457754071397561 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G019082P02LogY ^ 2) * q11EdgeS003G019082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G019082P02LogY ^ 2) * q11EdgeS003G019082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G019082P02LogY ^ 2) * q11EdgeS003G019082P02LogH6)) = q11EdgeS003G019082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P02LogY ^ 2) 5 0 q11EdgeS003G019082P02LogH6 q11EdgeS003G019082P02LogH5 q11EdgeS003G019082P02LogH6_exact hBridge32
theorem q11EdgeS003G019082P02LogH4_exact : hsum (q11EdgeS003G019082P02LogY ^ 2) 4 2 = q11EdgeS003G019082P02LogH4 := by
  have hBridge1 : q11EdgeS003G019082P02LogY = N3.frac (-122313124971) (2076710130581) := rfl
  have hInt2 : (2076710130581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2076710130581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4312724966457754071397561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-122313124971 : Int) * (-122313124971 : Int) * (4312724966457754071397561 : Int) = (14960500540171463750841 : Int) * 2076710130581 * 2076710130581 := rfl
  have hBridge6 : (q11EdgeS003G019082P02LogY * q11EdgeS003G019082P02LogY) = N3.frac (14960500540171463750841) (4312724966457754071397561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P02LogY ^ 2) = (q11EdgeS003G019082P02LogY * q11EdgeS003G019082P02LogY) := pow_two q11EdgeS003G019082P02LogY
  have hBridge8 : (q11EdgeS003G019082P02LogY ^ 2) = N3.frac (14960500540171463750841) (4312724966457754071397561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P02LogH4 = N3.frac (47574619135896837959130740) (426959771679317653068358539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4312724966457754071397561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47439974631035294785373171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14960500540171463750841 : Int) * (1 : Int) * (47439974631035294785373171 : Int) = (14960500540171463750841 : Int) * 4312724966457754071397561 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G019082P02LogY ^ 2) * q11EdgeS003G019082P02LogH5) = N3.frac (14960500540171463750841) (47439974631035294785373171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47439974631035294785373171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (426959771679317653068358539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47439974631035294785373171 + (14960500540171463750841 : Int) * 9) * (426959771679317653068358539 : Int) = (47574619135896837959130740 : Int) * 9 * 47439974631035294785373171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G019082P02LogY ^ 2) * q11EdgeS003G019082P02LogH5)) = N3.frac (47574619135896837959130740) (426959771679317653068358539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (426959771679317653068358539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (426959771679317653068358539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47574619135896837959130740 : Int) * 426959771679317653068358539 = (47574619135896837959130740 : Int) * 426959771679317653068358539 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G019082P02LogY ^ 2) * q11EdgeS003G019082P02LogH5)) = q11EdgeS003G019082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P02LogY ^ 2) 4 1 q11EdgeS003G019082P02LogH5 q11EdgeS003G019082P02LogH4 q11EdgeS003G019082P02LogH5_exact hBridge32
theorem q11EdgeS003G019082P02LogH3_exact : hsum (q11EdgeS003G019082P02LogY ^ 2) 3 3 = q11EdgeS003G019082P02LogH3 := by
  have hBridge1 : q11EdgeS003G019082P02LogY = N3.frac (-122313124971) (2076710130581) := rfl
  have hInt2 : (2076710130581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2076710130581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4312724966457754071397561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-122313124971 : Int) * (-122313124971 : Int) * (4312724966457754071397561 : Int) = (14960500540171463750841 : Int) * 2076710130581 * 2076710130581 := rfl
  have hBridge6 : (q11EdgeS003G019082P02LogY * q11EdgeS003G019082P02LogY) = N3.frac (14960500540171463750841) (4312724966457754071397561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P02LogY ^ 2) = (q11EdgeS003G019082P02LogY * q11EdgeS003G019082P02LogY) := pow_two q11EdgeS003G019082P02LogY
  have hBridge8 : (q11EdgeS003G019082P02LogY ^ 2) = N3.frac (14960500540171463750841) (4312724966457754071397561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P02LogH3 = N3.frac (205149138644606979571534808611810796466153565087751) (1432168940995718770476813293596860943767178189651517) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P02LogH4 = N3.frac (47574619135896837959130740) (426959771679317653068358539) := rfl
  have hInt19 : (4312724966457754071397561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (426959771679317653068358539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (204595562999388395782401899085265849109596884235931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14960500540171463750841 : Int) * (47574619135896837959130740 : Int) * (204595562999388395782401899085265849109596884235931 : Int) = (79082235031226255590415646649278193793811550260 : Int) * 4312724966457754071397561 * 426959771679317653068358539 := rfl
  have hBridge23 : ((q11EdgeS003G019082P02LogY ^ 2) * q11EdgeS003G019082P02LogH4) = N3.frac (79082235031226255590415646649278193793811550260) (204595562999388395782401899085265849109596884235931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (204595562999388395782401899085265849109596884235931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1432168940995718770476813293596860943767178189651517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 204595562999388395782401899085265849109596884235931 + (79082235031226255590415646649278193793811550260 : Int) * 7) * (1432168940995718770476813293596860943767178189651517 : Int) = (205149138644606979571534808611810796466153565087751 : Int) * 7 * 204595562999388395782401899085265849109596884235931 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G019082P02LogY ^ 2) * q11EdgeS003G019082P02LogH4)) = N3.frac (205149138644606979571534808611810796466153565087751) (1432168940995718770476813293596860943767178189651517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1432168940995718770476813293596860943767178189651517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1432168940995718770476813293596860943767178189651517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (205149138644606979571534808611810796466153565087751 : Int) * 1432168940995718770476813293596860943767178189651517 = (205149138644606979571534808611810796466153565087751 : Int) * 1432168940995718770476813293596860943767178189651517 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G019082P02LogY ^ 2) * q11EdgeS003G019082P02LogH4)) = q11EdgeS003G019082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P02LogY ^ 2) 3 2 q11EdgeS003G019082P02LogH4 q11EdgeS003G019082P02LogH3 q11EdgeS003G019082P02LogH4_exact hBridge32
theorem q11EdgeS003G019082P02LogH2_exact : hsum (q11EdgeS003G019082P02LogY ^ 2) 2 4 = q11EdgeS003G019082P02LogH2 := by
  have hBridge1 : q11EdgeS003G019082P02LogY = N3.frac (-122313124971) (2076710130581) := rfl
  have hInt2 : (2076710130581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2076710130581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4312724966457754071397561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-122313124971 : Int) * (-122313124971 : Int) * (4312724966457754071397561 : Int) = (14960500540171463750841 : Int) * 2076710130581 * 2076710130581 := rfl
  have hBridge6 : (q11EdgeS003G019082P02LogY * q11EdgeS003G019082P02LogY) = N3.frac (14960500540171463750841) (4312724966457754071397561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P02LogY ^ 2) = (q11EdgeS003G019082P02LogY * q11EdgeS003G019082P02LogY) := pow_two q11EdgeS003G019082P02LogY
  have hBridge8 : (q11EdgeS003G019082P02LogY ^ 2) = N3.frac (14960500540171463750841) (4312724966457754071397561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P02LogH2 = N3.frac (6191896417015140170353907593166242054236792642775336383339134056400578992992) (30882753740087992021100499962619724888877225847633848659169185531658768750185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P02LogH3 = N3.frac (205149138644606979571534808611810796466153565087751) (1432168940995718770476813293596860943767178189651517) := rfl
  have hInt19 : (4312724966457754071397561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1432168940995718770476813293596860943767178189651517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6176550748017598404220099992523944977775445169526769731833837106331753750037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14960500540171463750841 : Int) * (205149138644606979571534808611810796466153565087751 : Int) * (6176550748017598404220099992523944977775445169526769731833837106331753750037 : Int) = (3069133799508353226761520128459415292269494649713330301059390013765048591 : Int) * 4312724966457754071397561 * 1432168940995718770476813293596860943767178189651517 := rfl
  have hBridge23 : ((q11EdgeS003G019082P02LogY ^ 2) * q11EdgeS003G019082P02LogH3) = N3.frac (3069133799508353226761520128459415292269494649713330301059390013765048591) (6176550748017598404220099992523944977775445169526769731833837106331753750037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6176550748017598404220099992523944977775445169526769731833837106331753750037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30882753740087992021100499962619724888877225847633848659169185531658768750185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6176550748017598404220099992523944977775445169526769731833837106331753750037 + (3069133799508353226761520128459415292269494649713330301059390013765048591 : Int) * 5) * (30882753740087992021100499962619724888877225847633848659169185531658768750185 : Int) = (6191896417015140170353907593166242054236792642775336383339134056400578992992 : Int) * 5 * 6176550748017598404220099992523944977775445169526769731833837106331753750037 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G019082P02LogY ^ 2) * q11EdgeS003G019082P02LogH3)) = N3.frac (6191896417015140170353907593166242054236792642775336383339134056400578992992) (30882753740087992021100499962619724888877225847633848659169185531658768750185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30882753740087992021100499962619724888877225847633848659169185531658768750185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30882753740087992021100499962619724888877225847633848659169185531658768750185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6191896417015140170353907593166242054236792642775336383339134056400578992992 : Int) * 30882753740087992021100499962619724888877225847633848659169185531658768750185 = (6191896417015140170353907593166242054236792642775336383339134056400578992992 : Int) * 30882753740087992021100499962619724888877225847633848659169185531658768750185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G019082P02LogY ^ 2) * q11EdgeS003G019082P02LogH3)) = q11EdgeS003G019082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P02LogY ^ 2) 2 3 q11EdgeS003G019082P02LogH3 q11EdgeS003G019082P02LogH2 q11EdgeS003G019082P02LogH3_exact hBridge32
theorem q11EdgeS003G019082P02LogH1_exact : hsum (q11EdgeS003G019082P02LogY ^ 2) 1 5 = q11EdgeS003G019082P02LogH1 := by
  have hBridge1 : q11EdgeS003G019082P02LogY = N3.frac (-122313124971) (2076710130581) := rfl
  have hInt2 : (2076710130581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2076710130581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4312724966457754071397561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-122313124971 : Int) * (-122313124971 : Int) * (4312724966457754071397561 : Int) = (14960500540171463750841 : Int) * 2076710130581 * 2076710130581 := rfl
  have hBridge6 : (q11EdgeS003G019082P02LogY * q11EdgeS003G019082P02LogY) = N3.frac (14960500540171463750841) (4312724966457754071397561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P02LogY ^ 2) = (q11EdgeS003G019082P02LogY * q11EdgeS003G019082P02LogY) := pow_two q11EdgeS003G019082P02LogY
  have hBridge8 : (q11EdgeS003G019082P02LogY ^ 2) = N3.frac (14960500540171463750841) (4312724966457754071397561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P02LogH1 = N3.frac (133466724696918386753176164762906851998043227300759609538003537709365360270881790482306825073146617601) (399566469263532193460107373068228644738712951141000933009656929959843506130207583898319672548681896355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P02LogH2 = N3.frac (6191896417015140170353907593166242054236792642775336383339134056400578992992) (30882753740087992021100499962619724888877225847633848659169185531658768750185) := rfl
  have hInt19 : (4312724966457754071397561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30882753740087992021100499962619724888877225847633848659169185531658768750185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (133188823087844064486702457689409548246237650380333644336552309986614502043402527966106557516227298785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14960500540171463750841 : Int) * (6191896417015140170353907593166242054236792642775336383339134056400578992992 : Int) * (133188823087844064486702457689409548246237650380333644336552309986614502043402527966106557516227298785 : Int) = (92633869691440755491235691165767917268525640141988400483742574250286075826420838733422518973106272 : Int) * 4312724966457754071397561 * 30882753740087992021100499962619724888877225847633848659169185531658768750185 := rfl
  have hBridge23 : ((q11EdgeS003G019082P02LogY ^ 2) * q11EdgeS003G019082P02LogH2) = N3.frac (92633869691440755491235691165767917268525640141988400483742574250286075826420838733422518973106272) (133188823087844064486702457689409548246237650380333644336552309986614502043402527966106557516227298785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (133188823087844064486702457689409548246237650380333644336552309986614502043402527966106557516227298785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (399566469263532193460107373068228644738712951141000933009656929959843506130207583898319672548681896355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 133188823087844064486702457689409548246237650380333644336552309986614502043402527966106557516227298785 + (92633869691440755491235691165767917268525640141988400483742574250286075826420838733422518973106272 : Int) * 3) * (399566469263532193460107373068228644738712951141000933009656929959843506130207583898319672548681896355 : Int) = (133466724696918386753176164762906851998043227300759609538003537709365360270881790482306825073146617601 : Int) * 3 * 133188823087844064486702457689409548246237650380333644336552309986614502043402527966106557516227298785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G019082P02LogY ^ 2) * q11EdgeS003G019082P02LogH2)) = N3.frac (133466724696918386753176164762906851998043227300759609538003537709365360270881790482306825073146617601) (399566469263532193460107373068228644738712951141000933009656929959843506130207583898319672548681896355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (399566469263532193460107373068228644738712951141000933009656929959843506130207583898319672548681896355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (399566469263532193460107373068228644738712951141000933009656929959843506130207583898319672548681896355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (133466724696918386753176164762906851998043227300759609538003537709365360270881790482306825073146617601 : Int) * 399566469263532193460107373068228644738712951141000933009656929959843506130207583898319672548681896355 = (133466724696918386753176164762906851998043227300759609538003537709365360270881790482306825073146617601 : Int) * 399566469263532193460107373068228644738712951141000933009656929959843506130207583898319672548681896355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G019082P02LogY ^ 2) * q11EdgeS003G019082P02LogH2)) = q11EdgeS003G019082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P02LogY ^ 2) 1 4 q11EdgeS003G019082P02LogH2 q11EdgeS003G019082P02LogH1 q11EdgeS003G019082P02LogH2_exact hBridge32
theorem q11EdgeS003G019082P02LogH0_exact : hsum (q11EdgeS003G019082P02LogY ^ 2) 0 6 = q11EdgeS003G019082P02LogH0 := by
  have hBridge1 : q11EdgeS003G019082P02LogY = N3.frac (-122313124971) (2076710130581) := rfl
  have hInt2 : (2076710130581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2076710130581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4312724966457754071397561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-122313124971 : Int) * (-122313124971 : Int) * (4312724966457754071397561 : Int) = (14960500540171463750841 : Int) * 2076710130581 * 2076710130581 := rfl
  have hBridge6 : (q11EdgeS003G019082P02LogY * q11EdgeS003G019082P02LogY) = N3.frac (14960500540171463750841) (4312724966457754071397561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P02LogY ^ 2) = (q11EdgeS003G019082P02LogY * q11EdgeS003G019082P02LogY) := pow_two q11EdgeS003G019082P02LogY
  have hBridge8 : (q11EdgeS003G019082P02LogY ^ 2) = N3.frac (14960500540171463750841) (4312724966457754071397561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P02LogH0 = N3.frac (575072338919711088582021029656661967082816591376985261321358209550783137264184313589798873262449906655990346598802678123647532) (574406762584070034059825757118276182014761020441889847645408564200422226757150914675534726331602200744392950002875944867263385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P02LogH1 = N3.frac (133466724696918386753176164762906851998043227300759609538003537709365360270881790482306825073146617601) (399566469263532193460107373068228644738712951141000933009656929959843506130207583898319672548681896355) := rfl
  have hInt19 : (4312724966457754071397561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (399566469263532193460107373068228644738712951141000933009656929959843506130207583898319672548681896355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (574406762584070034059825757118276182014761020441889847645408564200422226757150914675534726331602200744392950002875944867263385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14960500540171463750841 : Int) * (133466724696918386753176164762906851998043227300759609538003537709365360270881790482306825073146617601 : Int) * (574406762584070034059825757118276182014761020441889847645408564200422226757150914675534726331602200744392950002875944867263385 : Int) = (665576335641054522195272538385785068055570935095413675949645350360910507033398914264146930847705911597396595926733256384147 : Int) * 4312724966457754071397561 * 399566469263532193460107373068228644738712951141000933009656929959843506130207583898319672548681896355 := rfl
  have hBridge23 : ((q11EdgeS003G019082P02LogY ^ 2) * q11EdgeS003G019082P02LogH1) = N3.frac (665576335641054522195272538385785068055570935095413675949645350360910507033398914264146930847705911597396595926733256384147) (574406762584070034059825757118276182014761020441889847645408564200422226757150914675534726331602200744392950002875944867263385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (574406762584070034059825757118276182014761020441889847645408564200422226757150914675534726331602200744392950002875944867263385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (574406762584070034059825757118276182014761020441889847645408564200422226757150914675534726331602200744392950002875944867263385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 574406762584070034059825757118276182014761020441889847645408564200422226757150914675534726331602200744392950002875944867263385 + (665576335641054522195272538385785068055570935095413675949645350360910507033398914264146930847705911597396595926733256384147 : Int) * 1) * (574406762584070034059825757118276182014761020441889847645408564200422226757150914675534726331602200744392950002875944867263385 : Int) = (575072338919711088582021029656661967082816591376985261321358209550783137264184313589798873262449906655990346598802678123647532 : Int) * 1 * 574406762584070034059825757118276182014761020441889847645408564200422226757150914675534726331602200744392950002875944867263385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G019082P02LogY ^ 2) * q11EdgeS003G019082P02LogH1)) = N3.frac (575072338919711088582021029656661967082816591376985261321358209550783137264184313589798873262449906655990346598802678123647532) (574406762584070034059825757118276182014761020441889847645408564200422226757150914675534726331602200744392950002875944867263385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (574406762584070034059825757118276182014761020441889847645408564200422226757150914675534726331602200744392950002875944867263385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (574406762584070034059825757118276182014761020441889847645408564200422226757150914675534726331602200744392950002875944867263385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (575072338919711088582021029656661967082816591376985261321358209550783137264184313589798873262449906655990346598802678123647532 : Int) * 574406762584070034059825757118276182014761020441889847645408564200422226757150914675534726331602200744392950002875944867263385 = (575072338919711088582021029656661967082816591376985261321358209550783137264184313589798873262449906655990346598802678123647532 : Int) * 574406762584070034059825757118276182014761020441889847645408564200422226757150914675534726331602200744392950002875944867263385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G019082P02LogY ^ 2) * q11EdgeS003G019082P02LogH1)) = q11EdgeS003G019082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P02LogY ^ 2) 0 5 q11EdgeS003G019082P02LogH1 q11EdgeS003G019082P02LogH0 q11EdgeS003G019082P02LogH1_exact hBridge32
theorem q11EdgeS003G019082P02LogP0_exact : (q11EdgeS003G019082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G019082P02LogP0 := by
  have hBridge1 : q11EdgeS003G019082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G019082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G019082P02LogP1_exact : (q11EdgeS003G019082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G019082P02LogP1 := by
  have hBridge1 : q11EdgeS003G019082P02LogP1 = N3.frac (14960500540171463750841) (4312724966457754071397561) := rfl
  have hBridge2 : q11EdgeS003G019082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G019082P02LogY = N3.frac (-122313124971) (2076710130581) := rfl
  have hInt4 : (2076710130581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2076710130581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4312724966457754071397561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-122313124971 : Int) * (-122313124971 : Int) * (4312724966457754071397561 : Int) = (14960500540171463750841 : Int) * 2076710130581 * 2076710130581 := rfl
  have hBridge8 : (q11EdgeS003G019082P02LogY * q11EdgeS003G019082P02LogY) = N3.frac (14960500540171463750841) (4312724966457754071397561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P02LogY ^ 2) = (q11EdgeS003G019082P02LogY * q11EdgeS003G019082P02LogY) := pow_two q11EdgeS003G019082P02LogY
  have hBridge10 : (q11EdgeS003G019082P02LogY ^ 2) = N3.frac (14960500540171463750841) (4312724966457754071397561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4312724966457754071397561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4312724966457754071397561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (14960500540171463750841 : Int) * (4312724966457754071397561 : Int) = (14960500540171463750841 : Int) * 1 * 4312724966457754071397561 := rfl
  have hBridge15 : (q11EdgeS003G019082P02LogP0 * (q11EdgeS003G019082P02LogY ^ 2)) = N3.frac (14960500540171463750841) (4312724966457754071397561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4312724966457754071397561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4312724966457754071397561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14960500540171463750841 : Int) * 4312724966457754071397561 = (14960500540171463750841 : Int) * 4312724966457754071397561 := rfl
  have hBridge19 : (q11EdgeS003G019082P02LogP0 * (q11EdgeS003G019082P02LogY ^ 2)) = q11EdgeS003G019082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P02LogY ^ 2) 0 q11EdgeS003G019082P02LogP0 q11EdgeS003G019082P02LogP1 q11EdgeS003G019082P02LogP0_exact hBridge19
theorem q11EdgeS003G019082P02LogP2_exact : (q11EdgeS003G019082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G019082P02LogP2 := by
  have hBridge1 : q11EdgeS003G019082P02LogP2 = N3.frac (223816576412470658674123811726132464528207281) (18599596636308035980218354462296895373599716748721) := rfl
  have hBridge2 : q11EdgeS003G019082P02LogP1 = N3.frac (14960500540171463750841) (4312724966457754071397561) := rfl
  have hBridge3 : q11EdgeS003G019082P02LogY = N3.frac (-122313124971) (2076710130581) := rfl
  have hInt4 : (2076710130581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2076710130581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4312724966457754071397561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-122313124971 : Int) * (-122313124971 : Int) * (4312724966457754071397561 : Int) = (14960500540171463750841 : Int) * 2076710130581 * 2076710130581 := rfl
  have hBridge8 : (q11EdgeS003G019082P02LogY * q11EdgeS003G019082P02LogY) = N3.frac (14960500540171463750841) (4312724966457754071397561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P02LogY ^ 2) = (q11EdgeS003G019082P02LogY * q11EdgeS003G019082P02LogY) := pow_two q11EdgeS003G019082P02LogY
  have hBridge10 : (q11EdgeS003G019082P02LogY ^ 2) = N3.frac (14960500540171463750841) (4312724966457754071397561) := hBridge9.trans hBridge8
  have hInt11 : (4312724966457754071397561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4312724966457754071397561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18599596636308035980218354462296895373599716748721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14960500540171463750841 : Int) * (14960500540171463750841 : Int) * (18599596636308035980218354462296895373599716748721 : Int) = (223816576412470658674123811726132464528207281 : Int) * 4312724966457754071397561 * 4312724966457754071397561 := rfl
  have hBridge15 : (q11EdgeS003G019082P02LogP1 * (q11EdgeS003G019082P02LogY ^ 2)) = N3.frac (223816576412470658674123811726132464528207281) (18599596636308035980218354462296895373599716748721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18599596636308035980218354462296895373599716748721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18599596636308035980218354462296895373599716748721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (223816576412470658674123811726132464528207281 : Int) * 18599596636308035980218354462296895373599716748721 = (223816576412470658674123811726132464528207281 : Int) * 18599596636308035980218354462296895373599716748721 := rfl
  have hBridge19 : (q11EdgeS003G019082P02LogP1 * (q11EdgeS003G019082P02LogY ^ 2)) = q11EdgeS003G019082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P02LogY ^ 2) 1 q11EdgeS003G019082P02LogP1 q11EdgeS003G019082P02LogP2 q11EdgeS003G019082P02LogP1_exact hBridge19
theorem q11EdgeS003G019082P02LogP3_exact : (q11EdgeS003G019082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G019082P02LogP3 := by
  have hBridge1 : q11EdgeS003G019082P02LogP3 = N3.frac (3348408012318094981520458476019786188353570643658857543845786073321) (80214944779449329924936363539272012698382404799048957556283598783529269481) := rfl
  have hBridge2 : q11EdgeS003G019082P02LogP2 = N3.frac (223816576412470658674123811726132464528207281) (18599596636308035980218354462296895373599716748721) := rfl
  have hBridge3 : q11EdgeS003G019082P02LogY = N3.frac (-122313124971) (2076710130581) := rfl
  have hInt4 : (2076710130581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2076710130581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4312724966457754071397561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-122313124971 : Int) * (-122313124971 : Int) * (4312724966457754071397561 : Int) = (14960500540171463750841 : Int) * 2076710130581 * 2076710130581 := rfl
  have hBridge8 : (q11EdgeS003G019082P02LogY * q11EdgeS003G019082P02LogY) = N3.frac (14960500540171463750841) (4312724966457754071397561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P02LogY ^ 2) = (q11EdgeS003G019082P02LogY * q11EdgeS003G019082P02LogY) := pow_two q11EdgeS003G019082P02LogY
  have hBridge10 : (q11EdgeS003G019082P02LogY ^ 2) = N3.frac (14960500540171463750841) (4312724966457754071397561) := hBridge9.trans hBridge8
  have hInt11 : (18599596636308035980218354462296895373599716748721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4312724966457754071397561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (80214944779449329924936363539272012698382404799048957556283598783529269481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (223816576412470658674123811726132464528207281 : Int) * (14960500540171463750841 : Int) * (80214944779449329924936363539272012698382404799048957556283598783529269481 : Int) = (3348408012318094981520458476019786188353570643658857543845786073321 : Int) * 18599596636308035980218354462296895373599716748721 * 4312724966457754071397561 := rfl
  have hBridge15 : (q11EdgeS003G019082P02LogP2 * (q11EdgeS003G019082P02LogY ^ 2)) = N3.frac (3348408012318094981520458476019786188353570643658857543845786073321) (80214944779449329924936363539272012698382404799048957556283598783529269481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (80214944779449329924936363539272012698382404799048957556283598783529269481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (80214944779449329924936363539272012698382404799048957556283598783529269481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3348408012318094981520458476019786188353570643658857543845786073321 : Int) * 80214944779449329924936363539272012698382404799048957556283598783529269481 = (3348408012318094981520458476019786188353570643658857543845786073321 : Int) * 80214944779449329924936363539272012698382404799048957556283598783529269481 := rfl
  have hBridge19 : (q11EdgeS003G019082P02LogP2 * (q11EdgeS003G019082P02LogY ^ 2)) = q11EdgeS003G019082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P02LogY ^ 2) 2 q11EdgeS003G019082P02LogP2 q11EdgeS003G019082P02LogP3 q11EdgeS003G019082P02LogP2_exact hBridge19
theorem q11EdgeS003G019082P02LogP4_exact : (q11EdgeS003G019082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G019082P02LogP4 := by
  have hBridge1 : q11EdgeS003G019082P02LogP4 = N3.frac (50093859876999317219946226948288784713024478517772435593344970573143987189543699701412961) (345944995033361206458967422569894930509708182806061413861174831134063641671175397314562487055135841) := rfl
  have hBridge2 : q11EdgeS003G019082P02LogP3 = N3.frac (3348408012318094981520458476019786188353570643658857543845786073321) (80214944779449329924936363539272012698382404799048957556283598783529269481) := rfl
  have hBridge3 : q11EdgeS003G019082P02LogY = N3.frac (-122313124971) (2076710130581) := rfl
  have hInt4 : (2076710130581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2076710130581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4312724966457754071397561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-122313124971 : Int) * (-122313124971 : Int) * (4312724966457754071397561 : Int) = (14960500540171463750841 : Int) * 2076710130581 * 2076710130581 := rfl
  have hBridge8 : (q11EdgeS003G019082P02LogY * q11EdgeS003G019082P02LogY) = N3.frac (14960500540171463750841) (4312724966457754071397561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P02LogY ^ 2) = (q11EdgeS003G019082P02LogY * q11EdgeS003G019082P02LogY) := pow_two q11EdgeS003G019082P02LogY
  have hBridge10 : (q11EdgeS003G019082P02LogY ^ 2) = N3.frac (14960500540171463750841) (4312724966457754071397561) := hBridge9.trans hBridge8
  have hInt11 : (80214944779449329924936363539272012698382404799048957556283598783529269481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4312724966457754071397561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (345944995033361206458967422569894930509708182806061413861174831134063641671175397314562487055135841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3348408012318094981520458476019786188353570643658857543845786073321 : Int) * (14960500540171463750841 : Int) * (345944995033361206458967422569894930509708182806061413861174831134063641671175397314562487055135841 : Int) = (50093859876999317219946226948288784713024478517772435593344970573143987189543699701412961 : Int) * 80214944779449329924936363539272012698382404799048957556283598783529269481 * 4312724966457754071397561 := rfl
  have hBridge15 : (q11EdgeS003G019082P02LogP3 * (q11EdgeS003G019082P02LogY ^ 2)) = N3.frac (50093859876999317219946226948288784713024478517772435593344970573143987189543699701412961) (345944995033361206458967422569894930509708182806061413861174831134063641671175397314562487055135841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (345944995033361206458967422569894930509708182806061413861174831134063641671175397314562487055135841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (345944995033361206458967422569894930509708182806061413861174831134063641671175397314562487055135841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50093859876999317219946226948288784713024478517772435593344970573143987189543699701412961 : Int) * 345944995033361206458967422569894930509708182806061413861174831134063641671175397314562487055135841 = (50093859876999317219946226948288784713024478517772435593344970573143987189543699701412961 : Int) * 345944995033361206458967422569894930509708182806061413861174831134063641671175397314562487055135841 := rfl
  have hBridge19 : (q11EdgeS003G019082P02LogP3 * (q11EdgeS003G019082P02LogY ^ 2)) = q11EdgeS003G019082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P02LogY ^ 2) 3 q11EdgeS003G019082P02LogP3 q11EdgeS003G019082P02LogP4 q11EdgeS003G019082P02LogP3_exact hBridge19
theorem q11EdgeS003G019082P02LogP5_exact : (q11EdgeS003G019082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G019082P02LogP5 := by
  have hBridge1 : q11EdgeS003G019082P02LogP5 = N3.frac (749429217749121899957250604865364896428025883871701641163457942552719751879035639322071658569583338040552050201) (1491965617101480607947599369138379693544833819329584019858204062858239550018573804352038250211953768167254415591885571083801) := rfl
  have hBridge2 : q11EdgeS003G019082P02LogP4 = N3.frac (50093859876999317219946226948288784713024478517772435593344970573143987189543699701412961) (345944995033361206458967422569894930509708182806061413861174831134063641671175397314562487055135841) := rfl
  have hBridge3 : q11EdgeS003G019082P02LogY = N3.frac (-122313124971) (2076710130581) := rfl
  have hInt4 : (2076710130581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2076710130581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4312724966457754071397561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-122313124971 : Int) * (-122313124971 : Int) * (4312724966457754071397561 : Int) = (14960500540171463750841 : Int) * 2076710130581 * 2076710130581 := rfl
  have hBridge8 : (q11EdgeS003G019082P02LogY * q11EdgeS003G019082P02LogY) = N3.frac (14960500540171463750841) (4312724966457754071397561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P02LogY ^ 2) = (q11EdgeS003G019082P02LogY * q11EdgeS003G019082P02LogY) := pow_two q11EdgeS003G019082P02LogY
  have hBridge10 : (q11EdgeS003G019082P02LogY ^ 2) = N3.frac (14960500540171463750841) (4312724966457754071397561) := hBridge9.trans hBridge8
  have hInt11 : (345944995033361206458967422569894930509708182806061413861174831134063641671175397314562487055135841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4312724966457754071397561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1491965617101480607947599369138379693544833819329584019858204062858239550018573804352038250211953768167254415591885571083801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50093859876999317219946226948288784713024478517772435593344970573143987189543699701412961 : Int) * (14960500540171463750841 : Int) * (1491965617101480607947599369138379693544833819329584019858204062858239550018573804352038250211953768167254415591885571083801 : Int) = (749429217749121899957250604865364896428025883871701641163457942552719751879035639322071658569583338040552050201 : Int) * 345944995033361206458967422569894930509708182806061413861174831134063641671175397314562487055135841 * 4312724966457754071397561 := rfl
  have hBridge15 : (q11EdgeS003G019082P02LogP4 * (q11EdgeS003G019082P02LogY ^ 2)) = N3.frac (749429217749121899957250604865364896428025883871701641163457942552719751879035639322071658569583338040552050201) (1491965617101480607947599369138379693544833819329584019858204062858239550018573804352038250211953768167254415591885571083801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1491965617101480607947599369138379693544833819329584019858204062858239550018573804352038250211953768167254415591885571083801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1491965617101480607947599369138379693544833819329584019858204062858239550018573804352038250211953768167254415591885571083801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (749429217749121899957250604865364896428025883871701641163457942552719751879035639322071658569583338040552050201 : Int) * 1491965617101480607947599369138379693544833819329584019858204062858239550018573804352038250211953768167254415591885571083801 = (749429217749121899957250604865364896428025883871701641163457942552719751879035639322071658569583338040552050201 : Int) * 1491965617101480607947599369138379693544833819329584019858204062858239550018573804352038250211953768167254415591885571083801 := rfl
  have hBridge19 : (q11EdgeS003G019082P02LogP4 * (q11EdgeS003G019082P02LogY ^ 2)) = q11EdgeS003G019082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P02LogY ^ 2) 4 q11EdgeS003G019082P02LogP4 q11EdgeS003G019082P02LogP5 q11EdgeS003G019082P02LogP4_exact hBridge19
theorem q11EdgeS003G019082P02LogP6_exact : (q11EdgeS003G019082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G019082P02LogP6 := by
  have hBridge1 : q11EdgeS003G019082P02LogP6 = N3.frac (11211836216956015713501374623304424706572556775748252494386475028438394768470820727800184590381025993347604148865137902429755987969041) (6434437365970105309073847130164990311014614472801733855999089695684489531214655525090829672977085054026933310831730039084529578322661409429518009361) := rfl
  have hBridge2 : q11EdgeS003G019082P02LogP5 = N3.frac (749429217749121899957250604865364896428025883871701641163457942552719751879035639322071658569583338040552050201) (1491965617101480607947599369138379693544833819329584019858204062858239550018573804352038250211953768167254415591885571083801) := rfl
  have hBridge3 : q11EdgeS003G019082P02LogY = N3.frac (-122313124971) (2076710130581) := rfl
  have hInt4 : (2076710130581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2076710130581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4312724966457754071397561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-122313124971 : Int) * (-122313124971 : Int) * (4312724966457754071397561 : Int) = (14960500540171463750841 : Int) * 2076710130581 * 2076710130581 := rfl
  have hBridge8 : (q11EdgeS003G019082P02LogY * q11EdgeS003G019082P02LogY) = N3.frac (14960500540171463750841) (4312724966457754071397561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P02LogY ^ 2) = (q11EdgeS003G019082P02LogY * q11EdgeS003G019082P02LogY) := pow_two q11EdgeS003G019082P02LogY
  have hBridge10 : (q11EdgeS003G019082P02LogY ^ 2) = N3.frac (14960500540171463750841) (4312724966457754071397561) := hBridge9.trans hBridge8
  have hInt11 : (1491965617101480607947599369138379693544833819329584019858204062858239550018573804352038250211953768167254415591885571083801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4312724966457754071397561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6434437365970105309073847130164990311014614472801733855999089695684489531214655525090829672977085054026933310831730039084529578322661409429518009361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (749429217749121899957250604865364896428025883871701641163457942552719751879035639322071658569583338040552050201 : Int) * (14960500540171463750841 : Int) * (6434437365970105309073847130164990311014614472801733855999089695684489531214655525090829672977085054026933310831730039084529578322661409429518009361 : Int) = (11211836216956015713501374623304424706572556775748252494386475028438394768470820727800184590381025993347604148865137902429755987969041 : Int) * 1491965617101480607947599369138379693544833819329584019858204062858239550018573804352038250211953768167254415591885571083801 * 4312724966457754071397561 := rfl
  have hBridge15 : (q11EdgeS003G019082P02LogP5 * (q11EdgeS003G019082P02LogY ^ 2)) = N3.frac (11211836216956015713501374623304424706572556775748252494386475028438394768470820727800184590381025993347604148865137902429755987969041) (6434437365970105309073847130164990311014614472801733855999089695684489531214655525090829672977085054026933310831730039084529578322661409429518009361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6434437365970105309073847130164990311014614472801733855999089695684489531214655525090829672977085054026933310831730039084529578322661409429518009361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6434437365970105309073847130164990311014614472801733855999089695684489531214655525090829672977085054026933310831730039084529578322661409429518009361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11211836216956015713501374623304424706572556775748252494386475028438394768470820727800184590381025993347604148865137902429755987969041 : Int) * 6434437365970105309073847130164990311014614472801733855999089695684489531214655525090829672977085054026933310831730039084529578322661409429518009361 = (11211836216956015713501374623304424706572556775748252494386475028438394768470820727800184590381025993347604148865137902429755987969041 : Int) * 6434437365970105309073847130164990311014614472801733855999089695684489531214655525090829672977085054026933310831730039084529578322661409429518009361 := rfl
  have hBridge19 : (q11EdgeS003G019082P02LogP5 * (q11EdgeS003G019082P02LogY ^ 2)) = q11EdgeS003G019082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P02LogY ^ 2) 5 q11EdgeS003G019082P02LogP5 q11EdgeS003G019082P02LogP6 q11EdgeS003G019082P02LogP5_exact hBridge19
def q11EdgeS003G019082P02LogPositive : QI := ⟨((697289814031 : Rat) / 549755813888), ((43580613377 : Rat) / 34359738368)⟩
theorem q11EdgeS003G019082P02LogPositive_exact : logPos q11EdgeS003G019082P02LogArgument q11EdgeS003G019082P02LogK = q11EdgeS003G019082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G019082P02LogArgument q11EdgeS003G019082P02LogK q11EdgeS003G019082P02LogDown q11EdgeS003G019082P02LogUp q11EdgeS003G019082P02LogY q11EdgeS003G019082P02LogH0 q11EdgeS003G019082P02LogP6 q11EdgeS003G019082P02LogPositive
    q11EdgeS003G019082P02LogDown_exact q11EdgeS003G019082P02LogUp_exact q11EdgeS003G019082P02LogY_exact q11EdgeS003G019082P02LogH0_exact q11EdgeS003G019082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P02LogDown = N3.frac (977198502805) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G019082P02LogUp = N3.frac (488599251403) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G019082P02LogY = N3.frac (-122313124971) (2076710130581) := rfl
  have hBridge7 : q11EdgeS003G019082P02LogH0 = N3.frac (575072338919711088582021029656661967082816591376985261321358209550783137264184313589798873262449906655990346598802678123647532) (574406762584070034059825757118276182014761020441889847645408564200422226757150914675534726331602200744392950002875944867263385) := rfl
  have hBridge8 : q11EdgeS003G019082P02LogP6 = N3.frac (11211836216956015713501374623304424706572556775748252494386475028438394768470820727800184590381025993347604148865137902429755987969041) (6434437365970105309073847130164990311014614472801733855999089695684489531214655525090829672977085054026933310831730039084529578322661409429518009361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (977198502805 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 977198502804 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G019082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2076710130581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2076710130580 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-122313124971 : Int) * 1 < (0 : Int) * 2076710130581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122313124970 rfl
  have hBridge16 : q11EdgeS003G019082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G019082P02LogY) = N3.frac (122313124971) (2076710130581) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-122313124971) (2076710130581))
  have hInt18 : (2076710130581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (574406762584070034059825757118276182014761020441889847645408564200422226757150914675534726331602200744392950002875944867263385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1192876342932573545422829865631202520213496482431385875826114614745754564384177668191353310766101705414835258604048307790838300975470076685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-122313124971 : Int) * (575072338919711088582021029656661967082816591376985261321358209550783137264184313589798873262449906655990346598802678123647532 : Int) * (1192876342932573545422829865631202520213496482431385875826114614745754564384177668191353310766101705414835258604048307790838300975470076685 : Int) = (-70338894857651889512947189384145392402503234047765439241224379276241743639113622990486923216105025914441431969308956768307188371871721572 : Int) * 2076710130581 * 574406762584070034059825757118276182014761020441889847645408564200422226757150914675534726331602200744392950002875944867263385 := rfl
  have hBridge22 : (q11EdgeS003G019082P02LogY * q11EdgeS003G019082P02LogH0) = N3.frac (-70338894857651889512947189384145392402503234047765439241224379276241743639113622990486923216105025914441431969308956768307188371871721572) (1192876342932573545422829865631202520213496482431385875826114614745754564384177668191353310766101705414835258604048307790838300975470076685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1192876342932573545422829865631202520213496482431385875826114614745754564384177668191353310766101705414835258604048307790838300975470076685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1192876342932573545422829865631202520213496482431385875826114614745754564384177668191353310766101705414835258604048307790838300975470076685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-70338894857651889512947189384145392402503234047765439241224379276241743639113622990486923216105025914441431969308956768307188371871721572 : Int) * (1192876342932573545422829865631202520213496482431385875826114614745754564384177668191353310766101705414835258604048307790838300975470076685 : Int) = (-140677789715303779025894378768290784805006468095530878482448758552483487278227245980973846432210051828882863938617913536614376743743443144 : Int) * 1 * 1192876342932573545422829865631202520213496482431385875826114614745754564384177668191353310766101705414835258604048307790838300975470076685 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G019082P02LogY * q11EdgeS003G019082P02LogH0)) = N3.frac (-140677789715303779025894378768290784805006468095530878482448758552483487278227245980973846432210051828882863938617913536614376743743443144) (1192876342932573545422829865631202520213496482431385875826114614745754564384177668191353310766101705414835258604048307790838300975470076685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2076710130581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6434437365970105309073847130164990311014614472801733855999089695684489531214655525090829672977085054026933310831730039084529578322661409429518009361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13362461262499043082149070437856969132861759824411461189015078212142067806545114751052310012053871829569016115828340751185373654295411042527823849935973490368741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (122313124971 : Int) * (11211836216956015713501374623304424706572556775748252494386475028438394768470820727800184590381025993347604148865137902429755987969041 : Int) * (13362461262499043082149070437856969132861759824411461189015078212142067806545114751052310012053871829569016115828340751185373654295411042527823849935973490368741 : Int) = (1371354724358925019175733366280522148112269141991088829380755396125556158290604106246361151720142876831524920903579700085039548705492884312022811 : Int) * 2076710130581 * 6434437365970105309073847130164990311014614472801733855999089695684489531214655525090829672977085054026933310831730039084529578322661409429518009361 := rfl
  have hBridge32 : ((-q11EdgeS003G019082P02LogY) * q11EdgeS003G019082P02LogP6) = N3.frac (1371354724358925019175733366280522148112269141991088829380755396125556158290604106246361151720142876831524920903579700085039548705492884312022811) (13362461262499043082149070437856969132861759824411461189015078212142067806545114751052310012053871829569016115828340751185373654295411042527823849935973490368741) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2076710130581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2076710130581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4312724966457754071397561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-122313124971 : Int) * (-122313124971 : Int) * (4312724966457754071397561 : Int) = (14960500540171463750841 : Int) * 2076710130581 * 2076710130581 := rfl
  have hBridge37 : (q11EdgeS003G019082P02LogY * q11EdgeS003G019082P02LogY) = N3.frac (14960500540171463750841) (4312724966457754071397561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G019082P02LogY ^ 2) = (q11EdgeS003G019082P02LogY * q11EdgeS003G019082P02LogY) := pow_two q11EdgeS003G019082P02LogY
  have hBridge39 : (q11EdgeS003G019082P02LogY ^ 2) = N3.frac (14960500540171463750841) (4312724966457754071397561) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4312724966457754071397561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4312724966457754071397561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4312724966457754071397561 - (14960500540171463750841 : Int) * 1) * (4312724966457754071397561 : Int) = (4297764465917582607646720 : Int) * 1 * 4312724966457754071397561 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G019082P02LogY ^ 2)) = N3.frac (4297764465917582607646720) (4312724966457754071397561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (13362461262499043082149070437856969132861759824411461189015078212142067806545114751052310012053871829569016115828340751185373654295411042527823849935973490368741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4312724966457754071397561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (13316107945167093661988195957870582065743377754128801586066418457020777602377528180824718351894525099821635951890670572358835293388093695549692001420696690360320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4297764465917582607646720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1371354724358925019175733366280522148112269141991088829380755396125556158290604106246361151720142876831524920903579700085039548705492884312022811 : Int) * 4312724966457754071397561 * (13316107945167093661988195957870582065743377754128801586066418457020777602377528180824718351894525099821635951890670572358835293388093695549692001420696690360320 : Int) = (1371354724358925019175733366280522148112269141991088829380755396125556158290604106246361151720142876831524920903579700085039548705492884312022811 : Int) * 13362461262499043082149070437856969132861759824411461189015078212142067806545114751052310012053871829569016115828340751185373654295411042527823849935973490368741 * (4297764465917582607646720 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G019082P02LogY) * q11EdgeS003G019082P02LogP6) / ((1 : Rat) - (q11EdgeS003G019082P02LogY ^ 2))) = N3.frac (1371354724358925019175733366280522148112269141991088829380755396125556158290604106246361151720142876831524920903579700085039548705492884312022811) (13316107945167093661988195957870582065743377754128801586066418457020777602377528180824718351894525099821635951890670572358835293388093695549692001420696690360320) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (13316107945167093661988195957870582065743377754128801586066418457020777602377528180824718351894525099821635951890670572358835293388093695549692001420696690360320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (6658053972583546830994097978935291032871688877064400793033209228510388801188764090412359175947262549910817975945335286179417646694046847774846000710348345180160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1371354724358925019175733366280522148112269141991088829380755396125556158290604106246361151720142876831524920903579700085039548705492884312022811 : Int) * (6658053972583546830994097978935291032871688877064400793033209228510388801188764090412359175947262549910817975945335286179417646694046847774846000710348345180160 : Int) = (1371354724358925019175733366280522148112269141991088829380755396125556158290604106246361151720142876831524920903579700085039548705492884312022811 : Int) * 1 * 13316107945167093661988195957870582065743377754128801586066418457020777602377528180824718351894525099821635951890670572358835293388093695549692001420696690360320 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G019082P02LogY) * q11EdgeS003G019082P02LogP6) / ((1 : Rat) - (q11EdgeS003G019082P02LogY ^ 2)))) = N3.frac (1371354724358925019175733366280522148112269141991088829380755396125556158290604106246361151720142876831524920903579700085039548705492884312022811) (6658053972583546830994097978935291032871688877064400793033209228510388801188764090412359175947262549910817975945335286179417646694046847774846000710348345180160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G019082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G019082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G019082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G019082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((488599251403 : Int) * 1099511627776 - (977198502805 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G019082P02LogUp - q11EdgeS003G019082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (977198502805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (977198502805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (977198502805 : Int) = (1 : Int) * 1099511627776 * (977198502805 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G019082P02LogUp - q11EdgeS003G019082P02LogDown) / q11EdgeS003G019082P02LogDown) = N3.frac (1) (977198502805) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1192876342932573545422829865631202520213496482431385875826114614745754564384177668191353310766101705414835258604048307790838300975470076685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6658053972583546830994097978935291032871688877064400793033209228510388801188764090412359175947262549910817975945335286179417646694046847774846000710348345180160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (14647718739683803028187015553657640272317715529541681744673060302722855362615280998907190187083977609803799547079737629594718822726903065104661201562766359396352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-140677789715303779025894378768290784805006468095530878482448758552483487278227245980973846432210051828882863938617913536614376743743443144 : Int) * 6658053972583546830994097978935291032871688877064400793033209228510388801188764090412359175947262549910817975945335286179417646694046847774846000710348345180160 - (1371354724358925019175733366280522148112269141991088829380755396125556158290604106246361151720142876831524920903579700085039548705492884312022811 : Int) * 1192876342932573545422829865631202520213496482431385875826114614745754564384177668191353310766101705414835258604048307790838300975470076685) * (14647718739683803028187015553657640272317715529541681744673060302722855362615280998907190187083977609803799547079737629594718822726903065104661201562766359396352 : Int) = (-1727428587949313134987955148017396324528831167344759197986840186863697879011343566749584453297453087979909176817792889124260798228463523743106029761321360616149 : Int) * 1192876342932573545422829865631202520213496482431385875826114614745754564384177668191353310766101705414835258604048307790838300975470076685 * 6658053972583546830994097978935291032871688877064400793033209228510388801188764090412359175947262549910817975945335286179417646694046847774846000710348345180160 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G019082P02LogY * q11EdgeS003G019082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G019082P02LogY) * q11EdgeS003G019082P02LogP6) / ((1 : Rat) - (q11EdgeS003G019082P02LogY ^ 2))))) = N3.frac (-1727428587949313134987955148017396324528831167344759197986840186863697879011343566749584453297453087979909176817792889124260798228463523743106029761321360616149) (14647718739683803028187015553657640272317715529541681744673060302722855362615280998907190187083977609803799547079737629594718822726903065104661201562766359396352) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G019082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (14647718739683803028187015553657640272317715529541681744673060302722855362615280998907190187083977609803799547079737629594718822726903065104661201562766359396352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6984576577989484323590762879208393226775033726473656532608537818299701386745110034421534627477635197545909665622586073682174121249629528572397805005438976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1727428587949313134987955148017396324528831167344759197986840186863697879011343566749584453297453087979909176817792889124260798228463523743106029761321360616149 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 14647718739683803028187015553657640272317715529541681744673060302722855362615280998907190187083977609803799547079737629594718822726903065104661201562766359396352) * (6984576577989484323590762879208393226775033726473656532608537818299701386745110034421534627477635197545909665622586073682174121249629528572397805005438976000000000000000000000 : Int) = (8858976986000296588053464062678045153314266155281703144744867960061971396781384086172734247701351554490559940928830679495946542288240409221676836317231775955573658128766008359 : Int) * 14647718739683803028187015553657640272317715529541681744673060302722855362615280998907190187083977609803799547079737629594718822726903065104661201562766359396352 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G019082P02LogY * q11EdgeS003G019082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G019082P02LogY) * q11EdgeS003G019082P02LogP6) / ((1 : Rat) - (q11EdgeS003G019082P02LogY ^ 2))))) + ((q11EdgeS003G019082P02LogK : Rat) * L2.lo)) = N3.frac (8858976986000296588053464062678045153314266155281703144744867960061971396781384086172734247701351554490559940928830679495946542288240409221676836317231775955573658128766008359) (6984576577989484323590762879208393226775033726473656532608537818299701386745110034421534627477635197545909665622586073682174121249629528572397805005438976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1192876342932573545422829865631202520213496482431385875826114614745754564384177668191353310766101705414835258604048307790838300975470076685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6658053972583546830994097978935291032871688877064400793033209228510388801188764090412359175947262549910817975945335286179417646694046847774846000710348345180160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (73238593698419015140935077768288201361588577647708408723365301513614276813076404994535950935419888049018997735398688147973594113634515325523306007813831796981760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-140677789715303779025894378768290784805006468095530878482448758552483487278227245980973846432210051828882863938617913536614376743743443144 : Int) * 6658053972583546830994097978935291032871688877064400793033209228510388801188764090412359175947262549910817975945335286179417646694046847774846000710348345180160 + (1371354724358925019175733366280522148112269141991088829380755396125556158290604106246361151720142876831524920903579700085039548705492884312022811 : Int) * 1192876342932573545422829865631202520213496482431385875826114614745754564384177668191353310766101705414835258604048307790838300975470076685) * (73238593698419015140935077768288201361588577647708408723365301513614276813076404994535950935419888049018997735398688147973594113634515325523306007813831796981760 : Int) = (-8637142939746535505135839843736559756510097665236537520013077130364243018438003071512439873196928019954208040945674152073044112388915747845458627963151938578903 : Int) * 1192876342932573545422829865631202520213496482431385875826114614745754564384177668191353310766101705414835258604048307790838300975470076685 * 6658053972583546830994097978935291032871688877064400793033209228510388801188764090412359175947262549910817975945335286179417646694046847774846000710348345180160 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G019082P02LogY * q11EdgeS003G019082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082P02LogY) * q11EdgeS003G019082P02LogP6) / ((1 : Rat) - (q11EdgeS003G019082P02LogY ^ 2))))) = N3.frac (-8637142939746535505135839843736559756510097665236537520013077130364243018438003071512439873196928019954208040945674152073044112388915747845458627963151938578903) (73238593698419015140935077768288201361588577647708408723365301513614276813076404994535950935419888049018997735398688147973594113634515325523306007813831796981760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (73238593698419015140935077768288201361588577647708408723365301513614276813076404994535950935419888049018997735398688147973594113634515325523306007813831796981760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (977198502805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (73238593698419015140935077768288201361588577647708408723365301513614276813076404994535950935419888049018997735398688147973594113634515325523306007813831796981760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8637142939746535505135839843736559756510097665236537520013077130364243018438003071512439873196928019954208040945674152073044112388915747845458627963151938578903 : Int) * 977198502805 + (1 : Int) * 73238593698419015140935077768288201361588577647708408723365301513614276813076404994535950935419888049018997735398688147973594113634515325523306007813831796981760) * (73238593698419015140935077768288201361588577647708408723365301513614276813076404994535950935419888049018997735398688147973594113634515325523306007813831796981760 : Int) = (-8637142939671587996018509790459948834238527902911037230844929514903606064792937486742643931312798711578850139704380715014380394425347583111450324382426001664471 : Int) * 73238593698419015140935077768288201361588577647708408723365301513614276813076404994535950935419888049018997735398688147973594113634515325523306007813831796981760 * 977198502805 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G019082P02LogY * q11EdgeS003G019082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082P02LogY) * q11EdgeS003G019082P02LogP6) / ((1 : Rat) - (q11EdgeS003G019082P02LogY ^ 2))))) + ((q11EdgeS003G019082P02LogUp - q11EdgeS003G019082P02LogDown) / q11EdgeS003G019082P02LogDown)) = N3.frac (-8637142939671587996018509790459948834238527902911037230844929514903606064792937486742643931312798711578850139704380715014380394425347583111450324382426001664471) (73238593698419015140935077768288201361588577647708408723365301513614276813076404994535950935419888049018997735398688147973594113634515325523306007813831796981760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G019082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (73238593698419015140935077768288201361588577647708408723365301513614276813076404994535950935419888049018997735398688147973594113634515325523306007813831796981760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6984576577989484323590762879208393226775033726473656532608537818299701386745110034421534627477635197545909665622586073682174121249629528572397805005438976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8637142939671587996018509790459948834238527902911037230844929514903606064792937486742643931312798711578850139704380715014380394425347583111450324382426001664471 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 73238593698419015140935077768288201361588577647708408723365301513614276813076404994535950935419888049018997735398688147973594113634515325523306007813831796981760) * (6984576577989484323590762879208393226775033726473656532608537818299701386745110034421534627477635197545909665622586073682174121249629528572397805005438976000000000000000000000 : Int) = (8858976986007447016736529776276665646124276883102036164174308322487804159281242079301749873540644036705465455288822087529790688271723476915389739592859849845050492618171417561 : Int) * 73238593698419015140935077768288201361588577647708408723365301513614276813076404994535950935419888049018997735398688147973594113634515325523306007813831796981760 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G019082P02LogY * q11EdgeS003G019082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082P02LogY) * q11EdgeS003G019082P02LogP6) / ((1 : Rat) - (q11EdgeS003G019082P02LogY ^ 2))))) + ((q11EdgeS003G019082P02LogUp - q11EdgeS003G019082P02LogDown) / q11EdgeS003G019082P02LogDown)) + ((q11EdgeS003G019082P02LogK : Rat) * L2.hi)) = N3.frac (8858976986007447016736529776276665646124276883102036164174308322487804159281242079301749873540644036705465455288822087529790688271723476915389739592859849845050492618171417561) (6984576577989484323590762879208393226775033726473656532608537818299701386745110034421534627477635197545909665622586073682174121249629528572397805005438976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6984576577989484323590762879208393226775033726473656532608537818299701386745110034421534627477635197545909665622586073682174121249629528572397805005438976000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1394579628062 : Int) * 6984576577989484323590762879208393226775033726473656532608537818299701386745110034421534627477635197545909665622586073682174121249629528572397805005438976000000000000000000000 ≤ (8858976986000296588053464062678045153314266155281703144744867960061971396781384086172734247701351554490559940928830679495946542288240409221676836317231775955573658128766008359 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4176681409057438485378257153629707663552834421696665699868231137990815201197508487761614976248926422960151478609017093391993514359326779403134062065986197026448061022112579584 rfl
  have hInt115 : (8858976986000296588053464062678045153314266155281703144744867960061971396781384086172734247701351554490559940928830679495946542288240409221676836317231775955573658128766008359 : Int) * 1099511627776 < ((1394579628062 : Int)+1) * 6984576577989484323590762879208393226775033726473656532608537818299701386745110034421534627477635197545909665622586073682174121249629528572397805005438976000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2807895168932045838212505725578685563222199304776990832740306680308886185547601546659919651228708774585758187013568980290180606890302749169263742939452778973551938977887420415 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G019082P02LogY * q11EdgeS003G019082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G019082P02LogY) * q11EdgeS003G019082P02LogP6) / ((1 : Rat) - (q11EdgeS003G019082P02LogY ^ 2))))) + ((q11EdgeS003G019082P02LogK : Rat) * L2.lo))) = N3.frac (1394579628062) 1099511627776 := root129_rdn_cert (1394579628062 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6984576577989484323590762879208393226775033726473656532608537818299701386745110034421534627477635197545909665622586073682174121249629528572397805005438976000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1394579628064 : Int)-1) * 6984576577989484323590762879208393226775033726473656532608537818299701386745110034421534627477635197545909665622586073682174121249629528572397805005438976000000000000000000000 < (8858976986007447016736529776276665646124276883102036164174308322487804159281242079301749873540644036705465455288822087529790688271723476915389739592859849845050492618171417561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5054084311681736926581731032027514090534647358488016834802462088260786808580992796439923649041583169406937709652611668697859563157969732631402168042825027516327359092501774335 rfl
  have hInt119 : (8858976986007447016736529776276665646124276883102036164174308322487804159281242079301749873540644036705465455288822087529790688271723476915389739592859849845050492618171417561 : Int) * 1099511627776 ≤ (1394579628064 : Int) * 6984576577989484323590762879208393226775033726473656532608537818299701386745110034421534627477635197545909665622586073682174121249629528572397805005438976000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1930492266307747397009031847180879136240386367985639697806075730038914578164117237981610978436052028138971955969974404984314558091659795940995636962613948483672640907498225664 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G019082P02LogY * q11EdgeS003G019082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082P02LogY) * q11EdgeS003G019082P02LogP6) / ((1 : Rat) - (q11EdgeS003G019082P02LogY ^ 2))))) + ((q11EdgeS003G019082P02LogUp - q11EdgeS003G019082P02LogDown) / q11EdgeS003G019082P02LogDown)) + ((q11EdgeS003G019082P02LogK : Rat) * L2.hi))) = N3.frac (1394579628064) 1099511627776 := root129_rup_cert (1394579628064 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G019082P02LogPositive.lo = N3.frac (697289814031) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G019082P02LogPositive.hi = N3.frac (43580613377) (34359738368) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1394579628062 : Int) * 549755813888 = (697289814031 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G019082P02LogY * q11EdgeS003G019082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G019082P02LogY) * q11EdgeS003G019082P02LogP6) / ((1 : Rat) - (q11EdgeS003G019082P02LogY ^ 2))))) + ((q11EdgeS003G019082P02LogK : Rat) * L2.lo))) = q11EdgeS003G019082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1394579628064 : Int) * 34359738368 = (43580613377 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G019082P02LogY * q11EdgeS003G019082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082P02LogY) * q11EdgeS003G019082P02LogP6) / ((1 : Rat) - (q11EdgeS003G019082P02LogY ^ 2))))) + ((q11EdgeS003G019082P02LogUp - q11EdgeS003G019082P02LogDown) / q11EdgeS003G019082P02LogDown)) + ((q11EdgeS003G019082P02LogK : Rat) * L2.hi))) = q11EdgeS003G019082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G019082P02LogValue : QI := ⟨((697289814031 : Rat) / 549755813888), ((43580613377 : Rat) / 34359738368)⟩
theorem q11EdgeS003G019082P02LogValue_exact : logI q11EdgeS003G019082P02LogArgument = q11EdgeS003G019082P02LogValue := by
  refine q11LogI082_exact q11EdgeS003G019082P02LogArgument q11EdgeS003G019082P02LogK q11EdgeS003G019082P02LogPositive q11EdgeS003G019082P02LogValue q11EdgeS003G019082P02LogK_exact q11EdgeS003G019082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P02LogArgument = N3.frac (5756774370336770424832490499535358573396761) (1619333313675035703899554933184694025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1619333313675035703899554933184694025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1619333313675035703899554933184694024999999 rfl
  have hInt7 : (0 : Int) * 1619333313675035703899554933184694025000000 < (5756774370336770424832490499535358573396761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5756774370336770424832490499535358573396760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G019082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G019082P02LogPositive.lo = N3.frac (697289814031) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G019082P02LogPositive.hi = N3.frac (43580613377) (34359738368) := rfl
  have hBridge11 : q11EdgeS003G019082P02LogValue.lo = N3.frac (697289814031) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G019082P02LogValue.hi = N3.frac (43580613377) (34359738368) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (697289814031 : Int) * 549755813888 = (697289814031 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G019082P02LogPositive.lo = q11EdgeS003G019082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (43580613377 : Int) * 34359738368 = (43580613377 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS003G019082P02LogPositive.hi = q11EdgeS003G019082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G019082P02AtanMagnitude : Rat := ((2368350811903594722181 : Rat) / 384303008175000000000)
def q11EdgeS003G019082P02AtanReduced : Rat := ((384303008175000000000 : Rat) / 2368350811903594722181)
def q11EdgeS003G019082P02AtanRatio : Rat := ((-831138779203594722181 : Rat) / 9857706255789378888724)
def q11EdgeS003G019082P02AtanDown : Rat := ((-92703792173 : Rat) / 1099511627776)
def q11EdgeS003G019082P02AtanUp : Rat := ((-23175948043 : Rat) / 274877906944)
def q11EdgeS003G019082P02AtanIndex : Nat := 1
theorem q11EdgeS003G019082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G019082P02AtanArgument = q11EdgeS003G019082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G019082P02AtanArgument = N3.frac (2368350811903594722181) (384303008175000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (384303008175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384303008174999999999 rfl
  have hInt5 : (0 : Int) * 384303008175000000000 ≤ (2368350811903594722181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2368350811903594722181 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G019082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G019082P02AtanMagnitude = N3.frac (2368350811903594722181) (384303008175000000000) := rfl
  have hInt8 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2368350811903594722181 : Int) * 384303008175000000000 = (2368350811903594722181 : Int) * 384303008175000000000 := rfl
  have hBridge11 : q11EdgeS003G019082P02AtanArgument = q11EdgeS003G019082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G019082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G019082P02AtanMagnitude = q11EdgeS003G019082P02AtanReduced := by
  have hBridge1 : q11EdgeS003G019082P02AtanMagnitude = N3.frac (2368350811903594722181) (384303008175000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (384303008175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384303008174999999999 rfl
  have hInt5 : (1 : Int) * 384303008175000000000 < (2368350811903594722181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1984047803728594722180 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G019082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2368350811903594722181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2368350811903594722181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 384303008175000000000 * (2368350811903594722181 : Int) = (384303008175000000000 : Int) * 1 * (2368350811903594722181 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G019082P02AtanMagnitude) = N3.frac (384303008175000000000) (2368350811903594722181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G019082P02AtanReduced = N3.frac (384303008175000000000) (2368350811903594722181) := rfl
  have hInt14 : (2368350811903594722181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2368350811903594722181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (384303008175000000000 : Int) * 2368350811903594722181 = (384303008175000000000 : Int) * 2368350811903594722181 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G019082P02AtanMagnitude) = q11EdgeS003G019082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G019082P02AtanIndex_exact : atIdx q11EdgeS003G019082P02AtanReduced = q11EdgeS003G019082P02AtanIndex := by
  have hBridge1 : q11EdgeS003G019082P02AtanReduced = N3.frac (384303008175000000000) (2368350811903594722181) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2368350811903594722181 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2368350811903594722180 rfl
  have hInt12 : (1 : Int) * 2368350811903594722181 ≤ (384303008175000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 706073253496405277819 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G019082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2368350811903594722181 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2368350811903594722180 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (384303008175000000000 : Int) * 8 < (3 : Int) * 2368350811903594722181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4030628370310784166542 rfl
  have hBridge25 : q11EdgeS003G019082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G019082P02AtanIndex]
theorem q11EdgeS003G019082P02AtanRatio_exact : (q11EdgeS003G019082P02AtanReduced - (q11EdgeS003G019082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G019082P02AtanReduced * ((q11EdgeS003G019082P02AtanIndex : Rat) / 4)) = q11EdgeS003G019082P02AtanRatio := by
  have hBridge1 : q11EdgeS003G019082P02AtanReduced = N3.frac (384303008175000000000) (2368350811903594722181) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G019082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G019082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G019082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G019082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2368350811903594722181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9473403247614378888724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((384303008175000000000 : Int) * 4 - (1 : Int) * 2368350811903594722181) * (9473403247614378888724 : Int) = (-831138779203594722181 : Int) * 2368350811903594722181 * 4 := rfl
  have hBridge16 : (q11EdgeS003G019082P02AtanReduced - ((q11EdgeS003G019082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-831138779203594722181) (9473403247614378888724) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2368350811903594722181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2368350811903594722181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (384303008175000000000 : Int) * (1 : Int) * (2368350811903594722181 : Int) = (96075752043750000000 : Int) * 2368350811903594722181 * 4 := rfl
  have hBridge22 : (q11EdgeS003G019082P02AtanReduced * ((q11EdgeS003G019082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (96075752043750000000) (2368350811903594722181) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2368350811903594722181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2368350811903594722181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2368350811903594722181 + (96075752043750000000 : Int) * 1) * (2368350811903594722181 : Int) = (2464426563947344722181 : Int) * 1 * 2368350811903594722181 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G019082P02AtanReduced * ((q11EdgeS003G019082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2464426563947344722181) (2368350811903594722181) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9473403247614378888724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2368350811903594722181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9857706255789378888724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2464426563947344722181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-831138779203594722181 : Int) * 2368350811903594722181 * (9857706255789378888724 : Int) = (-831138779203594722181 : Int) * 9473403247614378888724 * (2464426563947344722181 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G019082P02AtanReduced - ((q11EdgeS003G019082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G019082P02AtanReduced * ((q11EdgeS003G019082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-831138779203594722181) (9857706255789378888724) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G019082P02AtanRatio = N3.frac (-831138779203594722181) (9857706255789378888724) := rfl
  have hInt35 : (9857706255789378888724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9857706255789378888724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-831138779203594722181 : Int) * 9857706255789378888724 = (-831138779203594722181 : Int) * 9857706255789378888724 := rfl
  have hBridge38 : ((q11EdgeS003G019082P02AtanReduced - ((q11EdgeS003G019082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G019082P02AtanReduced * ((q11EdgeS003G019082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G019082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G019082P02AtanDown_exact : rdn q11EdgeS003G019082P02AtanRatio = q11EdgeS003G019082P02AtanDown := by
  have hBridge1 : q11EdgeS003G019082P02AtanRatio = N3.frac (-831138779203594722181) (9857706255789378888724) := rfl
  have hInt2 : 0 < (9857706255789378888724 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-92703792173 : Int) * 9857706255789378888724 ≤ (-831138779203594722181 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9278668665189586257796 rfl
  have hInt4 : (-831138779203594722181 : Int) * 1099511627776 < ((-92703792173 : Int)+1) * 9857706255789378888724 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 579037590599792630927 rfl
  have hBridge5 : (rdn q11EdgeS003G019082P02AtanRatio) = N3.frac (-92703792173) 1099511627776 := root129_rdn_cert (-92703792173 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G019082P02AtanDown = N3.frac (-92703792173) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-92703792173 : Int) * 1099511627776 = (-92703792173 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G019082P02AtanRatio) = q11EdgeS003G019082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G019082P02AtanUp_exact : rup q11EdgeS003G019082P02AtanRatio = q11EdgeS003G019082P02AtanUp := by
  have hBridge1 : q11EdgeS003G019082P02AtanRatio = N3.frac (-831138779203594722181) (9857706255789378888724) := rfl
  have hInt2 : 0 < (9857706255789378888724 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-92703792172 : Int)-1) * 9857706255789378888724 < (-831138779203594722181 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9278668665189586257795 rfl
  have hInt4 : (-831138779203594722181 : Int) * 1099511627776 ≤ (-92703792172 : Int) * 9857706255789378888724 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 579037590599792630928 rfl
  have hBridge5 : (rup q11EdgeS003G019082P02AtanRatio) = N3.frac (-92703792172) 1099511627776 := root129_rup_cert (-92703792172 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G019082P02AtanUp = N3.frac (-23175948043) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-92703792172 : Int) * 274877906944 = (-23175948043 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G019082P02AtanRatio) = q11EdgeS003G019082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G019082P02AtanH0 : Rat := ((8926383863146769295788321694897264247782458695981113855319764943700369697973844570077067181948105142159583988361734421628653 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G019082P02AtanH1 : Rat := ((2456595463813580271113556222943431563839881801470257664108745974317856635580775185147620627206344603 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G019082P02AtanH2 : Rat := ((1218241924754466918696273688937525165672470632340503108749298129561622256413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G019082P02AtanH3 : Rat := ((143893323558778545816536680356893259795079325860399 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G019082P02AtanH4 : Rat := ((13220838078011627937210575 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G019082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G019082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G019082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G019082P02AtanP1 : Rat := ((8593993083254776061929 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G019082P02AtanP2 : Rat := ((73856717115030932316928522115946049643201041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G019082P02AtanP3 : Rat := ((634724116038480471196296637898581263240523081194718499775613268089 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G019082P02AtanP4 : Rat := ((5454814663009703041987203723993127804735160953433864722960576973846444246981597143483681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G019082P02AtanP5 : Rat := ((46878639484342120103116264746262012996638560433451935713596758798788226150019262572196742202530050809256880649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G019082P02AtanP6 : Rat := ((402874703480830422128146438591387195131648700710655206077433773624617658942159007617972955489314350779356028753125298457698985711921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G019082P02AtanH6_exact : hsum (-q11EdgeS003G019082P02AtanDown ^ 2) 6 0 = q11EdgeS003G019082P02AtanH6 := by
  have hBridge1 : q11EdgeS003G019082P02AtanDown = N3.frac (-92703792173) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-92703792173 : Int) * (-92703792173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8593993083254776061929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082P02AtanDown * q11EdgeS003G019082P02AtanDown) = N3.frac (8593993083254776061929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P02AtanDown ^ 2) = (q11EdgeS003G019082P02AtanDown * q11EdgeS003G019082P02AtanDown) := pow_two q11EdgeS003G019082P02AtanDown
  have hBridge8 : (q11EdgeS003G019082P02AtanDown ^ 2) = N3.frac (8593993083254776061929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P02AtanDown ^ 2)) = N3.frac (-8593993083254776061929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8593993083254776061929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G019082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G019082P02AtanH5_exact : hsum (-q11EdgeS003G019082P02AtanDown ^ 2) 5 1 = q11EdgeS003G019082P02AtanH5 := by
  have hBridge1 : q11EdgeS003G019082P02AtanDown = N3.frac (-92703792173) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-92703792173 : Int) * (-92703792173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8593993083254776061929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082P02AtanDown * q11EdgeS003G019082P02AtanDown) = N3.frac (8593993083254776061929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P02AtanDown ^ 2) = (q11EdgeS003G019082P02AtanDown * q11EdgeS003G019082P02AtanDown) := pow_two q11EdgeS003G019082P02AtanDown
  have hBridge8 : (q11EdgeS003G019082P02AtanDown ^ 2) = N3.frac (8593993083254776061929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P02AtanDown ^ 2)) = N3.frac (-8593993083254776061929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8593993083254776061929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8593993083254776061929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P02AtanDown ^ 2)) * q11EdgeS003G019082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G019082P02AtanDown ^ 2)) * q11EdgeS003G019082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G019082P02AtanDown ^ 2)) * q11EdgeS003G019082P02AtanH6)) = q11EdgeS003G019082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P02AtanDown ^ 2) 5 0 q11EdgeS003G019082P02AtanH6 q11EdgeS003G019082P02AtanH5 q11EdgeS003G019082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c932df66abea2c32 : q11EdgeS003G019082P02AtanH4 = N3.frac (13220838078011627937210575) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G019082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P02AtanH4_exact : hsum (-q11EdgeS003G019082P02AtanDown ^ 2) 4 2 = q11EdgeS003G019082P02AtanH4 := by
  have hBridge1 : q11EdgeS003G019082P02AtanDown = N3.frac (-92703792173) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-92703792173 : Int) * (-92703792173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8593993083254776061929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082P02AtanDown * q11EdgeS003G019082P02AtanDown) = N3.frac (8593993083254776061929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P02AtanDown ^ 2) = (q11EdgeS003G019082P02AtanDown * q11EdgeS003G019082P02AtanDown) := pow_two q11EdgeS003G019082P02AtanDown
  have hBridge8 : (q11EdgeS003G019082P02AtanDown ^ 2) = N3.frac (8593993083254776061929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P02AtanDown ^ 2)) = N3.frac (-8593993083254776061929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8593993083254776061929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P02AtanH4 = N3.frac (13220838078011627937210575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c932df66abea2c32
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8593993083254776061929 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8593993083254776061929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P02AtanDown ^ 2)) * q11EdgeS003G019082P02AtanH5) = N3.frac (-8593993083254776061929) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8593993083254776061929 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13220838078011627937210575 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G019082P02AtanDown ^ 2)) * q11EdgeS003G019082P02AtanH5)) = N3.frac (13220838078011627937210575) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13220838078011627937210575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13220838078011627937210575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G019082P02AtanDown ^ 2)) * q11EdgeS003G019082P02AtanH5)) = q11EdgeS003G019082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P02AtanDown ^ 2) 4 1 q11EdgeS003G019082P02AtanH5 q11EdgeS003G019082P02AtanH4 q11EdgeS003G019082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e727b02ef3776bf1 : q11EdgeS003G019082P02AtanH3 = N3.frac (143893323558778545816536680356893259795079325860399) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G019082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P02AtanH3_exact : hsum (-q11EdgeS003G019082P02AtanDown ^ 2) 3 3 = q11EdgeS003G019082P02AtanH3 := by
  have hBridge1 : q11EdgeS003G019082P02AtanDown = N3.frac (-92703792173) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-92703792173 : Int) * (-92703792173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8593993083254776061929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082P02AtanDown * q11EdgeS003G019082P02AtanDown) = N3.frac (8593993083254776061929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P02AtanDown ^ 2) = (q11EdgeS003G019082P02AtanDown * q11EdgeS003G019082P02AtanDown) := pow_two q11EdgeS003G019082P02AtanDown
  have hBridge8 : (q11EdgeS003G019082P02AtanDown ^ 2) = N3.frac (8593993083254776061929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P02AtanDown ^ 2)) = N3.frac (-8593993083254776061929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8593993083254776061929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P02AtanH3 = N3.frac (143893323558778545816536680356893259795079325860399) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e727b02ef3776bf1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P02AtanH4 = N3.frac (13220838078011627937210575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c932df66abea2c32
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8593993083254776061929 : Int) * (13220838078011627937210575 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-113619790997263297946874011716965592979713699175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P02AtanDown ^ 2)) * q11EdgeS003G019082P02AtanH4) = N3.frac (-113619790997263297946874011716965592979713699175) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-113619790997263297946874011716965592979713699175 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143893323558778545816536680356893259795079325860399 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G019082P02AtanDown ^ 2)) * q11EdgeS003G019082P02AtanH4)) = N3.frac (143893323558778545816536680356893259795079325860399) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143893323558778545816536680356893259795079325860399 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143893323558778545816536680356893259795079325860399 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G019082P02AtanDown ^ 2)) * q11EdgeS003G019082P02AtanH4)) = q11EdgeS003G019082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P02AtanDown ^ 2) 3 2 q11EdgeS003G019082P02AtanH4 q11EdgeS003G019082P02AtanH3 q11EdgeS003G019082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6c141626cf735b4b : q11EdgeS003G019082P02AtanH2 = N3.frac (1218241924754466918696273688937525165672470632340503108749298129561622256413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G019082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P02AtanH2_exact : hsum (-q11EdgeS003G019082P02AtanDown ^ 2) 2 4 = q11EdgeS003G019082P02AtanH2 := by
  have hBridge1 : q11EdgeS003G019082P02AtanDown = N3.frac (-92703792173) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-92703792173 : Int) * (-92703792173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8593993083254776061929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082P02AtanDown * q11EdgeS003G019082P02AtanDown) = N3.frac (8593993083254776061929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P02AtanDown ^ 2) = (q11EdgeS003G019082P02AtanDown * q11EdgeS003G019082P02AtanDown) := pow_two q11EdgeS003G019082P02AtanDown
  have hBridge8 : (q11EdgeS003G019082P02AtanDown ^ 2) = N3.frac (8593993083254776061929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P02AtanDown ^ 2)) = N3.frac (-8593993083254776061929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8593993083254776061929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P02AtanH2 = N3.frac (1218241924754466918696273688937525165672470632340503108749298129561622256413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6c141626cf735b4b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P02AtanH3 = N3.frac (143893323558778545816536680356893259795079325860399) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e727b02ef3776bf1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8593993083254776061929 : Int) * (143893323558778545816536680356893259795079325860399 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1236618227390684340990295815463473159195141638860165845794993586832649671 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P02AtanDown ^ 2)) * q11EdgeS003G019082P02AtanH3) = N3.frac (-1236618227390684340990295815463473159195141638860165845794993586832649671) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1236618227390684340990295815463473159195141638860165845794993586832649671 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218241924754466918696273688937525165672470632340503108749298129561622256413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G019082P02AtanDown ^ 2)) * q11EdgeS003G019082P02AtanH3)) = N3.frac (1218241924754466918696273688937525165672470632340503108749298129561622256413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218241924754466918696273688937525165672470632340503108749298129561622256413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218241924754466918696273688937525165672470632340503108749298129561622256413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G019082P02AtanDown ^ 2)) * q11EdgeS003G019082P02AtanH3)) = q11EdgeS003G019082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P02AtanDown ^ 2) 2 3 q11EdgeS003G019082P02AtanH3 q11EdgeS003G019082P02AtanH2 q11EdgeS003G019082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_316448430f604791 : q11EdgeS003G019082P02AtanH1 = N3.frac (2456595463813580271113556222943431563839881801470257664108745974317856635580775185147620627206344603) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G019082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P02AtanH1_exact : hsum (-q11EdgeS003G019082P02AtanDown ^ 2) 1 5 = q11EdgeS003G019082P02AtanH1 := by
  have hBridge1 : q11EdgeS003G019082P02AtanDown = N3.frac (-92703792173) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-92703792173 : Int) * (-92703792173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8593993083254776061929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082P02AtanDown * q11EdgeS003G019082P02AtanDown) = N3.frac (8593993083254776061929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P02AtanDown ^ 2) = (q11EdgeS003G019082P02AtanDown * q11EdgeS003G019082P02AtanDown) := pow_two q11EdgeS003G019082P02AtanDown
  have hBridge8 : (q11EdgeS003G019082P02AtanDown ^ 2) = N3.frac (8593993083254776061929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P02AtanDown ^ 2)) = N3.frac (-8593993083254776061929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8593993083254776061929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P02AtanH1 = N3.frac (2456595463813580271113556222943431563839881801470257664108745974317856635580775185147620627206344603) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_316448430f604791
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P02AtanH2 = N3.frac (1218241924754466918696273688937525165672470632340503108749298129561622256413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6c141626cf735b4b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8593993083254776061929 : Int) * (1218241924754466918696273688937525165672470632340503108749298129561622256413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-10469562675070874052693847682401128526241921851676285180087082716807147695864650128900583205400677 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P02AtanDown ^ 2)) * q11EdgeS003G019082P02AtanH2) = N3.frac (-10469562675070874052693847682401128526241921851676285180087082716807147695864650128900583205400677) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-10469562675070874052693847682401128526241921851676285180087082716807147695864650128900583205400677 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2456595463813580271113556222943431563839881801470257664108745974317856635580775185147620627206344603 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G019082P02AtanDown ^ 2)) * q11EdgeS003G019082P02AtanH2)) = N3.frac (2456595463813580271113556222943431563839881801470257664108745974317856635580775185147620627206344603) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2456595463813580271113556222943431563839881801470257664108745974317856635580775185147620627206344603 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2456595463813580271113556222943431563839881801470257664108745974317856635580775185147620627206344603 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G019082P02AtanDown ^ 2)) * q11EdgeS003G019082P02AtanH2)) = q11EdgeS003G019082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P02AtanDown ^ 2) 1 4 q11EdgeS003G019082P02AtanH2 q11EdgeS003G019082P02AtanH1 q11EdgeS003G019082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0e43170ad9cbe0f6 : q11EdgeS003G019082P02AtanH0 = N3.frac (8926383863146769295788321694897264247782458695981113855319764943700369697973844570077067181948105142159583988361734421628653) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G019082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P02AtanH0_exact : hsum (-q11EdgeS003G019082P02AtanDown ^ 2) 0 6 = q11EdgeS003G019082P02AtanH0 := by
  have hBridge1 : q11EdgeS003G019082P02AtanDown = N3.frac (-92703792173) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-92703792173 : Int) * (-92703792173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8593993083254776061929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082P02AtanDown * q11EdgeS003G019082P02AtanDown) = N3.frac (8593993083254776061929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P02AtanDown ^ 2) = (q11EdgeS003G019082P02AtanDown * q11EdgeS003G019082P02AtanDown) := pow_two q11EdgeS003G019082P02AtanDown
  have hBridge8 : (q11EdgeS003G019082P02AtanDown ^ 2) = N3.frac (8593993083254776061929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P02AtanDown ^ 2)) = N3.frac (-8593993083254776061929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8593993083254776061929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P02AtanH0 = N3.frac (8926383863146769295788321694897264247782458695981113855319764943700369697973844570077067181948105142159583988361734421628653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0e43170ad9cbe0f6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P02AtanH1 = N3.frac (2456595463813580271113556222943431563839881801470257664108745974317856635580775185147620627206344603) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_316448430f604791
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8593993083254776061929 : Int) * (2456595463813580271113556222943431563839881801470257664108745974317856635580775185147620627206344603 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-21111964424368967369438236093171896769971876172145616638469726712974312314510169314653967167572443765820502523835642919187 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P02AtanDown ^ 2)) * q11EdgeS003G019082P02AtanH1) = N3.frac (-21111964424368967369438236093171896769971876172145616638469726712974312314510169314653967167572443765820502523835642919187) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-21111964424368967369438236093171896769971876172145616638469726712974312314510169314653967167572443765820502523835642919187 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8926383863146769295788321694897264247782458695981113855319764943700369697973844570077067181948105142159583988361734421628653 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G019082P02AtanDown ^ 2)) * q11EdgeS003G019082P02AtanH1)) = N3.frac (8926383863146769295788321694897264247782458695981113855319764943700369697973844570077067181948105142159583988361734421628653) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8926383863146769295788321694897264247782458695981113855319764943700369697973844570077067181948105142159583988361734421628653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8926383863146769295788321694897264247782458695981113855319764943700369697973844570077067181948105142159583988361734421628653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G019082P02AtanDown ^ 2)) * q11EdgeS003G019082P02AtanH1)) = q11EdgeS003G019082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P02AtanDown ^ 2) 0 5 q11EdgeS003G019082P02AtanH1 q11EdgeS003G019082P02AtanH0 q11EdgeS003G019082P02AtanH1_exact hBridge33
theorem q11EdgeS003G019082P02AtanP0_exact : (q11EdgeS003G019082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G019082P02AtanP0 := by
  have hBridge1 : q11EdgeS003G019082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G019082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_89a51fd84d2e0dfb : q11EdgeS003G019082P02AtanP1 = N3.frac (8593993083254776061929) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G019082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P02AtanP1_exact : (q11EdgeS003G019082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G019082P02AtanP1 := by
  have hBridge1 : q11EdgeS003G019082P02AtanP1 = N3.frac (8593993083254776061929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_89a51fd84d2e0dfb
  have hBridge2 : q11EdgeS003G019082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G019082P02AtanDown = N3.frac (-92703792173) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-92703792173 : Int) * (-92703792173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8593993083254776061929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G019082P02AtanDown * q11EdgeS003G019082P02AtanDown) = N3.frac (8593993083254776061929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P02AtanDown ^ 2) = (q11EdgeS003G019082P02AtanDown * q11EdgeS003G019082P02AtanDown) := pow_two q11EdgeS003G019082P02AtanDown
  have hBridge10 : (q11EdgeS003G019082P02AtanDown ^ 2) = N3.frac (8593993083254776061929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8593993083254776061929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8593993083254776061929 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P02AtanP0 * (q11EdgeS003G019082P02AtanDown ^ 2)) = N3.frac (8593993083254776061929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8593993083254776061929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8593993083254776061929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P02AtanP0 * (q11EdgeS003G019082P02AtanDown ^ 2)) = q11EdgeS003G019082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P02AtanDown ^ 2) 0 q11EdgeS003G019082P02AtanP0 q11EdgeS003G019082P02AtanP1 q11EdgeS003G019082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_78c9e05d293ac9f8 : q11EdgeS003G019082P02AtanP2 = N3.frac (73856717115030932316928522115946049643201041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G019082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P02AtanP2_exact : (q11EdgeS003G019082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G019082P02AtanP2 := by
  have hBridge1 : q11EdgeS003G019082P02AtanP2 = N3.frac (73856717115030932316928522115946049643201041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_78c9e05d293ac9f8
  have hBridge2 : q11EdgeS003G019082P02AtanP1 = N3.frac (8593993083254776061929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_89a51fd84d2e0dfb
  have hBridge3 : q11EdgeS003G019082P02AtanDown = N3.frac (-92703792173) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-92703792173 : Int) * (-92703792173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8593993083254776061929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G019082P02AtanDown * q11EdgeS003G019082P02AtanDown) = N3.frac (8593993083254776061929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P02AtanDown ^ 2) = (q11EdgeS003G019082P02AtanDown * q11EdgeS003G019082P02AtanDown) := pow_two q11EdgeS003G019082P02AtanDown
  have hBridge10 : (q11EdgeS003G019082P02AtanDown ^ 2) = N3.frac (8593993083254776061929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8593993083254776061929 : Int) * (8593993083254776061929 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (73856717115030932316928522115946049643201041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P02AtanP1 * (q11EdgeS003G019082P02AtanDown ^ 2)) = N3.frac (73856717115030932316928522115946049643201041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (73856717115030932316928522115946049643201041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (73856717115030932316928522115946049643201041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P02AtanP1 * (q11EdgeS003G019082P02AtanDown ^ 2)) = q11EdgeS003G019082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P02AtanDown ^ 2) 1 q11EdgeS003G019082P02AtanP1 q11EdgeS003G019082P02AtanP2 q11EdgeS003G019082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a48ca2b3d74b661e : q11EdgeS003G019082P02AtanP3 = N3.frac (634724116038480471196296637898581263240523081194718499775613268089) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G019082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P02AtanP3_exact : (q11EdgeS003G019082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G019082P02AtanP3 := by
  have hBridge1 : q11EdgeS003G019082P02AtanP3 = N3.frac (634724116038480471196296637898581263240523081194718499775613268089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a48ca2b3d74b661e
  have hBridge2 : q11EdgeS003G019082P02AtanP2 = N3.frac (73856717115030932316928522115946049643201041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_78c9e05d293ac9f8
  have hBridge3 : q11EdgeS003G019082P02AtanDown = N3.frac (-92703792173) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-92703792173 : Int) * (-92703792173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8593993083254776061929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G019082P02AtanDown * q11EdgeS003G019082P02AtanDown) = N3.frac (8593993083254776061929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P02AtanDown ^ 2) = (q11EdgeS003G019082P02AtanDown * q11EdgeS003G019082P02AtanDown) := pow_two q11EdgeS003G019082P02AtanDown
  have hBridge10 : (q11EdgeS003G019082P02AtanDown ^ 2) = N3.frac (8593993083254776061929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (73856717115030932316928522115946049643201041 : Int) * (8593993083254776061929 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (634724116038480471196296637898581263240523081194718499775613268089 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P02AtanP2 * (q11EdgeS003G019082P02AtanDown ^ 2)) = N3.frac (634724116038480471196296637898581263240523081194718499775613268089) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (634724116038480471196296637898581263240523081194718499775613268089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (634724116038480471196296637898581263240523081194718499775613268089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P02AtanP2 * (q11EdgeS003G019082P02AtanDown ^ 2)) = q11EdgeS003G019082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P02AtanDown ^ 2) 2 q11EdgeS003G019082P02AtanP2 q11EdgeS003G019082P02AtanP3 q11EdgeS003G019082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_eb622f681e084792 : q11EdgeS003G019082P02AtanP4 = N3.frac (5454814663009703041987203723993127804735160953433864722960576973846444246981597143483681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G019082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P02AtanP4_exact : (q11EdgeS003G019082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G019082P02AtanP4 := by
  have hBridge1 : q11EdgeS003G019082P02AtanP4 = N3.frac (5454814663009703041987203723993127804735160953433864722960576973846444246981597143483681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_eb622f681e084792
  have hBridge2 : q11EdgeS003G019082P02AtanP3 = N3.frac (634724116038480471196296637898581263240523081194718499775613268089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a48ca2b3d74b661e
  have hBridge3 : q11EdgeS003G019082P02AtanDown = N3.frac (-92703792173) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-92703792173 : Int) * (-92703792173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8593993083254776061929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G019082P02AtanDown * q11EdgeS003G019082P02AtanDown) = N3.frac (8593993083254776061929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P02AtanDown ^ 2) = (q11EdgeS003G019082P02AtanDown * q11EdgeS003G019082P02AtanDown) := pow_two q11EdgeS003G019082P02AtanDown
  have hBridge10 : (q11EdgeS003G019082P02AtanDown ^ 2) = N3.frac (8593993083254776061929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (634724116038480471196296637898581263240523081194718499775613268089 : Int) * (8593993083254776061929 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5454814663009703041987203723993127804735160953433864722960576973846444246981597143483681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P02AtanP3 * (q11EdgeS003G019082P02AtanDown ^ 2)) = N3.frac (5454814663009703041987203723993127804735160953433864722960576973846444246981597143483681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5454814663009703041987203723993127804735160953433864722960576973846444246981597143483681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5454814663009703041987203723993127804735160953433864722960576973846444246981597143483681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P02AtanP3 * (q11EdgeS003G019082P02AtanDown ^ 2)) = q11EdgeS003G019082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P02AtanDown ^ 2) 3 q11EdgeS003G019082P02AtanP3 q11EdgeS003G019082P02AtanP4 q11EdgeS003G019082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a348b5f9d1a9af93 : q11EdgeS003G019082P02AtanP5 = N3.frac (46878639484342120103116264746262012996638560433451935713596758798788226150019262572196742202530050809256880649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G019082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P02AtanP5_exact : (q11EdgeS003G019082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G019082P02AtanP5 := by
  have hBridge1 : q11EdgeS003G019082P02AtanP5 = N3.frac (46878639484342120103116264746262012996638560433451935713596758798788226150019262572196742202530050809256880649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a348b5f9d1a9af93
  have hBridge2 : q11EdgeS003G019082P02AtanP4 = N3.frac (5454814663009703041987203723993127804735160953433864722960576973846444246981597143483681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_eb622f681e084792
  have hBridge3 : q11EdgeS003G019082P02AtanDown = N3.frac (-92703792173) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-92703792173 : Int) * (-92703792173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8593993083254776061929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G019082P02AtanDown * q11EdgeS003G019082P02AtanDown) = N3.frac (8593993083254776061929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P02AtanDown ^ 2) = (q11EdgeS003G019082P02AtanDown * q11EdgeS003G019082P02AtanDown) := pow_two q11EdgeS003G019082P02AtanDown
  have hBridge10 : (q11EdgeS003G019082P02AtanDown ^ 2) = N3.frac (8593993083254776061929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5454814663009703041987203723993127804735160953433864722960576973846444246981597143483681 : Int) * (8593993083254776061929 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (46878639484342120103116264746262012996638560433451935713596758798788226150019262572196742202530050809256880649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P02AtanP4 * (q11EdgeS003G019082P02AtanDown ^ 2)) = N3.frac (46878639484342120103116264746262012996638560433451935713596758798788226150019262572196742202530050809256880649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46878639484342120103116264746262012996638560433451935713596758798788226150019262572196742202530050809256880649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (46878639484342120103116264746262012996638560433451935713596758798788226150019262572196742202530050809256880649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P02AtanP4 * (q11EdgeS003G019082P02AtanDown ^ 2)) = q11EdgeS003G019082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P02AtanDown ^ 2) 4 q11EdgeS003G019082P02AtanP4 q11EdgeS003G019082P02AtanP5 q11EdgeS003G019082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e829ad296e29ea15 : q11EdgeS003G019082P02AtanP6 = N3.frac (402874703480830422128146438591387195131648700710655206077433773624617658942159007617972955489314350779356028753125298457698985711921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G019082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P02AtanP6_exact : (q11EdgeS003G019082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G019082P02AtanP6 := by
  have hBridge1 : q11EdgeS003G019082P02AtanP6 = N3.frac (402874703480830422128146438591387195131648700710655206077433773624617658942159007617972955489314350779356028753125298457698985711921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e829ad296e29ea15
  have hBridge2 : q11EdgeS003G019082P02AtanP5 = N3.frac (46878639484342120103116264746262012996638560433451935713596758798788226150019262572196742202530050809256880649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a348b5f9d1a9af93
  have hBridge3 : q11EdgeS003G019082P02AtanDown = N3.frac (-92703792173) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-92703792173 : Int) * (-92703792173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8593993083254776061929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G019082P02AtanDown * q11EdgeS003G019082P02AtanDown) = N3.frac (8593993083254776061929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P02AtanDown ^ 2) = (q11EdgeS003G019082P02AtanDown * q11EdgeS003G019082P02AtanDown) := pow_two q11EdgeS003G019082P02AtanDown
  have hBridge10 : (q11EdgeS003G019082P02AtanDown ^ 2) = N3.frac (8593993083254776061929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46878639484342120103116264746262012996638560433451935713596758798788226150019262572196742202530050809256880649 : Int) * (8593993083254776061929 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (402874703480830422128146438591387195131648700710655206077433773624617658942159007617972955489314350779356028753125298457698985711921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P02AtanP5 * (q11EdgeS003G019082P02AtanDown ^ 2)) = N3.frac (402874703480830422128146438591387195131648700710655206077433773624617658942159007617972955489314350779356028753125298457698985711921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (402874703480830422128146438591387195131648700710655206077433773624617658942159007617972955489314350779356028753125298457698985711921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (402874703480830422128146438591387195131648700710655206077433773624617658942159007617972955489314350779356028753125298457698985711921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P02AtanP5 * (q11EdgeS003G019082P02AtanDown ^ 2)) = q11EdgeS003G019082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P02AtanDown ^ 2) 5 q11EdgeS003G019082P02AtanP5 q11EdgeS003G019082P02AtanP6 q11EdgeS003G019082P02AtanP5_exact hBridge19
def q11EdgeS003G019082P02AtanSeries : QI := ⟨((-13005170920737700124272213768586855388790254421621125815071578360875629651957214629124616815916142122707670907612021861763383897770599165456780293167499925478917 : Rat) / (45045 * 2 ^ 520)), ((-13005170920596822139094642004415494346387850224945421775468652839805797046764719554096788336811388888428864565049845830866872787366126025101578362767508205773307 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G019082P02AtanShifted : QI := ⟨((2371937697654403268379914435606828262203963234960972141253635120561881722995244663180696941696525800225263334403634734647357896052545050323805904381561094472957872553266565899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2371937697667838440030495468814907062120589585189312804884581016154074162776306663602873424068895628558800154011919804239401145445159643410571583774322225371066106682635660533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G019082P02AtanPositive : QI := ⟨((20789435280792658489942473159050491394808843228742613753003201310518542991408394989005732523630991722927876671985933290170828070014572451996532188204292718772418813049510351627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20789435280806093661666779132224911049992841643917754018539946526592740357910594419265854179432885833923771942248628536142302164750450016782602963257608553435570638941511167221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G019082P02AtanValue : QI := ⟨((775118495741 : Rat) / 549755813888), ((387559247871 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_aabcc51828ad2fbd : q11EdgeS003G019082P02AtanSeries.lo = N3.frac (-13005170920737700124272213768586855388790254421621125815071578360875629651957214629124616815916142122707670907612021861763383897770599165456780293167499925478917) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G019082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a9fe8de9543acedf : q11EdgeS003G019082P02AtanSeries.hi = N3.frac (-13005170920596822139094642004415494346387850224945421775468652839805797046764719554096788336811388888428864565049845830866872787366126025101578362767508205773307) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G019082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P02AtanSeries_exact : atser q11EdgeS003G019082P02AtanRatio = q11EdgeS003G019082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G019082P02AtanRatio q11EdgeS003G019082P02AtanDown q11EdgeS003G019082P02AtanUp q11EdgeS003G019082P02AtanH0 q11EdgeS003G019082P02AtanP6 q11EdgeS003G019082P02AtanSeries
    q11EdgeS003G019082P02AtanDown_exact q11EdgeS003G019082P02AtanUp_exact q11EdgeS003G019082P02AtanH0_exact q11EdgeS003G019082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P02AtanDown = N3.frac (-92703792173) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G019082P02AtanUp = N3.frac (-23175948043) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G019082P02AtanH0 = N3.frac (8926383863146769295788321694897264247782458695981113855319764943700369697973844570077067181948105142159583988361734421628653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0e43170ad9cbe0f6
  have hBridge7 : q11EdgeS003G019082P02AtanP6 = N3.frac (402874703480830422128146438591387195131648700710655206077433773624617658942159007617972955489314350779356028753125298457698985711921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e829ad296e29ea15
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-92703792173 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92703792172 rfl
  have hBridge11 : q11EdgeS003G019082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-92703792173 : Int) * (8926383863146769295788321694897264247782458695981113855319764943700369697973844570077067181948105142159583988361734421628653 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-827509634505578974593138138604223099412688227067189769176614279800010118064234066214228970628675916369914694457224678568483003893932969 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G019082P02AtanDown * q11EdgeS003G019082P02AtanH0) = N3.frac (-827509634505578974593138138604223099412688227067189769176614279800010118064234066214228970628675916369914694457224678568483003893932969) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G019082P02AtanDown) = N3.frac (92703792173) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-92703792173) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (92703792173 : Int) * (402874703480830422128146438591387195131648700710655206077433773624617658942159007617972955489314350779356028753125298457698985711921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (37348012783245903142423547816886065405257758525526057630862907095267684371159703670136488645215977096915841868304339992451124203230820832594333 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G019082P02AtanDown) * q11EdgeS003G019082P02AtanP6) = N3.frac (37348012783245903142423547816886065405257758525526057630862907095267684371159703670136488645215977096915841868304339992451124203230820832594333) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (37348012783245903142423547816886065405257758525526057630862907095267684371159703670136488645215977096915841868304339992451124203230820832594333 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (37348012783245903142423547816886065405257758525526057630862907095267684371159703670136488645215977096915841868304339992451124203230820832594333 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G019082P02AtanDown) * q11EdgeS003G019082P02AtanP6) / (13 : Rat)) = N3.frac (37348012783245903142423547816886065405257758525526057630862907095267684371159703670136488645215977096915841868304339992451124203230820832594333) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-827509634505578974593138138604223099412688227067189769176614279800010118064234066214228970628675916369914694457224678568483003893932969 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (37348012783245903142423547816886065405257758525526057630862907095267684371159703670136488645215977096915841868304339992451124203230820832594333 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-13005170920737700124272213768586855388790254421621125815071578360875629651957214629124616815916142122707670907612021861763383897770599165456780293167499925478917 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G019082P02AtanDown * q11EdgeS003G019082P02AtanH0) - (((-q11EdgeS003G019082P02AtanDown) * q11EdgeS003G019082P02AtanP6) / (13 : Rat))) = N3.frac (-13005170920737700124272213768586855388790254421621125815071578360875629651957214629124616815916142122707670907612021861763383897770599165456780293167499925478917) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-827509634505578974593138138604223099412688227067189769176614279800010118064234066214228970628675916369914694457224678568483003893932969 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (37348012783245903142423547816886065405257758525526057630862907095267684371159703670136488645215977096915841868304339992451124203230820832594333 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-13005170920737441302543625874478078393603883401187867378804996465296247772011044424071924679169708076841359560890740234979236548694451479166051903579130046751227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G019082P02AtanDown * q11EdgeS003G019082P02AtanH0) + (((-q11EdgeS003G019082P02AtanDown) * q11EdgeS003G019082P02AtanP6) / (13 : Rat))) = N3.frac (-13005170920737441302543625874478078393603883401187867378804996465296247772011044424071924679169708076841359560890740234979236548694451479166051903579130046751227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-23175948043 : Int) * 1099511627776 - (-92703792173 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G019082P02AtanUp - q11EdgeS003G019082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-13005170920737441302543625874478078393603883401187867378804996465296247772011044424071924679169708076841359560890740234979236548694451479166051903579130046751227 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-13005170920596822139094642004415494346387850224945421775468652839805797046764719554096788336811388888428864565049845830866872787366126025101578362767508205773307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G019082P02AtanDown * q11EdgeS003G019082P02AtanH0) + (((-q11EdgeS003G019082P02AtanDown) * q11EdgeS003G019082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G019082P02AtanUp - q11EdgeS003G019082P02AtanDown)) = N3.frac (-13005170920596822139094642004415494346387850224945421775468652839805797046764719554096788336811388888428864565049845830866872787366126025101578362767508205773307) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G019082P02AtanSeries.lo = N3.frac (-13005170920737700124272213768586855388790254421621125815071578360875629651957214629124616815916142122707670907612021861763383897770599165456780293167499925478917) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aabcc51828ad2fbd
  have hBridge53 : q11EdgeS003G019082P02AtanSeries.hi = N3.frac (-13005170920596822139094642004415494346387850224945421775468652839805797046764719554096788336811388888428864565049845830866872787366126025101578362767508205773307) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9fe8de9543acedf
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-13005170920737700124272213768586855388790254421621125815071578360875629651957214629124616815916142122707670907612021861763383897770599165456780293167499925478917 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-13005170920737700124272213768586855388790254421621125815071578360875629651957214629124616815916142122707670907612021861763383897770599165456780293167499925478917 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G019082P02AtanDown * q11EdgeS003G019082P02AtanH0) - (((-q11EdgeS003G019082P02AtanDown) * q11EdgeS003G019082P02AtanP6) / (13 : Rat))) = q11EdgeS003G019082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-13005170920596822139094642004415494346387850224945421775468652839805797046764719554096788336811388888428864565049845830866872787366126025101578362767508205773307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-13005170920596822139094642004415494346387850224945421775468652839805797046764719554096788336811388888428864565049845830866872787366126025101578362767508205773307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G019082P02AtanDown * q11EdgeS003G019082P02AtanH0) + (((-q11EdgeS003G019082P02AtanDown) * q11EdgeS003G019082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G019082P02AtanUp - q11EdgeS003G019082P02AtanDown)) = q11EdgeS003G019082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_a990b9dc3f780b2c : q11EdgeS003G019082P02AtanShifted.lo = N3.frac (2371937697654403268379914435606828262203963234960972141253635120561881722995244663180696941696525800225263334403634734647357896052545050323805904381561094472957872553266565899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G019082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_632ba95cf6aff213 : q11EdgeS003G019082P02AtanShifted.hi = N3.frac (2371937697667838440030495468814907062120589585189312804884581016154074162776306663602873424068895628558800154011919804239401145445159643410571583774322225371066106682635660533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G019082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P02AtanShifted_exact : atanS q11EdgeS003G019082P02AtanReduced = q11EdgeS003G019082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G019082P02AtanReduced q11EdgeS003G019082P02AtanRatio q11EdgeS003G019082P02AtanIndex q11EdgeS003G019082P02AtanSeries q11EdgeS003G019082P02AtanShifted
    q11EdgeS003G019082P02AtanIndex_exact q11EdgeS003G019082P02AtanRatio_exact q11EdgeS003G019082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G019082P02AtanSeries.lo = N3.frac (-13005170920737700124272213768586855388790254421621125815071578360875629651957214629124616815916142122707670907612021861763383897770599165456780293167499925478917) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aabcc51828ad2fbd
  have hBridge9 : q11EdgeS003G019082P02AtanSeries.hi = N3.frac (-13005170920596822139094642004415494346387850224945421775468652839805797046764719554096788336811388888428864565049845830866872787366126025101578362767508205773307) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9fe8de9543acedf
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-13005170920737700124272213768586855388790254421621125815071578360875629651957214629124616815916142122707670907612021861763383897770599165456780293167499925478917 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2371937697654403268379914435606828262203963234960972141253635120561881722995244663180696941696525800225263334403634734647357896052545050323805904381561094472957872553266565899 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G019082P02AtanSeries.lo) = N3.frac (2371937697654403268379914435606828262203963234960972141253635120561881722995244663180696941696525800225263334403634734647357896052545050323805904381561094472957872553266565899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-13005170920596822139094642004415494346387850224945421775468652839805797046764719554096788336811388888428864565049845830866872787366126025101578362767508205773307 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2371937697667838440030495468814907062120589585189312804884581016154074162776306663602873424068895628558800154011919804239401145445159643410571583774322225371066106682635660533 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G019082P02AtanSeries.hi) = N3.frac (2371937697667838440030495468814907062120589585189312804884581016154074162776306663602873424068895628558800154011919804239401145445159643410571583774322225371066106682635660533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G019082P02AtanShifted.lo = N3.frac (2371937697654403268379914435606828262203963234960972141253635120561881722995244663180696941696525800225263334403634734647357896052545050323805904381561094472957872553266565899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a990b9dc3f780b2c
  have hBridge21 : q11EdgeS003G019082P02AtanShifted.hi = N3.frac (2371937697667838440030495468814907062120589585189312804884581016154074162776306663602873424068895628558800154011919804239401145445159643410571583774322225371066106682635660533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_632ba95cf6aff213
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2371937697654403268379914435606828262203963234960972141253635120561881722995244663180696941696525800225263334403634734647357896052545050323805904381561094472957872553266565899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2371937697654403268379914435606828262203963234960972141253635120561881722995244663180696941696525800225263334403634734647357896052545050323805904381561094472957872553266565899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G019082P02AtanSeries.lo) = q11EdgeS003G019082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2371937697667838440030495468814907062120589585189312804884581016154074162776306663602873424068895628558800154011919804239401145445159643410571583774322225371066106682635660533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2371937697667838440030495468814907062120589585189312804884581016154074162776306663602873424068895628558800154011919804239401145445159643410571583774322225371066106682635660533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G019082P02AtanSeries.hi) = q11EdgeS003G019082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G019082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_aa85fc5c21219521 : q11EdgeS003G019082P02AtanPositive.lo = N3.frac (20789435280792658489942473159050491394808843228742613753003201310518542991408394989005732523630991722927876671985933290170828070014572451996532188204292718772418813049510351627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G019082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e8279bd44cf36e91 : q11EdgeS003G019082P02AtanPositive.hi = N3.frac (20789435280806093661666779132224911049992841643917754018539946526592740357910594419265854179432885833923771942248628536142302164750450016782602963257608553435570638941511167221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G019082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P02AtanPositive_exact : atanP q11EdgeS003G019082P02AtanMagnitude = q11EdgeS003G019082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G019082P02AtanMagnitude q11EdgeS003G019082P02AtanReduced q11EdgeS003G019082P02AtanShifted q11EdgeS003G019082P02AtanPositive
    q11EdgeS003G019082P02AtanReduced_exact q11EdgeS003G019082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P02AtanMagnitude = N3.frac (2368350811903594722181) (384303008175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (384303008175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384303008174999999999 rfl
  have hInt7 : (1 : Int) * 384303008175000000000 < (2368350811903594722181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1984047803728594722180 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G019082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G019082P02AtanShifted.lo = N3.frac (2371937697654403268379914435606828262203963234960972141253635120561881722995244663180696941696525800225263334403634734647357896052545050323805904381561094472957872553266565899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a990b9dc3f780b2c
  have hBridge24 : q11EdgeS003G019082P02AtanShifted.hi = N3.frac (2371937697667838440030495468814907062120589585189312804884581016154074162776306663602873424068895628558800154011919804239401145445159643410571583774322225371066106682635660533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_632ba95cf6aff213
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2371937697667838440030495468814907062120589585189312804884581016154074162776306663602873424068895628558800154011919804239401145445159643410571583774322225371066106682635660533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20789435280792658489942473159050491394808843228742613753003201310518542991408394989005732523630991722927876671985933290170828070014572451996532188204292718772418813049510351627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G019082P02AtanShifted.hi) = N3.frac (20789435280792658489942473159050491394808843228742613753003201310518542991408394989005732523630991722927876671985933290170828070014572451996532188204292718772418813049510351627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2371937697654403268379914435606828262203963234960972141253635120561881722995244663180696941696525800225263334403634734647357896052545050323805904381561094472957872553266565899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20789435280806093661666779132224911049992841643917754018539946526592740357910594419265854179432885833923771942248628536142302164750450016782602963257608553435570638941511167221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G019082P02AtanShifted.lo) = N3.frac (20789435280806093661666779132224911049992841643917754018539946526592740357910594419265854179432885833923771942248628536142302164750450016782602963257608553435570638941511167221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G019082P02AtanPositive.lo = N3.frac (20789435280792658489942473159050491394808843228742613753003201310518542991408394989005732523630991722927876671985933290170828070014572451996532188204292718772418813049510351627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa85fc5c21219521
  have hBridge46 : q11EdgeS003G019082P02AtanPositive.hi = N3.frac (20789435280806093661666779132224911049992841643917754018539946526592740357910594419265854179432885833923771942248628536142302164750450016782602963257608553435570638941511167221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e8279bd44cf36e91
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20789435280792658489942473159050491394808843228742613753003201310518542991408394989005732523630991722927876671985933290170828070014572451996532188204292718772418813049510351627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20789435280792658489942473159050491394808843228742613753003201310518542991408394989005732523630991722927876671985933290170828070014572451996532188204292718772418813049510351627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G019082P02AtanShifted.hi) = q11EdgeS003G019082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20789435280806093661666779132224911049992841643917754018539946526592740357910594419265854179432885833923771942248628536142302164750450016782602963257608553435570638941511167221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20789435280806093661666779132224911049992841643917754018539946526592740357910594419265854179432885833923771942248628536142302164750450016782602963257608553435570638941511167221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G019082P02AtanShifted.lo) = q11EdgeS003G019082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G019082P02AtanValue_exact : atanI q11EdgeS003G019082P02AtanArgument = q11EdgeS003G019082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G019082P02AtanArgument q11EdgeS003G019082P02AtanMagnitude q11EdgeS003G019082P02AtanPositive q11EdgeS003G019082P02AtanValue
    q11EdgeS003G019082P02AtanMagnitude_exact q11EdgeS003G019082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P02AtanArgument = N3.frac (2368350811903594722181) (384303008175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (384303008175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384303008174999999999 rfl
  have hInt7 : (0 : Int) * 384303008175000000000 ≤ (2368350811903594722181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2368350811903594722181 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G019082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G019082P02AtanPositive.lo = N3.frac (20789435280792658489942473159050491394808843228742613753003201310518542991408394989005732523630991722927876671985933290170828070014572451996532188204292718772418813049510351627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa85fc5c21219521
  have hBridge10 : q11EdgeS003G019082P02AtanPositive.hi = N3.frac (20789435280806093661666779132224911049992841643917754018539946526592740357910594419265854179432885833923771942248628536142302164750450016782602963257608553435570638941511167221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e8279bd44cf36e91
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1550236991482 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20789435280792658489942473159050491394808843228742613753003201310518542991408394989005732523630991722927876671985933290170828070014572451996532188204292718772418813049510351627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5877601060382251815489691518629464301734813365802279659662742665591135361507041018458910106841861780227365589946383001447559934411548822561759294142629084872957197164899991552 rfl
  have hInt13 : (20789435280792658489942473159050491394808843228742613753003201310518542991408394989005732523630991722927876671985933290170828070014572451996532188204292718772418813049510351627 : Int) * 1099511627776 < ((1550236991482 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8867386932885919237984721470730456079425050730598705684564743301997899324397815514012780024040173495658803478706211338413459197699391930446959058383715107127042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G019082P02AtanPositive.lo) = N3.frac (1550236991482) 1099511627776 := root129_rdn_cert (1550236991482 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1550236991484 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20789435280806093661666779132224911049992841643917754018539946526592740357910594419265854179432885833923771942248628536142302164750450016782602963257608553435570638941511167221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5904740599155830030901223564756278177997682758828901182156843533527851725088337356516208541045055565296693548405977026847314848072183159566267498334433626013317128443444330495 rfl
  have hInt17 : (20789435280806093661666779132224911049992841643917754018539946526592740357910594419265854179432885833923771942248628536142302164750450016782602963257608553435570638941511167221 : Int) * 1099511627776 ≤ (1550236991484 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8840247394112341022573189424603642203162181337572084162070642434061182960816519175955481589836979710589475520246617313013704284038757593442450854191910565986682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G019082P02AtanPositive.hi) = N3.frac (1550236991484) 1099511627776 := root129_rup_cert (1550236991484 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G019082P02AtanValue.lo = N3.frac (775118495741) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G019082P02AtanValue.hi = N3.frac (387559247871) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1550236991482 : Int) * 549755813888 = (775118495741 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G019082P02AtanPositive.lo) = q11EdgeS003G019082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1550236991484 : Int) * 274877906944 = (387559247871 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G019082P02AtanPositive.hi) = q11EdgeS003G019082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G019082P02 : EV := ⟨⟨((-70104740439 : Rat) / 274877906944), ((-280418961753 : Rat) / 1099511627776)⟩, ⟨((697289814031 : Rat) / 1099511627776), ((43580613377 : Rat) / 68719476736)⟩, ⟨((775118495741 : Rat) / 549755813888), ((387559247871 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G019082P02AtU_exact : edge q11EdgeS003G019082P02U q11EdgeS003G019082Y = q11EdgeS003G019082P02 := by
  refine q11Edge082_exact q11EdgeS003G019082P02U q11EdgeS003G019082Y q11EdgeS003G019082P02LogArgument q11EdgeS003G019082P02AtanArgument q11EdgeS003G019082P02LogValue q11EdgeS003G019082P02AtanValue q11EdgeS003G019082P02
    q11EdgeS003G019082P02LogArgument_exact q11EdgeS003G019082P02AtanArgument_exact q11EdgeS003G019082P02LogValue_exact q11EdgeS003G019082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P02U = N3.frac (2368350811903594722181) (1272530280062142845000) := rfl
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
  have hInt18 : (0 : Int) * 1272530280062142845000 ≤ (2368350811903594722181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2368350811903594722181 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G019082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (254506056012428569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254506056012428568 rfl
  have hInt22 : (0 : Int) * 254506056012428569 ≤ (76860601635000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76860601635000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G019082P02LogValue.lo = N3.frac (697289814031) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G019082P02LogValue.hi = N3.frac (43580613377) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (697289814031 : Int) * (1099511627776 : Int) = (697289814031 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P02LogValue.lo) = N3.frac (697289814031) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (43580613377 : Int) * (68719476736 : Int) = (43580613377 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P02LogValue.hi) = N3.frac (43580613377) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G019082P02AtanValue.lo = N3.frac (775118495741) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G019082P02AtanValue.hi = N3.frac (387559247871) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((697289814031 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-402221813745 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P02LogValue.lo) - (1 : Rat)) = N3.frac (-402221813745) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (279832367925075167588116332544000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2368350811903594722181 : Int) * (-402221813745 : Int) * (279832367925075167588116332544000 : Int) = (-190520471829661441048210240435569 : Int) * 1272530280062142845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P02LogValue.lo) - (1 : Rat))) = N3.frac (-190520471829661441048210240435569) (279832367925075167588116332544000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2186190374414649746782158848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (76860601635000000 : Int) * (775118495741 : Int) * (2186190374414649746782158848 : Int) = (930876155016710080258359375 : Int) * 254506056012428569 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G019082Y * q11EdgeS003G019082P02AtanValue.lo) = N3.frac (930876155016710080258359375) (2186190374414649746782158848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (279832367925075167588116332544000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2186190374414649746782158848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (279832367925075167588116332544000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-190520471829661441048210240435569 : Int) * 2186190374414649746782158848 + (930876155016710080258359375 : Int) * 279832367925075167588116332544000) * (279832367925075167588116332544000 : Int) = (-71368323987522550775140240435569 : Int) * 279832367925075167588116332544000 * 2186190374414649746782158848 := rfl
  have hBridge57 : ((q11EdgeS003G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P02AtanValue.lo)) = N3.frac (-71368323987522550775140240435569) (279832367925075167588116332544000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((43580613377 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-25138863359 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P02LogValue.hi) - (1 : Rat)) = N3.frac (-25138863359) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (87447614976585989871286353920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2368350811903594722181 : Int) * (-25138863359 : Int) * (87447614976585989871286353920000 : Int) = (-59537647446621178401821725465979 : Int) * 1272530280062142845000 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS003G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P02LogValue.hi) - (1 : Rat))) = N3.frac (-59537647446621178401821725465979) (87447614976585989871286353920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1093095187207324873391079424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (76860601635000000 : Int) * (387559247871 : Int) * (1093095187207324873391079424 : Int) = (465438077508955513579453125 : Int) * 254506056012428569 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G019082Y * q11EdgeS003G019082P02AtanValue.hi) = N3.frac (465438077508955513579453125) (1093095187207324873391079424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (87447614976585989871286353920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1093095187207324873391079424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (87447614976585989871286353920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-59537647446621178401821725465979 : Int) * 1093095187207324873391079424 + (465438077508955513579453125 : Int) * 87447614976585989871286353920000) * (87447614976585989871286353920000 : Int) = (-22302601245904737315465475465979 : Int) * 87447614976585989871286353920000 * 1093095187207324873391079424 := rfl
  have hBridge77 : ((q11EdgeS003G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P02AtanValue.hi)) = N3.frac (-22302601245904737315465475465979) (87447614976585989871286353920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (279832367925075167588116332544000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-280418961756 : Int) * 279832367925075167588116332544000 ≤ (-71368323987522550775140240435569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106707577035228299742427748499456 rfl
  have hInt80 : (-71368323987522550775140240435569 : Int) * 1099511627776 < ((-280418961756 : Int)+1) * 279832367925075167588116332544000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173124790889846867845688584044543 rfl
  have hBridge81 : (rdn ((q11EdgeS003G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P02AtanValue.lo))) = N3.frac (-280418961756) 1099511627776 := root129_rdn_cert (-280418961756 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (87447614976585989871286353920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-280418961753 : Int)-1) * 87447614976585989871286353920000 < (-22302601245904737315465475465979 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74020919651346113946225576247295 rfl
  have hInt84 : (-22302601245904737315465475465979 : Int) * 1099511627776 ≤ (-280418961753 : Int) * 87447614976585989871286353920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13426695325239875925060777672704 rfl
  have hBridge85 : (rup ((q11EdgeS003G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P02AtanValue.hi))) = N3.frac (-280418961753) 1099511627776 := root129_rup_cert (-280418961753 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G019082P02.g.lo = N3.frac (-70104740439) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-280418961756 : Int) * 274877906944 = (-70104740439 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P02AtanValue.lo))) = q11EdgeS003G019082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G019082P02.g.hi = N3.frac (-280418961753) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-280418961753 : Int) * 1099511627776 = (-280418961753 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P02AtanValue.hi))) = q11EdgeS003G019082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G019082P02.l.lo = N3.frac (697289814031) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (697289814031 : Int) * 1099511627776 = (697289814031 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P02LogValue.lo) = q11EdgeS003G019082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G019082P02.l.hi = N3.frac (43580613377) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (43580613377 : Int) * 68719476736 = (43580613377 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P02LogValue.hi) = q11EdgeS003G019082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G019082P02.a.lo = N3.frac (775118495741) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (775118495741 : Int) * 549755813888 = (775118495741 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G019082P02AtanValue.lo = q11EdgeS003G019082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G019082P02.a.hi = N3.frac (387559247871) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (387559247871 : Int) * 274877906944 = (387559247871 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G019082P02AtanValue.hi = q11EdgeS003G019082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G019082P02_exact : edge (q11EdgeS003G019082X - pinnedEdge 2) q11EdgeS003G019082Y = q11EdgeS003G019082P02 := by
  rw [q11EdgeS003G019082P02U_exact]
  exact q11EdgeS003G019082P02AtU_exact

end Li2Lean.P0.Q11Data
end
