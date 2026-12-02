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
def q11EdgeS003G019082E0U : Rat := ((3004615951934666144681 : Rat) / 1272530280062142845000)
def q11EdgeS003G019082E0LogArgument : Rat := ((9175405820712614133040638615274844024591761 : Rat) / 1619333313675035703899554933184694025000000)
def q11EdgeS003G019082E0AtanArgument : Rat := ((3004615951934666144681 : Rat) / 384303008175000000000)
theorem q11EdgeS003G019082E0U_exact : q11EdgeS003G019082X = q11EdgeS003G019082E0U := by
  have hBridge1 : q11EdgeS003G019082X = N3.frac (3004615951934666144681) (1272530280062142845000) := rfl
  have hBridge2 : q11EdgeS003G019082E0U = N3.frac (3004615951934666144681) (1272530280062142845000) := rfl
  have hInt3 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3004615951934666144681 : Int) * 1272530280062142845000 = (3004615951934666144681 : Int) * 1272530280062142845000 := rfl
  have hBridge6 : q11EdgeS003G019082X = q11EdgeS003G019082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS003G019082E0LogArgument_exact : q11EdgeS003G019082E0U ^ 2 + q11EdgeS003G019082Y ^ 2 = q11EdgeS003G019082E0LogArgument := by
  have hBridge1 : q11EdgeS003G019082E0U = N3.frac (3004615951934666144681) (1272530280062142845000) := rfl
  have hInt2 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3004615951934666144681 : Int) * (3004615951934666144681 : Int) * (1619333313675035703899554933184694025000000 : Int) = (9027717018620260016210013615274844024591761 : Int) * 1272530280062142845000 * 1272530280062142845000 := rfl
  have hBridge6 : (q11EdgeS003G019082E0U * q11EdgeS003G019082E0U) = N3.frac (9027717018620260016210013615274844024591761) (1619333313675035703899554933184694025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082E0U ^ 2) = (q11EdgeS003G019082E0U * q11EdgeS003G019082E0U) := pow_two q11EdgeS003G019082E0U
  have hBridge8 : (q11EdgeS003G019082E0U ^ 2) = N3.frac (9027717018620260016210013615274844024591761) (1619333313675035703899554933184694025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((9027717018620260016210013615274844024591761 : Int) * 64773332547001428155982197327387761 + (5907552083694164673225000000000000 : Int) * 1619333313675035703899554933184694025000000) * (1619333313675035703899554933184694025000000 : Int) = (9175405820712614133040638615274844024591761 : Int) * 1619333313675035703899554933184694025000000 * 64773332547001428155982197327387761 := rfl
  have hBridge21 : ((q11EdgeS003G019082E0U ^ 2) + (q11EdgeS003G019082Y ^ 2)) = N3.frac (9175405820712614133040638615274844024591761) (1619333313675035703899554933184694025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G019082E0LogArgument = N3.frac (9175405820712614133040638615274844024591761) (1619333313675035703899554933184694025000000) := rfl
  have hInt23 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9175405820712614133040638615274844024591761 : Int) * 1619333313675035703899554933184694025000000 = (9175405820712614133040638615274844024591761 : Int) * 1619333313675035703899554933184694025000000 := rfl
  have hBridge26 : ((q11EdgeS003G019082E0U ^ 2) + (q11EdgeS003G019082Y ^ 2)) = q11EdgeS003G019082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G019082E0AtanArgument_exact : q11EdgeS003G019082E0U / q11EdgeS003G019082Y = q11EdgeS003G019082E0AtanArgument := by
  have hBridge1 : q11EdgeS003G019082E0U = N3.frac (3004615951934666144681) (1272530280062142845000) := rfl
  have hBridge2 : q11EdgeS003G019082Y = N3.frac (76860601635000000) (254506056012428569) := rfl
  have hInt3 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (76860601635000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3004615951934666144681 : Int) * 254506056012428569 * (384303008175000000000 : Int) = (3004615951934666144681 : Int) * 1272530280062142845000 * (76860601635000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G019082E0U / q11EdgeS003G019082Y) = N3.frac (3004615951934666144681) (384303008175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G019082E0AtanArgument = N3.frac (3004615951934666144681) (384303008175000000000) := rfl
  have hInt10 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3004615951934666144681 : Int) * 384303008175000000000 = (3004615951934666144681 : Int) * 384303008175000000000 := rfl
  have hBridge13 : (q11EdgeS003G019082E0U / q11EdgeS003G019082Y) = q11EdgeS003G019082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G019082E0LogK : Int := 3
def q11EdgeS003G019082E0LogDown : Rat := ((389375727353 : Rat) / 549755813888)
def q11EdgeS003G019082E0LogUp : Rat := ((778751454707 : Rat) / 1099511627776)
def q11EdgeS003G019082E0LogY : Rat := ((-160380086535 : Rat) / 939131541241)
theorem q11EdgeS003G019082E0LogK_exact : logRed q11EdgeS003G019082E0LogArgument = q11EdgeS003G019082E0LogK := by
  have hBridge1 : q11EdgeS003G019082E0LogArgument = N3.frac (9175405820712614133040638615274844024591761) (1619333313675035703899554933184694025000000) := rfl
  have hInt2 : (1619333313675035703899554933184694025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-155154709616685385430012527905706979310159 : Int) * 9175405820712614133040638615274844024591761 + (879131809186997892526596904097747790437335 : Int) * 1619333313675035703899554933184694025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G019082E0LogArgument.num = (9175405820712614133040638615274844024591761 : Int) ∧ q11EdgeS003G019082E0LogArgument.den = (1619333313675035703899554933184694025000000 : Nat) := N3.canonical hInt2 (-155154709616685385430012527905706979310159) (879131809186997892526596904097747790437335) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 9175405820712614133040638615274844024591761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9175405820712614133040638615274844024591761 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9175405820712614133040638615274844024591761 = 142 := N3.log2 hInt5 hInt6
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
  have hInt21 : (9175405820712614133040638615274844024591761 : Int) * 1 * (6477333254700142815598219732738776100000000 : Int) = (9175405820712614133040638615274844024591761 : Int) * 1619333313675035703899554933184694025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G019082E0LogArgument / pow2z (2 : Int)) = N3.frac (9175405820712614133040638615274844024591761) (6477333254700142815598219732738776100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6477333254700142815598219732738776100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6477333254700142815598219732738776099999999 rfl
  have hInt41 : (4 : Int) * 6477333254700142815598219732738776100000000 < (9175405820712614133040638615274844024591761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1616884443337271136729036914869427673775282 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G019082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G019082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G019082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9175405820712614133040638615274844024591761 : Int) - (Nat.log2 1619333313675035703899554933184694025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G019082E0LogArgument (2) he hBridge42
theorem q11EdgeS003G019082E0LogDown_exact : rdn (q11EdgeS003G019082E0LogArgument / pow2z q11EdgeS003G019082E0LogK) = q11EdgeS003G019082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G019082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G019082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G019082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082E0LogArgument = N3.frac (9175405820712614133040638615274844024591761) (1619333313675035703899554933184694025000000) := rfl
  have hInt10 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12954666509400285631196439465477552200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9175405820712614133040638615274844024591761 : Int) * 1 * (12954666509400285631196439465477552200000000 : Int) = (9175405820712614133040638615274844024591761 : Int) * 1619333313675035703899554933184694025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082E0LogArgument / pow2z q11EdgeS003G019082E0LogK) = N3.frac (9175405820712614133040638615274844024591761) (12954666509400285631196439465477552200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12954666509400285631196439465477552200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (778751454706 : Int) * 12954666509400285631196439465477552200000000 ≤ (9175405820712614133040638615274844024591761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10539922769558939251093528365343457788353536 rfl
  have hInt18 : (9175405820712614133040638615274844024591761 : Int) * 1099511627776 < ((778751454706 : Int)+1) * 12954666509400285631196439465477552200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2414743739841346380102911100134094411646463 rfl
  have hBridge19 : (rdn (q11EdgeS003G019082E0LogArgument / pow2z q11EdgeS003G019082E0LogK)) = N3.frac (778751454706) 1099511627776 := root129_rdn_cert (778751454706 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G019082E0LogDown = N3.frac (389375727353) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (778751454706 : Int) * 549755813888 = (389375727353 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G019082E0LogArgument / pow2z q11EdgeS003G019082E0LogK)) = q11EdgeS003G019082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G019082E0LogUp_exact : rup (q11EdgeS003G019082E0LogArgument / pow2z q11EdgeS003G019082E0LogK) = q11EdgeS003G019082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G019082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G019082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G019082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082E0LogArgument = N3.frac (9175405820712614133040638615274844024591761) (1619333313675035703899554933184694025000000) := rfl
  have hInt10 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12954666509400285631196439465477552200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9175405820712614133040638615274844024591761 : Int) * 1 * (12954666509400285631196439465477552200000000 : Int) = (9175405820712614133040638615274844024591761 : Int) * 1619333313675035703899554933184694025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082E0LogArgument / pow2z q11EdgeS003G019082E0LogK) = N3.frac (9175405820712614133040638615274844024591761) (12954666509400285631196439465477552200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12954666509400285631196439465477552200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((778751454707 : Int)-1) * 12954666509400285631196439465477552200000000 < (9175405820712614133040638615274844024591761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10539922769558939251093528365343457788353535 rfl
  have hInt18 : (9175405820712614133040638615274844024591761 : Int) * 1099511627776 ≤ (778751454707 : Int) * 12954666509400285631196439465477552200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2414743739841346380102911100134094411646464 rfl
  have hBridge19 : (rup (q11EdgeS003G019082E0LogArgument / pow2z q11EdgeS003G019082E0LogK)) = N3.frac (778751454707) 1099511627776 := root129_rup_cert (778751454707 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G019082E0LogUp = N3.frac (778751454707) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (778751454707 : Int) * 1099511627776 = (778751454707 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G019082E0LogArgument / pow2z q11EdgeS003G019082E0LogK)) = q11EdgeS003G019082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G019082E0LogY_exact : logCoordinate q11EdgeS003G019082E0LogDown = q11EdgeS003G019082E0LogY := by
  have hBridge1 : q11EdgeS003G019082E0LogDown = N3.frac (389375727353) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((389375727353 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-160380086535 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G019082E0LogDown - (1 : Rat)) = N3.frac (-160380086535) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((389375727353 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (939131541241 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G019082E0LogDown + (1 : Rat)) = N3.frac (939131541241) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (939131541241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (939131541241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-160380086535 : Int) * 549755813888 * (939131541241 : Int) = (-160380086535 : Int) * 549755813888 * (939131541241 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G019082E0LogDown - (1 : Rat)) / (q11EdgeS003G019082E0LogDown + (1 : Rat))) = N3.frac (-160380086535) (939131541241) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G019082E0LogDown = ((q11EdgeS003G019082E0LogDown - (1 : Rat)) / (q11EdgeS003G019082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G019082E0LogDown = N3.frac (-160380086535) (939131541241) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G019082E0LogY = N3.frac (-160380086535) (939131541241) := rfl
  have hInt23 : (939131541241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (939131541241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-160380086535 : Int) * 939131541241 = (-160380086535 : Int) * 939131541241 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G019082E0LogDown = q11EdgeS003G019082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G019082E0LogH0 : Rat := ((41498390537592107581437379388722535031089605125493732419952060622828855654361693176381552680733375981491325497484127250652 : Rat) / 41091783685513209566936695930019067357341185192540877225818520763206926183620674746290402993626768633758029685515857098877)
def q11EdgeS003G019082E0LogH1 : Rat := ((47423659178395966647562390990269814451292299008107318338436574774333906038450401945076097639525037 : Rat) / 139773034648386872080327102468940622816207486955369684864221439786219836670968247354052659732672551)
def q11EdgeS003G019082E0LogH2 : Rat := ((53952194263820422254856818056784951492945952579894576648975596645579700832 : Rat) / 264130948149545830012400613647031635622572246220963721703779894846392704785)
def q11EdgeS003G019082E0LogH3 : Rat := ((8755264816432613508752864229987223356088693280471 : Rat) / 59895808612194195699082388612709119470964371185197)
def q11EdgeS003G019082E0LogH4 : Rat := ((9933144518703423716776916 : Rat) / 87314837123615912298188019)
def q11EdgeS003G019082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G019082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G019082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G019082E0LogP1 : Rat := ((25721772156974088306225 : Rat) / 881968051753696083820081)
def q11EdgeS003G019082E0LogP2 : Rat := ((661609562895287443282035660970524289373750625 : Rat) / 777867644314210333754316735229988564557978846561)
def q11EdgeS003G019082E0LogP3 : Rat := ((17017770433667801440731227272011796475100251848098896012281785140625 : Rat) / 686054410778041116915326269213069183435252587586918757672155571029591441)
def q11EdgeS003G019082E0LogP4 : Rat := ((437727213714493311229394518344662360575632103471667554692834634658998640322550779687890625 : Rat) / 605078072070938840174576201164245120416482627512422878200092812927358600307221850017543981526721)
def q11EdgeS003G019082E0LogP5 : Rat := ((11259119658071300346624221430966300196282177820759877134866211629111294620909446169878446925156168013049306640625 : Rat) / 533659528383288435934242804285961913731703703799232171763876893028661379008060710990784454462685306931922463448257884401)
def q11EdgeS003G019082E0LogP6 : Rat := ((289604510533017990715827321503133899813317565312313558085161029427619230983004586769058917912725448329168431247376746240477051025390625 : Rat) / 470670654548005179447518346775795086704835731997695020472166546929819297404915632965807879921811540736935736467034883205233818845011275380456481)
theorem q11EdgeS003G019082E0LogH6_exact : hsum (q11EdgeS003G019082E0LogY ^ 2) 6 0 = q11EdgeS003G019082E0LogH6 := by
  have hBridge1 : q11EdgeS003G019082E0LogY = N3.frac (-160380086535) (939131541241) := rfl
  have hInt2 : (939131541241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (939131541241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (881968051753696083820081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-160380086535 : Int) * (-160380086535 : Int) * (881968051753696083820081 : Int) = (25721772156974088306225 : Int) * 939131541241 * 939131541241 := rfl
  have hBridge6 : (q11EdgeS003G019082E0LogY * q11EdgeS003G019082E0LogY) = N3.frac (25721772156974088306225) (881968051753696083820081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082E0LogY ^ 2) = (q11EdgeS003G019082E0LogY * q11EdgeS003G019082E0LogY) := pow_two q11EdgeS003G019082E0LogY
  have hBridge8 : (q11EdgeS003G019082E0LogY ^ 2) = N3.frac (25721772156974088306225) (881968051753696083820081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G019082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G019082E0LogH5_exact : hsum (q11EdgeS003G019082E0LogY ^ 2) 5 1 = q11EdgeS003G019082E0LogH5 := by
  have hBridge1 : q11EdgeS003G019082E0LogY = N3.frac (-160380086535) (939131541241) := rfl
  have hInt2 : (939131541241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (939131541241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (881968051753696083820081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-160380086535 : Int) * (-160380086535 : Int) * (881968051753696083820081 : Int) = (25721772156974088306225 : Int) * 939131541241 * 939131541241 := rfl
  have hBridge6 : (q11EdgeS003G019082E0LogY * q11EdgeS003G019082E0LogY) = N3.frac (25721772156974088306225) (881968051753696083820081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082E0LogY ^ 2) = (q11EdgeS003G019082E0LogY * q11EdgeS003G019082E0LogY) := pow_two q11EdgeS003G019082E0LogY
  have hBridge8 : (q11EdgeS003G019082E0LogY ^ 2) = N3.frac (25721772156974088306225) (881968051753696083820081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (881968051753696083820081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25721772156974088306225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 881968051753696083820081 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G019082E0LogY ^ 2) * q11EdgeS003G019082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G019082E0LogY ^ 2) * q11EdgeS003G019082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G019082E0LogY ^ 2) * q11EdgeS003G019082E0LogH6)) = q11EdgeS003G019082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082E0LogY ^ 2) 5 0 q11EdgeS003G019082E0LogH6 q11EdgeS003G019082E0LogH5 q11EdgeS003G019082E0LogH6_exact hBridge32
theorem q11EdgeS003G019082E0LogH4_exact : hsum (q11EdgeS003G019082E0LogY ^ 2) 4 2 = q11EdgeS003G019082E0LogH4 := by
  have hBridge1 : q11EdgeS003G019082E0LogY = N3.frac (-160380086535) (939131541241) := rfl
  have hInt2 : (939131541241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (939131541241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (881968051753696083820081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-160380086535 : Int) * (-160380086535 : Int) * (881968051753696083820081 : Int) = (25721772156974088306225 : Int) * 939131541241 * 939131541241 := rfl
  have hBridge6 : (q11EdgeS003G019082E0LogY * q11EdgeS003G019082E0LogY) = N3.frac (25721772156974088306225) (881968051753696083820081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082E0LogY ^ 2) = (q11EdgeS003G019082E0LogY * q11EdgeS003G019082E0LogY) := pow_two q11EdgeS003G019082E0LogY
  have hBridge8 : (q11EdgeS003G019082E0LogY ^ 2) = N3.frac (25721772156974088306225) (881968051753696083820081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082E0LogH4 = N3.frac (9933144518703423716776916) (87314837123615912298188019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (881968051753696083820081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9701648569290656922020891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25721772156974088306225 : Int) * (1 : Int) * (9701648569290656922020891 : Int) = (25721772156974088306225 : Int) * 881968051753696083820081 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G019082E0LogY ^ 2) * q11EdgeS003G019082E0LogH5) = N3.frac (25721772156974088306225) (9701648569290656922020891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9701648569290656922020891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (87314837123615912298188019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9701648569290656922020891 + (25721772156974088306225 : Int) * 9) * (87314837123615912298188019 : Int) = (9933144518703423716776916 : Int) * 9 * 9701648569290656922020891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G019082E0LogY ^ 2) * q11EdgeS003G019082E0LogH5)) = N3.frac (9933144518703423716776916) (87314837123615912298188019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (87314837123615912298188019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (87314837123615912298188019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9933144518703423716776916 : Int) * 87314837123615912298188019 = (9933144518703423716776916 : Int) * 87314837123615912298188019 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G019082E0LogY ^ 2) * q11EdgeS003G019082E0LogH5)) = q11EdgeS003G019082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082E0LogY ^ 2) 4 1 q11EdgeS003G019082E0LogH5 q11EdgeS003G019082E0LogH4 q11EdgeS003G019082E0LogH5_exact hBridge32
theorem q11EdgeS003G019082E0LogH3_exact : hsum (q11EdgeS003G019082E0LogY ^ 2) 3 3 = q11EdgeS003G019082E0LogH3 := by
  have hBridge1 : q11EdgeS003G019082E0LogY = N3.frac (-160380086535) (939131541241) := rfl
  have hInt2 : (939131541241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (939131541241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (881968051753696083820081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-160380086535 : Int) * (-160380086535 : Int) * (881968051753696083820081 : Int) = (25721772156974088306225 : Int) * 939131541241 * 939131541241 := rfl
  have hBridge6 : (q11EdgeS003G019082E0LogY * q11EdgeS003G019082E0LogY) = N3.frac (25721772156974088306225) (881968051753696083820081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082E0LogY ^ 2) = (q11EdgeS003G019082E0LogY * q11EdgeS003G019082E0LogY) := pow_two q11EdgeS003G019082E0LogY
  have hBridge8 : (q11EdgeS003G019082E0LogY ^ 2) = N3.frac (25721772156974088306225) (881968051753696083820081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082E0LogH3 = N3.frac (8755264816432613508752864229987223356088693280471) (59895808612194195699082388612709119470964371185197) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082E0LogH4 = N3.frac (9933144518703423716776916) (87314837123615912298188019) := rfl
  have hInt19 : (881968051753696083820081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (87314837123615912298188019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8556544087456313671297484087529874210137767312171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25721772156974088306225 : Int) * (9933144518703423716776916 : Int) * (8556544087456313671297484087529874210137767312171 : Int) = (28388675568042833922197163208192735135846566900 : Int) * 881968051753696083820081 * 87314837123615912298188019 := rfl
  have hBridge23 : ((q11EdgeS003G019082E0LogY ^ 2) * q11EdgeS003G019082E0LogH4) = N3.frac (28388675568042833922197163208192735135846566900) (8556544087456313671297484087529874210137767312171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8556544087456313671297484087529874210137767312171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (59895808612194195699082388612709119470964371185197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8556544087456313671297484087529874210137767312171 + (28388675568042833922197163208192735135846566900 : Int) * 7) * (59895808612194195699082388612709119470964371185197 : Int) = (8755264816432613508752864229987223356088693280471 : Int) * 7 * 8556544087456313671297484087529874210137767312171 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G019082E0LogY ^ 2) * q11EdgeS003G019082E0LogH4)) = N3.frac (8755264816432613508752864229987223356088693280471) (59895808612194195699082388612709119470964371185197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59895808612194195699082388612709119470964371185197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59895808612194195699082388612709119470964371185197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8755264816432613508752864229987223356088693280471 : Int) * 59895808612194195699082388612709119470964371185197 = (8755264816432613508752864229987223356088693280471 : Int) * 59895808612194195699082388612709119470964371185197 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G019082E0LogY ^ 2) * q11EdgeS003G019082E0LogH4)) = q11EdgeS003G019082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082E0LogY ^ 2) 3 2 q11EdgeS003G019082E0LogH4 q11EdgeS003G019082E0LogH3 q11EdgeS003G019082E0LogH4_exact hBridge32
theorem q11EdgeS003G019082E0LogH2_exact : hsum (q11EdgeS003G019082E0LogY ^ 2) 2 4 = q11EdgeS003G019082E0LogH2 := by
  have hBridge1 : q11EdgeS003G019082E0LogY = N3.frac (-160380086535) (939131541241) := rfl
  have hInt2 : (939131541241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (939131541241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (881968051753696083820081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-160380086535 : Int) * (-160380086535 : Int) * (881968051753696083820081 : Int) = (25721772156974088306225 : Int) * 939131541241 * 939131541241 := rfl
  have hBridge6 : (q11EdgeS003G019082E0LogY * q11EdgeS003G019082E0LogY) = N3.frac (25721772156974088306225) (881968051753696083820081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082E0LogY ^ 2) = (q11EdgeS003G019082E0LogY * q11EdgeS003G019082E0LogY) := pow_two q11EdgeS003G019082E0LogY
  have hBridge8 : (q11EdgeS003G019082E0LogY ^ 2) = N3.frac (25721772156974088306225) (881968051753696083820081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082E0LogH2 = N3.frac (53952194263820422254856818056784951492945952579894576648975596645579700832) (264130948149545830012400613647031635622572246220963721703779894846392704785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082E0LogH3 = N3.frac (8755264816432613508752864229987223356088693280471) (59895808612194195699082388612709119470964371185197) := rfl
  have hInt19 : (881968051753696083820081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59895808612194195699082388612709119470964371185197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52826189629909166002480122729406327124514449244192744340755978969278540957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25721772156974088306225 : Int) * (8755264816432613508752864229987223356088693280471 : Int) * (52826189629909166002480122729406327124514449244192744340755978969278540957 : Int) = (225200926782251250475339065475724873686300667140366461643923535260231975 : Int) * 881968051753696083820081 * 59895808612194195699082388612709119470964371185197 := rfl
  have hBridge23 : ((q11EdgeS003G019082E0LogY ^ 2) * q11EdgeS003G019082E0LogH3) = N3.frac (225200926782251250475339065475724873686300667140366461643923535260231975) (52826189629909166002480122729406327124514449244192744340755978969278540957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52826189629909166002480122729406327124514449244192744340755978969278540957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (264130948149545830012400613647031635622572246220963721703779894846392704785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52826189629909166002480122729406327124514449244192744340755978969278540957 + (225200926782251250475339065475724873686300667140366461643923535260231975 : Int) * 5) * (264130948149545830012400613647031635622572246220963721703779894846392704785 : Int) = (53952194263820422254856818056784951492945952579894576648975596645579700832 : Int) * 5 * 52826189629909166002480122729406327124514449244192744340755978969278540957 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G019082E0LogY ^ 2) * q11EdgeS003G019082E0LogH3)) = N3.frac (53952194263820422254856818056784951492945952579894576648975596645579700832) (264130948149545830012400613647031635622572246220963721703779894846392704785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (264130948149545830012400613647031635622572246220963721703779894846392704785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (264130948149545830012400613647031635622572246220963721703779894846392704785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53952194263820422254856818056784951492945952579894576648975596645579700832 : Int) * 264130948149545830012400613647031635622572246220963721703779894846392704785 = (53952194263820422254856818056784951492945952579894576648975596645579700832 : Int) * 264130948149545830012400613647031635622572246220963721703779894846392704785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G019082E0LogY ^ 2) * q11EdgeS003G019082E0LogH3)) = q11EdgeS003G019082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082E0LogY ^ 2) 2 3 q11EdgeS003G019082E0LogH3 q11EdgeS003G019082E0LogH2 q11EdgeS003G019082E0LogH3_exact hBridge32
theorem q11EdgeS003G019082E0LogH1_exact : hsum (q11EdgeS003G019082E0LogY ^ 2) 1 5 = q11EdgeS003G019082E0LogH1 := by
  have hBridge1 : q11EdgeS003G019082E0LogY = N3.frac (-160380086535) (939131541241) := rfl
  have hInt2 : (939131541241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (939131541241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (881968051753696083820081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-160380086535 : Int) * (-160380086535 : Int) * (881968051753696083820081 : Int) = (25721772156974088306225 : Int) * 939131541241 * 939131541241 := rfl
  have hBridge6 : (q11EdgeS003G019082E0LogY * q11EdgeS003G019082E0LogY) = N3.frac (25721772156974088306225) (881968051753696083820081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082E0LogY ^ 2) = (q11EdgeS003G019082E0LogY * q11EdgeS003G019082E0LogY) := pow_two q11EdgeS003G019082E0LogY
  have hBridge8 : (q11EdgeS003G019082E0LogY ^ 2) = N3.frac (25721772156974088306225) (881968051753696083820081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082E0LogH1 = N3.frac (47423659178395966647562390990269814451292299008107318338436574774333906038450401945076097639525037) (139773034648386872080327102468940622816207486955369684864221439786219836670968247354052659732672551) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082E0LogH2 = N3.frac (53952194263820422254856818056784951492945952579894576648975596645579700832) (264130948149545830012400613647031635622572246220963721703779894846392704785) := rfl
  have hInt19 : (881968051753696083820081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (264130948149545830012400613647031635622572246220963721703779894846392704785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46591011549462290693442367489646874272069162318456561621407146595406612223656082451350886577557517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25721772156974088306225 : Int) * (53952194263820422254856818056784951492945952579894576648975596645579700832 : Int) * (46591011549462290693442367489646874272069162318456561621407146595406612223656082451350886577557517 : Int) = (277549209644558651373341166874313393074378896550252239009809392975764604931439831241737020655840 : Int) * 881968051753696083820081 * 264130948149545830012400613647031635622572246220963721703779894846392704785 := rfl
  have hBridge23 : ((q11EdgeS003G019082E0LogY ^ 2) * q11EdgeS003G019082E0LogH2) = N3.frac (277549209644558651373341166874313393074378896550252239009809392975764604931439831241737020655840) (46591011549462290693442367489646874272069162318456561621407146595406612223656082451350886577557517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46591011549462290693442367489646874272069162318456561621407146595406612223656082451350886577557517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (139773034648386872080327102468940622816207486955369684864221439786219836670968247354052659732672551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 46591011549462290693442367489646874272069162318456561621407146595406612223656082451350886577557517 + (277549209644558651373341166874313393074378896550252239009809392975764604931439831241737020655840 : Int) * 3) * (139773034648386872080327102468940622816207486955369684864221439786219836670968247354052659732672551 : Int) = (47423659178395966647562390990269814451292299008107318338436574774333906038450401945076097639525037 : Int) * 3 * 46591011549462290693442367489646874272069162318456561621407146595406612223656082451350886577557517 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G019082E0LogY ^ 2) * q11EdgeS003G019082E0LogH2)) = N3.frac (47423659178395966647562390990269814451292299008107318338436574774333906038450401945076097639525037) (139773034648386872080327102468940622816207486955369684864221439786219836670968247354052659732672551) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (139773034648386872080327102468940622816207486955369684864221439786219836670968247354052659732672551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (139773034648386872080327102468940622816207486955369684864221439786219836670968247354052659732672551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47423659178395966647562390990269814451292299008107318338436574774333906038450401945076097639525037 : Int) * 139773034648386872080327102468940622816207486955369684864221439786219836670968247354052659732672551 = (47423659178395966647562390990269814451292299008107318338436574774333906038450401945076097639525037 : Int) * 139773034648386872080327102468940622816207486955369684864221439786219836670968247354052659732672551 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G019082E0LogY ^ 2) * q11EdgeS003G019082E0LogH2)) = q11EdgeS003G019082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082E0LogY ^ 2) 1 4 q11EdgeS003G019082E0LogH2 q11EdgeS003G019082E0LogH1 q11EdgeS003G019082E0LogH2_exact hBridge32
theorem q11EdgeS003G019082E0LogH0_exact : hsum (q11EdgeS003G019082E0LogY ^ 2) 0 6 = q11EdgeS003G019082E0LogH0 := by
  have hBridge1 : q11EdgeS003G019082E0LogY = N3.frac (-160380086535) (939131541241) := rfl
  have hInt2 : (939131541241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (939131541241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (881968051753696083820081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-160380086535 : Int) * (-160380086535 : Int) * (881968051753696083820081 : Int) = (25721772156974088306225 : Int) * 939131541241 * 939131541241 := rfl
  have hBridge6 : (q11EdgeS003G019082E0LogY * q11EdgeS003G019082E0LogY) = N3.frac (25721772156974088306225) (881968051753696083820081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082E0LogY ^ 2) = (q11EdgeS003G019082E0LogY * q11EdgeS003G019082E0LogY) := pow_two q11EdgeS003G019082E0LogY
  have hBridge8 : (q11EdgeS003G019082E0LogY ^ 2) = N3.frac (25721772156974088306225) (881968051753696083820081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082E0LogH0 = N3.frac (41498390537592107581437379388722535031089605125493732419952060622828855654361693176381552680733375981491325497484127250652) (41091783685513209566936695930019067357341185192540877225818520763206926183620674746290402993626768633758029685515857098877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082E0LogH1 = N3.frac (47423659178395966647562390990269814451292299008107318338436574774333906038450401945076097639525037) (139773034648386872080327102468940622816207486955369684864221439786219836670968247354052659732672551) := rfl
  have hInt19 : (881968051753696083820081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (139773034648386872080327102468940622816207486955369684864221439786219836670968247354052659732672551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41091783685513209566936695930019067357341185192540877225818520763206926183620674746290402993626768633758029685515857098877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25721772156974088306225 : Int) * (47423659178395966647562390990269814451292299008107318338436574774333906038450401945076097639525037 : Int) * (41091783685513209566936695930019067357341185192540877225818520763206926183620674746290402993626768633758029685515857098877 : Int) = (406606852078898014500683458703467673748419932952855194133539859621929470741018430091149687106607347733295811968270151775 : Int) * 881968051753696083820081 * 139773034648386872080327102468940622816207486955369684864221439786219836670968247354052659732672551 := rfl
  have hBridge23 : ((q11EdgeS003G019082E0LogY ^ 2) * q11EdgeS003G019082E0LogH1) = N3.frac (406606852078898014500683458703467673748419932952855194133539859621929470741018430091149687106607347733295811968270151775) (41091783685513209566936695930019067357341185192540877225818520763206926183620674746290402993626768633758029685515857098877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41091783685513209566936695930019067357341185192540877225818520763206926183620674746290402993626768633758029685515857098877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41091783685513209566936695930019067357341185192540877225818520763206926183620674746290402993626768633758029685515857098877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41091783685513209566936695930019067357341185192540877225818520763206926183620674746290402993626768633758029685515857098877 + (406606852078898014500683458703467673748419932952855194133539859621929470741018430091149687106607347733295811968270151775 : Int) * 1) * (41091783685513209566936695930019067357341185192540877225818520763206926183620674746290402993626768633758029685515857098877 : Int) = (41498390537592107581437379388722535031089605125493732419952060622828855654361693176381552680733375981491325497484127250652 : Int) * 1 * 41091783685513209566936695930019067357341185192540877225818520763206926183620674746290402993626768633758029685515857098877 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G019082E0LogY ^ 2) * q11EdgeS003G019082E0LogH1)) = N3.frac (41498390537592107581437379388722535031089605125493732419952060622828855654361693176381552680733375981491325497484127250652) (41091783685513209566936695930019067357341185192540877225818520763206926183620674746290402993626768633758029685515857098877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41091783685513209566936695930019067357341185192540877225818520763206926183620674746290402993626768633758029685515857098877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41091783685513209566936695930019067357341185192540877225818520763206926183620674746290402993626768633758029685515857098877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41498390537592107581437379388722535031089605125493732419952060622828855654361693176381552680733375981491325497484127250652 : Int) * 41091783685513209566936695930019067357341185192540877225818520763206926183620674746290402993626768633758029685515857098877 = (41498390537592107581437379388722535031089605125493732419952060622828855654361693176381552680733375981491325497484127250652 : Int) * 41091783685513209566936695930019067357341185192540877225818520763206926183620674746290402993626768633758029685515857098877 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G019082E0LogY ^ 2) * q11EdgeS003G019082E0LogH1)) = q11EdgeS003G019082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082E0LogY ^ 2) 0 5 q11EdgeS003G019082E0LogH1 q11EdgeS003G019082E0LogH0 q11EdgeS003G019082E0LogH1_exact hBridge32
theorem q11EdgeS003G019082E0LogP0_exact : (q11EdgeS003G019082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G019082E0LogP0 := by
  have hBridge1 : q11EdgeS003G019082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G019082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G019082E0LogP1_exact : (q11EdgeS003G019082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G019082E0LogP1 := by
  have hBridge1 : q11EdgeS003G019082E0LogP1 = N3.frac (25721772156974088306225) (881968051753696083820081) := rfl
  have hBridge2 : q11EdgeS003G019082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G019082E0LogY = N3.frac (-160380086535) (939131541241) := rfl
  have hInt4 : (939131541241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (939131541241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (881968051753696083820081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-160380086535 : Int) * (-160380086535 : Int) * (881968051753696083820081 : Int) = (25721772156974088306225 : Int) * 939131541241 * 939131541241 := rfl
  have hBridge8 : (q11EdgeS003G019082E0LogY * q11EdgeS003G019082E0LogY) = N3.frac (25721772156974088306225) (881968051753696083820081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082E0LogY ^ 2) = (q11EdgeS003G019082E0LogY * q11EdgeS003G019082E0LogY) := pow_two q11EdgeS003G019082E0LogY
  have hBridge10 : (q11EdgeS003G019082E0LogY ^ 2) = N3.frac (25721772156974088306225) (881968051753696083820081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (881968051753696083820081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (881968051753696083820081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (25721772156974088306225 : Int) * (881968051753696083820081 : Int) = (25721772156974088306225 : Int) * 1 * 881968051753696083820081 := rfl
  have hBridge15 : (q11EdgeS003G019082E0LogP0 * (q11EdgeS003G019082E0LogY ^ 2)) = N3.frac (25721772156974088306225) (881968051753696083820081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (881968051753696083820081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (881968051753696083820081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25721772156974088306225 : Int) * 881968051753696083820081 = (25721772156974088306225 : Int) * 881968051753696083820081 := rfl
  have hBridge19 : (q11EdgeS003G019082E0LogP0 * (q11EdgeS003G019082E0LogY ^ 2)) = q11EdgeS003G019082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082E0LogY ^ 2) 0 q11EdgeS003G019082E0LogP0 q11EdgeS003G019082E0LogP1 q11EdgeS003G019082E0LogP0_exact hBridge19
theorem q11EdgeS003G019082E0LogP2_exact : (q11EdgeS003G019082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G019082E0LogP2 := by
  have hBridge1 : q11EdgeS003G019082E0LogP2 = N3.frac (661609562895287443282035660970524289373750625) (777867644314210333754316735229988564557978846561) := rfl
  have hBridge2 : q11EdgeS003G019082E0LogP1 = N3.frac (25721772156974088306225) (881968051753696083820081) := rfl
  have hBridge3 : q11EdgeS003G019082E0LogY = N3.frac (-160380086535) (939131541241) := rfl
  have hInt4 : (939131541241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (939131541241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (881968051753696083820081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-160380086535 : Int) * (-160380086535 : Int) * (881968051753696083820081 : Int) = (25721772156974088306225 : Int) * 939131541241 * 939131541241 := rfl
  have hBridge8 : (q11EdgeS003G019082E0LogY * q11EdgeS003G019082E0LogY) = N3.frac (25721772156974088306225) (881968051753696083820081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082E0LogY ^ 2) = (q11EdgeS003G019082E0LogY * q11EdgeS003G019082E0LogY) := pow_two q11EdgeS003G019082E0LogY
  have hBridge10 : (q11EdgeS003G019082E0LogY ^ 2) = N3.frac (25721772156974088306225) (881968051753696083820081) := hBridge9.trans hBridge8
  have hInt11 : (881968051753696083820081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (881968051753696083820081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (777867644314210333754316735229988564557978846561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25721772156974088306225 : Int) * (25721772156974088306225 : Int) * (777867644314210333754316735229988564557978846561 : Int) = (661609562895287443282035660970524289373750625 : Int) * 881968051753696083820081 * 881968051753696083820081 := rfl
  have hBridge15 : (q11EdgeS003G019082E0LogP1 * (q11EdgeS003G019082E0LogY ^ 2)) = N3.frac (661609562895287443282035660970524289373750625) (777867644314210333754316735229988564557978846561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (777867644314210333754316735229988564557978846561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (777867644314210333754316735229988564557978846561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (661609562895287443282035660970524289373750625 : Int) * 777867644314210333754316735229988564557978846561 = (661609562895287443282035660970524289373750625 : Int) * 777867644314210333754316735229988564557978846561 := rfl
  have hBridge19 : (q11EdgeS003G019082E0LogP1 * (q11EdgeS003G019082E0LogY ^ 2)) = q11EdgeS003G019082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082E0LogY ^ 2) 1 q11EdgeS003G019082E0LogP1 q11EdgeS003G019082E0LogP2 q11EdgeS003G019082E0LogP1_exact hBridge19
theorem q11EdgeS003G019082E0LogP3_exact : (q11EdgeS003G019082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G019082E0LogP3 := by
  have hBridge1 : q11EdgeS003G019082E0LogP3 = N3.frac (17017770433667801440731227272011796475100251848098896012281785140625) (686054410778041116915326269213069183435252587586918757672155571029591441) := rfl
  have hBridge2 : q11EdgeS003G019082E0LogP2 = N3.frac (661609562895287443282035660970524289373750625) (777867644314210333754316735229988564557978846561) := rfl
  have hBridge3 : q11EdgeS003G019082E0LogY = N3.frac (-160380086535) (939131541241) := rfl
  have hInt4 : (939131541241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (939131541241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (881968051753696083820081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-160380086535 : Int) * (-160380086535 : Int) * (881968051753696083820081 : Int) = (25721772156974088306225 : Int) * 939131541241 * 939131541241 := rfl
  have hBridge8 : (q11EdgeS003G019082E0LogY * q11EdgeS003G019082E0LogY) = N3.frac (25721772156974088306225) (881968051753696083820081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082E0LogY ^ 2) = (q11EdgeS003G019082E0LogY * q11EdgeS003G019082E0LogY) := pow_two q11EdgeS003G019082E0LogY
  have hBridge10 : (q11EdgeS003G019082E0LogY ^ 2) = N3.frac (25721772156974088306225) (881968051753696083820081) := hBridge9.trans hBridge8
  have hInt11 : (777867644314210333754316735229988564557978846561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (881968051753696083820081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (686054410778041116915326269213069183435252587586918757672155571029591441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (661609562895287443282035660970524289373750625 : Int) * (25721772156974088306225 : Int) * (686054410778041116915326269213069183435252587586918757672155571029591441 : Int) = (17017770433667801440731227272011796475100251848098896012281785140625 : Int) * 777867644314210333754316735229988564557978846561 * 881968051753696083820081 := rfl
  have hBridge15 : (q11EdgeS003G019082E0LogP2 * (q11EdgeS003G019082E0LogY ^ 2)) = N3.frac (17017770433667801440731227272011796475100251848098896012281785140625) (686054410778041116915326269213069183435252587586918757672155571029591441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (686054410778041116915326269213069183435252587586918757672155571029591441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (686054410778041116915326269213069183435252587586918757672155571029591441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17017770433667801440731227272011796475100251848098896012281785140625 : Int) * 686054410778041116915326269213069183435252587586918757672155571029591441 = (17017770433667801440731227272011796475100251848098896012281785140625 : Int) * 686054410778041116915326269213069183435252587586918757672155571029591441 := rfl
  have hBridge19 : (q11EdgeS003G019082E0LogP2 * (q11EdgeS003G019082E0LogY ^ 2)) = q11EdgeS003G019082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082E0LogY ^ 2) 2 q11EdgeS003G019082E0LogP2 q11EdgeS003G019082E0LogP3 q11EdgeS003G019082E0LogP2_exact hBridge19
theorem q11EdgeS003G019082E0LogP4_exact : (q11EdgeS003G019082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G019082E0LogP4 := by
  have hBridge1 : q11EdgeS003G019082E0LogP4 = N3.frac (437727213714493311229394518344662360575632103471667554692834634658998640322550779687890625) (605078072070938840174576201164245120416482627512422878200092812927358600307221850017543981526721) := rfl
  have hBridge2 : q11EdgeS003G019082E0LogP3 = N3.frac (17017770433667801440731227272011796475100251848098896012281785140625) (686054410778041116915326269213069183435252587586918757672155571029591441) := rfl
  have hBridge3 : q11EdgeS003G019082E0LogY = N3.frac (-160380086535) (939131541241) := rfl
  have hInt4 : (939131541241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (939131541241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (881968051753696083820081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-160380086535 : Int) * (-160380086535 : Int) * (881968051753696083820081 : Int) = (25721772156974088306225 : Int) * 939131541241 * 939131541241 := rfl
  have hBridge8 : (q11EdgeS003G019082E0LogY * q11EdgeS003G019082E0LogY) = N3.frac (25721772156974088306225) (881968051753696083820081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082E0LogY ^ 2) = (q11EdgeS003G019082E0LogY * q11EdgeS003G019082E0LogY) := pow_two q11EdgeS003G019082E0LogY
  have hBridge10 : (q11EdgeS003G019082E0LogY ^ 2) = N3.frac (25721772156974088306225) (881968051753696083820081) := hBridge9.trans hBridge8
  have hInt11 : (686054410778041116915326269213069183435252587586918757672155571029591441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (881968051753696083820081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (605078072070938840174576201164245120416482627512422878200092812927358600307221850017543981526721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17017770433667801440731227272011796475100251848098896012281785140625 : Int) * (25721772156974088306225 : Int) * (605078072070938840174576201164245120416482627512422878200092812927358600307221850017543981526721 : Int) = (437727213714493311229394518344662360575632103471667554692834634658998640322550779687890625 : Int) * 686054410778041116915326269213069183435252587586918757672155571029591441 * 881968051753696083820081 := rfl
  have hBridge15 : (q11EdgeS003G019082E0LogP3 * (q11EdgeS003G019082E0LogY ^ 2)) = N3.frac (437727213714493311229394518344662360575632103471667554692834634658998640322550779687890625) (605078072070938840174576201164245120416482627512422878200092812927358600307221850017543981526721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (605078072070938840174576201164245120416482627512422878200092812927358600307221850017543981526721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (605078072070938840174576201164245120416482627512422878200092812927358600307221850017543981526721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (437727213714493311229394518344662360575632103471667554692834634658998640322550779687890625 : Int) * 605078072070938840174576201164245120416482627512422878200092812927358600307221850017543981526721 = (437727213714493311229394518344662360575632103471667554692834634658998640322550779687890625 : Int) * 605078072070938840174576201164245120416482627512422878200092812927358600307221850017543981526721 := rfl
  have hBridge19 : (q11EdgeS003G019082E0LogP3 * (q11EdgeS003G019082E0LogY ^ 2)) = q11EdgeS003G019082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082E0LogY ^ 2) 3 q11EdgeS003G019082E0LogP3 q11EdgeS003G019082E0LogP4 q11EdgeS003G019082E0LogP3_exact hBridge19
theorem q11EdgeS003G019082E0LogP5_exact : (q11EdgeS003G019082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G019082E0LogP5 := by
  have hBridge1 : q11EdgeS003G019082E0LogP5 = N3.frac (11259119658071300346624221430966300196282177820759877134866211629111294620909446169878446925156168013049306640625) (533659528383288435934242804285961913731703703799232171763876893028661379008060710990784454462685306931922463448257884401) := rfl
  have hBridge2 : q11EdgeS003G019082E0LogP4 = N3.frac (437727213714493311229394518344662360575632103471667554692834634658998640322550779687890625) (605078072070938840174576201164245120416482627512422878200092812927358600307221850017543981526721) := rfl
  have hBridge3 : q11EdgeS003G019082E0LogY = N3.frac (-160380086535) (939131541241) := rfl
  have hInt4 : (939131541241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (939131541241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (881968051753696083820081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-160380086535 : Int) * (-160380086535 : Int) * (881968051753696083820081 : Int) = (25721772156974088306225 : Int) * 939131541241 * 939131541241 := rfl
  have hBridge8 : (q11EdgeS003G019082E0LogY * q11EdgeS003G019082E0LogY) = N3.frac (25721772156974088306225) (881968051753696083820081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082E0LogY ^ 2) = (q11EdgeS003G019082E0LogY * q11EdgeS003G019082E0LogY) := pow_two q11EdgeS003G019082E0LogY
  have hBridge10 : (q11EdgeS003G019082E0LogY ^ 2) = N3.frac (25721772156974088306225) (881968051753696083820081) := hBridge9.trans hBridge8
  have hInt11 : (605078072070938840174576201164245120416482627512422878200092812927358600307221850017543981526721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (881968051753696083820081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (533659528383288435934242804285961913731703703799232171763876893028661379008060710990784454462685306931922463448257884401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (437727213714493311229394518344662360575632103471667554692834634658998640322550779687890625 : Int) * (25721772156974088306225 : Int) * (533659528383288435934242804285961913731703703799232171763876893028661379008060710990784454462685306931922463448257884401 : Int) = (11259119658071300346624221430966300196282177820759877134866211629111294620909446169878446925156168013049306640625 : Int) * 605078072070938840174576201164245120416482627512422878200092812927358600307221850017543981526721 * 881968051753696083820081 := rfl
  have hBridge15 : (q11EdgeS003G019082E0LogP4 * (q11EdgeS003G019082E0LogY ^ 2)) = N3.frac (11259119658071300346624221430966300196282177820759877134866211629111294620909446169878446925156168013049306640625) (533659528383288435934242804285961913731703703799232171763876893028661379008060710990784454462685306931922463448257884401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (533659528383288435934242804285961913731703703799232171763876893028661379008060710990784454462685306931922463448257884401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (533659528383288435934242804285961913731703703799232171763876893028661379008060710990784454462685306931922463448257884401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11259119658071300346624221430966300196282177820759877134866211629111294620909446169878446925156168013049306640625 : Int) * 533659528383288435934242804285961913731703703799232171763876893028661379008060710990784454462685306931922463448257884401 = (11259119658071300346624221430966300196282177820759877134866211629111294620909446169878446925156168013049306640625 : Int) * 533659528383288435934242804285961913731703703799232171763876893028661379008060710990784454462685306931922463448257884401 := rfl
  have hBridge19 : (q11EdgeS003G019082E0LogP4 * (q11EdgeS003G019082E0LogY ^ 2)) = q11EdgeS003G019082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082E0LogY ^ 2) 4 q11EdgeS003G019082E0LogP4 q11EdgeS003G019082E0LogP5 q11EdgeS003G019082E0LogP4_exact hBridge19
theorem q11EdgeS003G019082E0LogP6_exact : (q11EdgeS003G019082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G019082E0LogP6 := by
  have hBridge1 : q11EdgeS003G019082E0LogP6 = N3.frac (289604510533017990715827321503133899813317565312313558085161029427619230983004586769058917912725448329168431247376746240477051025390625) (470670654548005179447518346775795086704835731997695020472166546929819297404915632965807879921811540736935736467034883205233818845011275380456481) := rfl
  have hBridge2 : q11EdgeS003G019082E0LogP5 = N3.frac (11259119658071300346624221430966300196282177820759877134866211629111294620909446169878446925156168013049306640625) (533659528383288435934242804285961913731703703799232171763876893028661379008060710990784454462685306931922463448257884401) := rfl
  have hBridge3 : q11EdgeS003G019082E0LogY = N3.frac (-160380086535) (939131541241) := rfl
  have hInt4 : (939131541241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (939131541241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (881968051753696083820081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-160380086535 : Int) * (-160380086535 : Int) * (881968051753696083820081 : Int) = (25721772156974088306225 : Int) * 939131541241 * 939131541241 := rfl
  have hBridge8 : (q11EdgeS003G019082E0LogY * q11EdgeS003G019082E0LogY) = N3.frac (25721772156974088306225) (881968051753696083820081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082E0LogY ^ 2) = (q11EdgeS003G019082E0LogY * q11EdgeS003G019082E0LogY) := pow_two q11EdgeS003G019082E0LogY
  have hBridge10 : (q11EdgeS003G019082E0LogY ^ 2) = N3.frac (25721772156974088306225) (881968051753696083820081) := hBridge9.trans hBridge8
  have hInt11 : (533659528383288435934242804285961913731703703799232171763876893028661379008060710990784454462685306931922463448257884401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (881968051753696083820081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (470670654548005179447518346775795086704835731997695020472166546929819297404915632965807879921811540736935736467034883205233818845011275380456481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11259119658071300346624221430966300196282177820759877134866211629111294620909446169878446925156168013049306640625 : Int) * (25721772156974088306225 : Int) * (470670654548005179447518346775795086704835731997695020472166546929819297404915632965807879921811540736935736467034883205233818845011275380456481 : Int) = (289604510533017990715827321503133899813317565312313558085161029427619230983004586769058917912725448329168431247376746240477051025390625 : Int) * 533659528383288435934242804285961913731703703799232171763876893028661379008060710990784454462685306931922463448257884401 * 881968051753696083820081 := rfl
  have hBridge15 : (q11EdgeS003G019082E0LogP5 * (q11EdgeS003G019082E0LogY ^ 2)) = N3.frac (289604510533017990715827321503133899813317565312313558085161029427619230983004586769058917912725448329168431247376746240477051025390625) (470670654548005179447518346775795086704835731997695020472166546929819297404915632965807879921811540736935736467034883205233818845011275380456481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (470670654548005179447518346775795086704835731997695020472166546929819297404915632965807879921811540736935736467034883205233818845011275380456481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (470670654548005179447518346775795086704835731997695020472166546929819297404915632965807879921811540736935736467034883205233818845011275380456481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (289604510533017990715827321503133899813317565312313558085161029427619230983004586769058917912725448329168431247376746240477051025390625 : Int) * 470670654548005179447518346775795086704835731997695020472166546929819297404915632965807879921811540736935736467034883205233818845011275380456481 = (289604510533017990715827321503133899813317565312313558085161029427619230983004586769058917912725448329168431247376746240477051025390625 : Int) * 470670654548005179447518346775795086704835731997695020472166546929819297404915632965807879921811540736935736467034883205233818845011275380456481 := rfl
  have hBridge19 : (q11EdgeS003G019082E0LogP5 * (q11EdgeS003G019082E0LogY ^ 2)) = q11EdgeS003G019082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082E0LogY ^ 2) 5 q11EdgeS003G019082E0LogP5 q11EdgeS003G019082E0LogP6 q11EdgeS003G019082E0LogP5_exact hBridge19
def q11EdgeS003G019082E0LogPositive : QI := ⟨((1907116216013 : Rat) / 1099511627776), ((476779054123 : Rat) / 274877906944)⟩
theorem q11EdgeS003G019082E0LogPositive_exact : logPos q11EdgeS003G019082E0LogArgument q11EdgeS003G019082E0LogK = q11EdgeS003G019082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G019082E0LogArgument q11EdgeS003G019082E0LogK q11EdgeS003G019082E0LogDown q11EdgeS003G019082E0LogUp q11EdgeS003G019082E0LogY q11EdgeS003G019082E0LogH0 q11EdgeS003G019082E0LogP6 q11EdgeS003G019082E0LogPositive
    q11EdgeS003G019082E0LogDown_exact q11EdgeS003G019082E0LogUp_exact q11EdgeS003G019082E0LogY_exact q11EdgeS003G019082E0LogH0_exact q11EdgeS003G019082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082E0LogDown = N3.frac (389375727353) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G019082E0LogUp = N3.frac (778751454707) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G019082E0LogY = N3.frac (-160380086535) (939131541241) := rfl
  have hBridge7 : q11EdgeS003G019082E0LogH0 = N3.frac (41498390537592107581437379388722535031089605125493732419952060622828855654361693176381552680733375981491325497484127250652) (41091783685513209566936695930019067357341185192540877225818520763206926183620674746290402993626768633758029685515857098877) := rfl
  have hBridge8 : q11EdgeS003G019082E0LogP6 = N3.frac (289604510533017990715827321503133899813317565312313558085161029427619230983004586769058917912725448329168431247376746240477051025390625) (470670654548005179447518346775795086704835731997695020472166546929819297404915632965807879921811540736935736467034883205233818845011275380456481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (389375727353 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 389375727352 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G019082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (939131541241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 939131541240 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-160380086535 : Int) * 1 < (0 : Int) * 939131541241 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160380086534 rfl
  have hBridge16 : q11EdgeS003G019082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G019082E0LogY) = N3.frac (160380086535) (939131541241) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-160380086535) (939131541241))
  have hInt18 : (939131541241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (41091783685513209566936695930019067357341185192540877225818520763206926183620674746290402993626768633758029685515857098877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38590590144917799744661885403838978605817220145756521365977103802113280192629802444196072810771707527335694280417937411413467940286357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-160380086535 : Int) * (41498390537592107581437379388722535031089605125493732419952060622828855654361693176381552680733375981491325497484127250652 : Int) * (38590590144917799744661885403838978605817220145756521365977103802113280192629802444196072810771707527335694280417937411413467940286357 : Int) = (-6655515465482247384443956466046945571390719785365664340112046443240857866341552401817192437113680067174269341638356253248519395170820 : Int) * 939131541241 * 41091783685513209566936695930019067357341185192540877225818520763206926183620674746290402993626768633758029685515857098877 := rfl
  have hBridge22 : (q11EdgeS003G019082E0LogY * q11EdgeS003G019082E0LogH0) = N3.frac (-6655515465482247384443956466046945571390719785365664340112046443240857866341552401817192437113680067174269341638356253248519395170820) (38590590144917799744661885403838978605817220145756521365977103802113280192629802444196072810771707527335694280417937411413467940286357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (38590590144917799744661885403838978605817220145756521365977103802113280192629802444196072810771707527335694280417937411413467940286357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38590590144917799744661885403838978605817220145756521365977103802113280192629802444196072810771707527335694280417937411413467940286357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6655515465482247384443956466046945571390719785365664340112046443240857866341552401817192437113680067174269341638356253248519395170820 : Int) * (38590590144917799744661885403838978605817220145756521365977103802113280192629802444196072810771707527335694280417937411413467940286357 : Int) = (-13311030930964494768887912932093891142781439570731328680224092886481715732683104803634384874227360134348538683276712506497038790341640 : Int) * 1 * 38590590144917799744661885403838978605817220145756521365977103802113280192629802444196072810771707527335694280417937411413467940286357 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G019082E0LogY * q11EdgeS003G019082E0LogH0)) = N3.frac (-13311030930964494768887912932093891142781439570731328680224092886481715732683104803634384874227360134348538683276712506497038790341640) (38590590144917799744661885403838978605817220145756521365977103802113280192629802444196072810771707527335694280417937411413467940286357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (939131541241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (470670654548005179447518346775795086704835731997695020472166546929819297404915632965807879921811540736935736467034883205233818845011275380456481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (442021657222578390396598681880176742850307609038723744435496816760642153433502170036754222125673530825019315123857878053841662409691629552071173651657232921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (160380086535 : Int) * (289604510533017990715827321503133899813317565312313558085161029427619230983004586769058917912725448329168431247376746240477051025390625 : Int) * (442021657222578390396598681880176742850307609038723744435496816760642153433502170036754222125673530825019315123857878053841662409691629552071173651657232921 : Int) = (46446796460211744325716212416789881125751891470224362746751874799011253784084428740323585315356368980728704168044480553794445363133758919677734375 : Int) * 939131541241 * 470670654548005179447518346775795086704835731997695020472166546929819297404915632965807879921811540736935736467034883205233818845011275380456481 := rfl
  have hBridge32 : ((-q11EdgeS003G019082E0LogY) * q11EdgeS003G019082E0LogP6) = N3.frac (46446796460211744325716212416789881125751891470224362746751874799011253784084428740323585315356368980728704168044480553794445363133758919677734375) (442021657222578390396598681880176742850307609038723744435496816760642153433502170036754222125673530825019315123857878053841662409691629552071173651657232921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (939131541241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (939131541241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (881968051753696083820081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-160380086535 : Int) * (-160380086535 : Int) * (881968051753696083820081 : Int) = (25721772156974088306225 : Int) * 939131541241 * 939131541241 := rfl
  have hBridge37 : (q11EdgeS003G019082E0LogY * q11EdgeS003G019082E0LogY) = N3.frac (25721772156974088306225) (881968051753696083820081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G019082E0LogY ^ 2) = (q11EdgeS003G019082E0LogY * q11EdgeS003G019082E0LogY) := pow_two q11EdgeS003G019082E0LogY
  have hBridge39 : (q11EdgeS003G019082E0LogY ^ 2) = N3.frac (25721772156974088306225) (881968051753696083820081) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (881968051753696083820081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (881968051753696083820081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 881968051753696083820081 - (25721772156974088306225 : Int) * 1) * (881968051753696083820081 : Int) = (856246279596721995513856 : Int) * 1 * 881968051753696083820081 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G019082E0LogY ^ 2)) = N3.frac (856246279596721995513856) (881968051753696083820081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (442021657222578390396598681880176742850307609038723744435496816760642153433502170036754222125673530825019315123857878053841662409691629552071173651657232921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (881968051753696083820081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (429130509597763516254111485120955188449672159252318330659775688555066156488030181704243561146193275225081129961163903146303449616080615342741529899298717696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (856246279596721995513856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (46446796460211744325716212416789881125751891470224362746751874799011253784084428740323585315356368980728704168044480553794445363133758919677734375 : Int) * 881968051753696083820081 * (429130509597763516254111485120955188449672159252318330659775688555066156488030181704243561146193275225081129961163903146303449616080615342741529899298717696 : Int) = (46446796460211744325716212416789881125751891470224362746751874799011253784084428740323585315356368980728704168044480553794445363133758919677734375 : Int) * 442021657222578390396598681880176742850307609038723744435496816760642153433502170036754222125673530825019315123857878053841662409691629552071173651657232921 * (856246279596721995513856 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G019082E0LogY) * q11EdgeS003G019082E0LogP6) / ((1 : Rat) - (q11EdgeS003G019082E0LogY ^ 2))) = N3.frac (46446796460211744325716212416789881125751891470224362746751874799011253784084428740323585315356368980728704168044480553794445363133758919677734375) (429130509597763516254111485120955188449672159252318330659775688555066156488030181704243561146193275225081129961163903146303449616080615342741529899298717696) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (429130509597763516254111485120955188449672159252318330659775688555066156488030181704243561146193275225081129961163903146303449616080615342741529899298717696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (214565254798881758127055742560477594224836079626159165329887844277533078244015090852121780573096637612540564980581951573151724808040307671370764949649358848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (46446796460211744325716212416789881125751891470224362746751874799011253784084428740323585315356368980728704168044480553794445363133758919677734375 : Int) * (214565254798881758127055742560477594224836079626159165329887844277533078244015090852121780573096637612540564980581951573151724808040307671370764949649358848 : Int) = (46446796460211744325716212416789881125751891470224362746751874799011253784084428740323585315356368980728704168044480553794445363133758919677734375 : Int) * 1 * 429130509597763516254111485120955188449672159252318330659775688555066156488030181704243561146193275225081129961163903146303449616080615342741529899298717696 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G019082E0LogY) * q11EdgeS003G019082E0LogP6) / ((1 : Rat) - (q11EdgeS003G019082E0LogY ^ 2)))) = N3.frac (46446796460211744325716212416789881125751891470224362746751874799011253784084428740323585315356368980728704168044480553794445363133758919677734375) (214565254798881758127055742560477594224836079626159165329887844277533078244015090852121780573096637612540564980581951573151724808040307671370764949649358848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS003G019082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G019082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G019082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G019082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((778751454707 : Int) * 549755813888 - (389375727353 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G019082E0LogUp - q11EdgeS003G019082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (778751454706 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (389375727353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (778751454706 : Int) = (1 : Int) * 1099511627776 * (389375727353 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G019082E0LogUp - q11EdgeS003G019082E0LogDown) / q11EdgeS003G019082E0LogDown) = N3.frac (1) (778751454706) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (38590590144917799744661885403838978605817220145756521365977103802113280192629802444196072810771707527335694280417937411413467940286357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (214565254798881758127055742560477594224836079626159165329887844277533078244015090852121780573096637612540564980581951573151724808040307671370764949649358848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (16521524619513895375783292177156774755312378131214255730401364009370047024789161995613377104128441096165623503504810271132682810219103690695548901123000631296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-13311030930964494768887912932093891142781439570731328680224092886481715732683104803634384874227360134348538683276712506497038790341640 : Int) * 214565254798881758127055742560477594224836079626159165329887844277533078244015090852121780573096637612540564980581951573151724808040307671370764949649358848 - (46446796460211744325716212416789881125751891470224362746751874799011253784084428740323585315356368980728704168044480553794445363133758919677734375 : Int) * 38590590144917799744661885403838978605817220145756521365977103802113280192629802444196072810771707527335694280417937411413467940286357) * (16521524619513895375783292177156774755312378131214255730401364009370047024789161995613377104128441096165623503504810271132682810219103690695548901123000631296 : Int) = (-5698760359694023060659821372530610721005170336867628887133126877160941300642654837166733635886647574158441028279183725267529255792618402491875695325982428795 : Int) * 38590590144917799744661885403838978605817220145756521365977103802113280192629802444196072810771707527335694280417937411413467940286357 * 214565254798881758127055742560477594224836079626159165329887844277533078244015090852121780573096637612540564980581951573151724808040307671370764949649358848 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G019082E0LogY * q11EdgeS003G019082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G019082E0LogY) * q11EdgeS003G019082E0LogP6) / ((1 : Rat) - (q11EdgeS003G019082E0LogY ^ 2))))) = N3.frac (-5698760359694023060659821372530610721005170336867628887133126877160941300642654837166733635886647574158441028279183725267529255792618402491875695325982428795) (16521524619513895375783292177156774755312378131214255730401364009370047024789161995613377104128441096165623503504810271132682810219103690695548901123000631296) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G019082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (16521524619513895375783292177156774755312378131214255730401364009370047024789161995613377104128441096165623503504810271132682810219103690695548901123000631296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7878076848751971900836607063845050218254269662482383599472696308789275658030110357100189735473843143542110206367879043165532498464156957004332018434048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5698760359694023060659821372530610721005170336867628887133126877160941300642654837166733635886647574158441028279183725267529255792618402491875695325982428795 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 16521524619513895375783292177156774755312378131214255730401364009370047024789161995613377104128441096165623503504810271132682810219103690695548901123000631296) * (7878076848751971900836607063845050218254269662482383599472696308789275658030110357100189735473843143542110206367879043165532498464156957004332018434048000000000000000000000 : Int) = (13664619572643907659674043867863678397295771543698481192762910017598607552496916944476720448774598719824791592605595806689558002983442082975444555150659138450644120044505673 : Int) * 16521524619513895375783292177156774755312378131214255730401364009370047024789161995613377104128441096165623503504810271132682810219103690695548901123000631296 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G019082E0LogY * q11EdgeS003G019082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G019082E0LogY) * q11EdgeS003G019082E0LogP6) / ((1 : Rat) - (q11EdgeS003G019082E0LogY ^ 2))))) + ((q11EdgeS003G019082E0LogK : Rat) * L2.lo)) = N3.frac (13664619572643907659674043867863678397295771543698481192762910017598607552496916944476720448774598719824791592605595806689558002983442082975444555150659138450644120044505673) (7878076848751971900836607063845050218254269662482383599472696308789275658030110357100189735473843143542110206367879043165532498464156957004332018434048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (38590590144917799744661885403838978605817220145756521365977103802113280192629802444196072810771707527335694280417937411413467940286357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (214565254798881758127055742560477594224836079626159165329887844277533078244015090852121780573096637612540564980581951573151724808040307671370764949649358848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (16521524619513895375783292177156774755312378131214255730401364009370047024789161995613377104128441096165623503504810271132682810219103690695548901123000631296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-13311030930964494768887912932093891142781439570731328680224092886481715732683104803634384874227360134348538683276712506497038790341640 : Int) * 214565254798881758127055742560477594224836079626159165329887844277533078244015090852121780573096637612540564980581951573151724808040307671370764949649358848 + (46446796460211744325716212416789881125751891470224362746751874799011253784084428740323585315356368980728704168044480553794445363133758919677734375 : Int) * 38590590144917799744661885403838978605817220145756521365977103802113280192629802444196072810771707527335694280417937411413467940286357) * (16521524619513895375783292177156774755312378131214255730401364009370047024789161995613377104128441096165623503504810271132682810219103690695548901123000631296 : Int) = (-5698760352541216405787212746370314008819528643501837600718575014161152581594921754417731609876815435593560205246963283388679250508273816569276821695611335045 : Int) * 38590590144917799744661885403838978605817220145756521365977103802113280192629802444196072810771707527335694280417937411413467940286357 * 214565254798881758127055742560477594224836079626159165329887844277533078244015090852121780573096637612540564980581951573151724808040307671370764949649358848 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G019082E0LogY * q11EdgeS003G019082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082E0LogY) * q11EdgeS003G019082E0LogP6) / ((1 : Rat) - (q11EdgeS003G019082E0LogY ^ 2))))) = N3.frac (-5698760352541216405787212746370314008819528643501837600718575014161152581594921754417731609876815435593560205246963283388679250508273816569276821695611335045) (16521524619513895375783292177156774755312378131214255730401364009370047024789161995613377104128441096165623503504810271132682810219103690695548901123000631296) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (16521524619513895375783292177156774755312378131214255730401364009370047024789161995613377104128441096165623503504810271132682810219103690695548901123000631296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (778751454706 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (16521524619513895375783292177156774755312378131214255730401364009370047024789161995613377104128441096165623503504810271132682810219103690695548901123000631296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5698760352541216405787212746370314008819528643501837600718575014161152581594921754417731609876815435593560205246963283388679250508273816569276821695611335045 : Int) * 778751454706 + (1 : Int) * 16521524619513895375783292177156774755312378131214255730401364009370047024789161995613377104128441096165623503504810271132682810219103690695548901123000631296) * (16521524619513895375783292177156774755312378131214255730401364009370047024789161995613377104128441096165623503504810271132682810219103690695548901123000631296 : Int) = (-5698760352520001004493675229504829215425968558258697935325978967768116177381817908771059023415021771883621097361909352771354540825867961601280100519293809029 : Int) * 16521524619513895375783292177156774755312378131214255730401364009370047024789161995613377104128441096165623503504810271132682810219103690695548901123000631296 * 778751454706 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G019082E0LogY * q11EdgeS003G019082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082E0LogY) * q11EdgeS003G019082E0LogP6) / ((1 : Rat) - (q11EdgeS003G019082E0LogY ^ 2))))) + ((q11EdgeS003G019082E0LogUp - q11EdgeS003G019082E0LogDown) / q11EdgeS003G019082E0LogDown)) = N3.frac (-5698760352520001004493675229504829215425968558258697935325978967768116177381817908771059023415021771883621097361909352771354540825867961601280100519293809029) (16521524619513895375783292177156774755312378131214255730401364009370047024789161995613377104128441096165623503504810271132682810219103690695548901123000631296) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G019082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (16521524619513895375783292177156774755312378131214255730401364009370047024789161995613377104128441096165623503504810271132682810219103690695548901123000631296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7878076848751971900836607063845050218254269662482383599472696308789275658030110357100189735473843143542110206367879043165532498464156957004332018434048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5698760352520001004493675229504829215425968558258697935325978967768116177381817908771059023415021771883621097361909352771354540825867961601280100519293809029 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 16521524619513895375783292177156774755312378131214255730401364009370047024789161995613377104128441096165623503504810271132682810219103690695548901123000631296) * (7878076848751971900836607063845050218254269662482383599472696308789275658030110357100189735473843143542110206367879043165532498464156957004332018434048000000000000000000000 : Int) = (13664619576064747949846482831221757922149740953231219533175567299372397859757449810203088758532781859750586223719439579475065007472036553812080928306894800356927807017776567 : Int) * 16521524619513895375783292177156774755312378131214255730401364009370047024789161995613377104128441096165623503504810271132682810219103690695548901123000631296 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G019082E0LogY * q11EdgeS003G019082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082E0LogY) * q11EdgeS003G019082E0LogP6) / ((1 : Rat) - (q11EdgeS003G019082E0LogY ^ 2))))) + ((q11EdgeS003G019082E0LogUp - q11EdgeS003G019082E0LogDown) / q11EdgeS003G019082E0LogDown)) + ((q11EdgeS003G019082E0LogK : Rat) * L2.hi)) = N3.frac (13664619576064747949846482831221757922149740953231219533175567299372397859757449810203088758532781859750586223719439579475065007472036553812080928306894800356927807017776567) (7878076848751971900836607063845050218254269662482383599472696308789275658030110357100189735473843143542110206367879043165532498464156957004332018434048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7878076848751971900836607063845050218254269662482383599472696308789275658030110357100189735473843143542110206367879043165532498464156957004332018434048000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1907116216013 : Int) * 7878076848751971900836607063845050218254269662482383599472696308789275658030110357100189735473843143542110206367879043165532498464156957004332018434048000000000000000000000 ≤ (13664619572643907659674043867863678397295771543698481192762910017598607552496916944476720448774598719824791592605595806689558002983442082975444555150659138450644120044505673 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6012417802029674141305615880598069139431289094570057759945810299337860993361097329045093505028351216402073149222322105151519075540685226297250675186843065817582085496373248 rfl
  have hInt115 : (13664619572643907659674043867863678397295771543698481192762910017598607552496916944476720448774598719824791592605595806689558002983442082975444555150659138450644120044505673 : Int) * 1099511627776 < ((1907116216013 : Int)+1) * 7878076848751971900836607063845050218254269662482383599472696308789275658030110357100189735473843143542110206367879043165532498464156957004332018434048000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1865659046722297759530991183246981078822980567912325839526886009451414664669013028055096230445491927140037057145556938014013422923471730707081343247204934182417914503626751 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G019082E0LogY * q11EdgeS003G019082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G019082E0LogY) * q11EdgeS003G019082E0LogP6) / ((1 : Rat) - (q11EdgeS003G019082E0LogY ^ 2))))) + ((q11EdgeS003G019082E0LogK : Rat) * L2.lo))) = N3.frac (1907116216013) 1099511627776 := root129_rdn_cert (1907116216013 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7878076848751971900836607063845050218254269662482383599472696308789275658030110357100189735473843143542110206367879043165532498464156957004332018434048000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1907116216492 : Int)-1) * 7878076848751971900836607063845050218254269662482383599472696308789275658030110357100189735473843143542110206367879043165532498464156957004332018434048000000000000000000000 < (13664619576064747949846482831221757922149740953231219533175567299372397859757449810203088758532781859750586223719439579475065007472036553812080928306894800356927807017776567 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1545359907809645875255476896108618984141094657796308648716652047383778970913607502276129064660559309537217088930035678731229865617079003848169250950670892633509350439124991 rfl
  have hInt119 : (13664619576064747949846482831221757922149740953231219533175567299372397859757449810203088758532781859750586223719439579475065007472036553812080928306894800356927807017776567 : Int) * 1099511627776 ≤ (1907116216492 : Int) * 7878076848751971900836607063845050218254269662482383599472696308789275658030110357100189735473843143542110206367879043165532498464156957004332018434048000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6332716940942326025581130167736431234113175004686074950756044261405496687116502854824060670813283834004893117437843364434302632847077953156162767483377107366490649560875008 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G019082E0LogY * q11EdgeS003G019082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082E0LogY) * q11EdgeS003G019082E0LogP6) / ((1 : Rat) - (q11EdgeS003G019082E0LogY ^ 2))))) + ((q11EdgeS003G019082E0LogUp - q11EdgeS003G019082E0LogDown) / q11EdgeS003G019082E0LogDown)) + ((q11EdgeS003G019082E0LogK : Rat) * L2.hi))) = N3.frac (1907116216492) 1099511627776 := root129_rup_cert (1907116216492 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G019082E0LogPositive.lo = N3.frac (1907116216013) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G019082E0LogPositive.hi = N3.frac (476779054123) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1907116216013 : Int) * 1099511627776 = (1907116216013 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G019082E0LogY * q11EdgeS003G019082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G019082E0LogY) * q11EdgeS003G019082E0LogP6) / ((1 : Rat) - (q11EdgeS003G019082E0LogY ^ 2))))) + ((q11EdgeS003G019082E0LogK : Rat) * L2.lo))) = q11EdgeS003G019082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1907116216492 : Int) * 274877906944 = (476779054123 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G019082E0LogY * q11EdgeS003G019082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082E0LogY) * q11EdgeS003G019082E0LogP6) / ((1 : Rat) - (q11EdgeS003G019082E0LogY ^ 2))))) + ((q11EdgeS003G019082E0LogUp - q11EdgeS003G019082E0LogDown) / q11EdgeS003G019082E0LogDown)) + ((q11EdgeS003G019082E0LogK : Rat) * L2.hi))) = q11EdgeS003G019082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G019082E0LogValue : QI := ⟨((1907116216013 : Rat) / 1099511627776), ((476779054123 : Rat) / 274877906944)⟩
theorem q11EdgeS003G019082E0LogValue_exact : logI q11EdgeS003G019082E0LogArgument = q11EdgeS003G019082E0LogValue := by
  refine q11LogI082_exact q11EdgeS003G019082E0LogArgument q11EdgeS003G019082E0LogK q11EdgeS003G019082E0LogPositive q11EdgeS003G019082E0LogValue q11EdgeS003G019082E0LogK_exact q11EdgeS003G019082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082E0LogArgument = N3.frac (9175405820712614133040638615274844024591761) (1619333313675035703899554933184694025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1619333313675035703899554933184694025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1619333313675035703899554933184694024999999 rfl
  have hInt7 : (0 : Int) * 1619333313675035703899554933184694025000000 < (9175405820712614133040638615274844024591761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9175405820712614133040638615274844024591760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G019082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G019082E0LogPositive.lo = N3.frac (1907116216013) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G019082E0LogPositive.hi = N3.frac (476779054123) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G019082E0LogValue.lo = N3.frac (1907116216013) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G019082E0LogValue.hi = N3.frac (476779054123) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1907116216013 : Int) * 1099511627776 = (1907116216013 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G019082E0LogPositive.lo = q11EdgeS003G019082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (476779054123 : Int) * 274877906944 = (476779054123 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G019082E0LogPositive.hi = q11EdgeS003G019082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G019082E0AtanMagnitude : Rat := ((3004615951934666144681 : Rat) / 384303008175000000000)
def q11EdgeS003G019082E0AtanReduced : Rat := ((384303008175000000000 : Rat) / 3004615951934666144681)
def q11EdgeS003G019082E0AtanRatio : Rat := ((-1467403919234666144681 : Rat) / 12402766815913664578724)
def q11EdgeS003G019082E0AtanDown : Rat := ((-254074431 : Rat) / 2147483648)
def q11EdgeS003G019082E0AtanUp : Rat := ((-130086108671 : Rat) / 1099511627776)
def q11EdgeS003G019082E0AtanIndex : Nat := 1
theorem q11EdgeS003G019082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G019082E0AtanArgument = q11EdgeS003G019082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS003G019082E0AtanArgument = N3.frac (3004615951934666144681) (384303008175000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (384303008175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384303008174999999999 rfl
  have hInt5 : (0 : Int) * 384303008175000000000 ≤ (3004615951934666144681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3004615951934666144681 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G019082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G019082E0AtanMagnitude = N3.frac (3004615951934666144681) (384303008175000000000) := rfl
  have hInt8 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3004615951934666144681 : Int) * 384303008175000000000 = (3004615951934666144681 : Int) * 384303008175000000000 := rfl
  have hBridge11 : q11EdgeS003G019082E0AtanArgument = q11EdgeS003G019082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G019082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS003G019082E0AtanMagnitude = q11EdgeS003G019082E0AtanReduced := by
  have hBridge1 : q11EdgeS003G019082E0AtanMagnitude = N3.frac (3004615951934666144681) (384303008175000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (384303008175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384303008174999999999 rfl
  have hInt5 : (1 : Int) * 384303008175000000000 < (3004615951934666144681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2620312943759666144680 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G019082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3004615951934666144681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3004615951934666144681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 384303008175000000000 * (3004615951934666144681 : Int) = (384303008175000000000 : Int) * 1 * (3004615951934666144681 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G019082E0AtanMagnitude) = N3.frac (384303008175000000000) (3004615951934666144681) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G019082E0AtanReduced = N3.frac (384303008175000000000) (3004615951934666144681) := rfl
  have hInt14 : (3004615951934666144681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3004615951934666144681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (384303008175000000000 : Int) * 3004615951934666144681 = (384303008175000000000 : Int) * 3004615951934666144681 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G019082E0AtanMagnitude) = q11EdgeS003G019082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G019082E0AtanIndex_exact : atIdx q11EdgeS003G019082E0AtanReduced = q11EdgeS003G019082E0AtanIndex := by
  have hBridge1 : q11EdgeS003G019082E0AtanReduced = N3.frac (384303008175000000000) (3004615951934666144681) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3004615951934666144681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3004615951934666144680 rfl
  have hInt12 : (1 : Int) * 3004615951934666144681 ≤ (384303008175000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69808113465333855319 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G019082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3004615951934666144681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3004615951934666144680 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (384303008175000000000 : Int) * 8 < (3 : Int) * 3004615951934666144681 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5939423790403998434042 rfl
  have hBridge25 : q11EdgeS003G019082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G019082E0AtanIndex]
theorem q11EdgeS003G019082E0AtanRatio_exact : (q11EdgeS003G019082E0AtanReduced - (q11EdgeS003G019082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS003G019082E0AtanReduced * ((q11EdgeS003G019082E0AtanIndex : Rat) / 4)) = q11EdgeS003G019082E0AtanRatio := by
  have hBridge1 : q11EdgeS003G019082E0AtanReduced = N3.frac (384303008175000000000) (3004615951934666144681) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G019082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G019082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G019082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G019082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3004615951934666144681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12018463807738664578724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((384303008175000000000 : Int) * 4 - (1 : Int) * 3004615951934666144681) * (12018463807738664578724 : Int) = (-1467403919234666144681 : Int) * 3004615951934666144681 * 4 := rfl
  have hBridge16 : (q11EdgeS003G019082E0AtanReduced - ((q11EdgeS003G019082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1467403919234666144681) (12018463807738664578724) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3004615951934666144681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3004615951934666144681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (384303008175000000000 : Int) * (1 : Int) * (3004615951934666144681 : Int) = (96075752043750000000 : Int) * 3004615951934666144681 * 4 := rfl
  have hBridge22 : (q11EdgeS003G019082E0AtanReduced * ((q11EdgeS003G019082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (96075752043750000000) (3004615951934666144681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3004615951934666144681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3004615951934666144681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3004615951934666144681 + (96075752043750000000 : Int) * 1) * (3004615951934666144681 : Int) = (3100691703978416144681 : Int) * 1 * 3004615951934666144681 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G019082E0AtanReduced * ((q11EdgeS003G019082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3100691703978416144681) (3004615951934666144681) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12018463807738664578724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3004615951934666144681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12402766815913664578724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3100691703978416144681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1467403919234666144681 : Int) * 3004615951934666144681 * (12402766815913664578724 : Int) = (-1467403919234666144681 : Int) * 12018463807738664578724 * (3100691703978416144681 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G019082E0AtanReduced - ((q11EdgeS003G019082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G019082E0AtanReduced * ((q11EdgeS003G019082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1467403919234666144681) (12402766815913664578724) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G019082E0AtanRatio = N3.frac (-1467403919234666144681) (12402766815913664578724) := rfl
  have hInt35 : (12402766815913664578724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12402766815913664578724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1467403919234666144681 : Int) * 12402766815913664578724 = (-1467403919234666144681 : Int) * 12402766815913664578724 := rfl
  have hBridge38 : ((q11EdgeS003G019082E0AtanReduced - ((q11EdgeS003G019082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G019082E0AtanReduced * ((q11EdgeS003G019082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G019082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G019082E0AtanDown_exact : rdn q11EdgeS003G019082E0AtanRatio = q11EdgeS003G019082E0AtanDown := by
  have hBridge1 : q11EdgeS003G019082E0AtanRatio = N3.frac (-1467403919234666144681) (12402766815913664578724) := rfl
  have hInt2 : 0 < (12402766815913664578724 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-130086108672 : Int) * 12402766815913664578724 ≤ (-1467403919234666144681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5830580491522728835072 rfl
  have hInt4 : (-1467403919234666144681 : Int) * 1099511627776 < ((-130086108672 : Int)+1) * 12402766815913664578724 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6572186324390935743651 rfl
  have hBridge5 : (rdn q11EdgeS003G019082E0AtanRatio) = N3.frac (-130086108672) 1099511627776 := root129_rdn_cert (-130086108672 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G019082E0AtanDown = N3.frac (-254074431) (2147483648) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-130086108672 : Int) * 2147483648 = (-254074431 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G019082E0AtanRatio) = q11EdgeS003G019082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G019082E0AtanUp_exact : rup q11EdgeS003G019082E0AtanRatio = q11EdgeS003G019082E0AtanUp := by
  have hBridge1 : q11EdgeS003G019082E0AtanRatio = N3.frac (-1467403919234666144681) (12402766815913664578724) := rfl
  have hInt2 : 0 < (12402766815913664578724 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-130086108671 : Int)-1) * 12402766815913664578724 < (-1467403919234666144681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5830580491522728835071 rfl
  have hInt4 : (-1467403919234666144681 : Int) * 1099511627776 ≤ (-130086108671 : Int) * 12402766815913664578724 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6572186324390935743652 rfl
  have hBridge5 : (rup q11EdgeS003G019082E0AtanRatio) = N3.frac (-130086108671) 1099511627776 := root129_rup_cert (-130086108671 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G019082E0AtanUp = N3.frac (-130086108671) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-130086108671 : Int) * 1099511627776 = (-130086108671 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G019082E0AtanRatio) = q11EdgeS003G019082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G019082E0AtanH0 : Rat := ((799365079785680270611505460903397731229687988332379925784648246823300058207511154788058286549853 : Rat) / (385 * 2 ^ 310))
def q11EdgeS003G019082E0AtanH1 : Rat := ((172692354686099955807066959887209303857901657768833735388139182190013441015401 : Rat) / (1155 * 2 ^ 248))
def q11EdgeS003G019082E0AtanH2 : Rat := ((7477440773401730560788062005214253279250255098682719764573 : Rat) / (385 * 2 ^ 186))
def q11EdgeS003G019082E0AtanH3 : Rat := ((231426292198496653427723907095656419591 : Rat) / (77 * 2 ^ 124))
def q11EdgeS003G019082E0AtanH4 : Rat := ((50147561854309503095 : Rat) / 456556915824311402496)
def q11EdgeS003G019082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G019082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G019082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G019082E0AtanP1 : Rat := ((64553816487973761 : Rat) / 4611686018427387904)
def q11EdgeS003G019082E0AtanP2 : Rat := ((4167195223162992998962343424485121 : Rat) / (1 * 2 ^ 124))
def q11EdgeS003G019082E0AtanP3 : Rat := ((269008355705624713932383318073346213991359982910081 : Rat) / (1 * 2 ^ 186))
def q11EdgeS003G019082E0AtanP4 : Rat := ((17365516027952467022343209668510453416204903823015265784623950384641 : Rat) / (1 * 2 ^ 248))
def q11EdgeS003G019082E0AtanP5 : Rat := ((1121010334887410580772157907911731858660872001009429297811747727660809379926665404801 : Rat) / (1 * 2 ^ 310))
def q11EdgeS003G019082E0AtanP6 : Rat := ((72365495439443912582498272160863061054911388646980647028115776366621607772708937461982092385331426561 : Rat) / (1 * 2 ^ 372))
theorem q11EdgeS003G019082E0AtanH6_exact : hsum (-q11EdgeS003G019082E0AtanDown ^ 2) 6 0 = q11EdgeS003G019082E0AtanH6 := by
  have hBridge1 : q11EdgeS003G019082E0AtanDown = N3.frac (-254074431) (2147483648) := rfl
  have hInt2 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-254074431 : Int) * (-254074431 : Int) * (4611686018427387904 : Int) = (64553816487973761 : Int) * 2147483648 * 2147483648 := rfl
  have hBridge6 : (q11EdgeS003G019082E0AtanDown * q11EdgeS003G019082E0AtanDown) = N3.frac (64553816487973761) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082E0AtanDown ^ 2) = (q11EdgeS003G019082E0AtanDown * q11EdgeS003G019082E0AtanDown) := pow_two q11EdgeS003G019082E0AtanDown
  have hBridge8 : (q11EdgeS003G019082E0AtanDown ^ 2) = N3.frac (64553816487973761) (4611686018427387904) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082E0AtanDown ^ 2)) = N3.frac (-64553816487973761) (4611686018427387904) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (64553816487973761) (4611686018427387904))
  have hBridge10 : q11EdgeS003G019082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G019082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G019082E0AtanH5_exact : hsum (-q11EdgeS003G019082E0AtanDown ^ 2) 5 1 = q11EdgeS003G019082E0AtanH5 := by
  have hBridge1 : q11EdgeS003G019082E0AtanDown = N3.frac (-254074431) (2147483648) := rfl
  have hInt2 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-254074431 : Int) * (-254074431 : Int) * (4611686018427387904 : Int) = (64553816487973761 : Int) * 2147483648 * 2147483648 := rfl
  have hBridge6 : (q11EdgeS003G019082E0AtanDown * q11EdgeS003G019082E0AtanDown) = N3.frac (64553816487973761) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082E0AtanDown ^ 2) = (q11EdgeS003G019082E0AtanDown * q11EdgeS003G019082E0AtanDown) := pow_two q11EdgeS003G019082E0AtanDown
  have hBridge8 : (q11EdgeS003G019082E0AtanDown ^ 2) = N3.frac (64553816487973761) (4611686018427387904) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082E0AtanDown ^ 2)) = N3.frac (-64553816487973761) (4611686018427387904) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (64553816487973761) (4611686018427387904))
  have hBridge10 : q11EdgeS003G019082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-64553816487973761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4611686018427387904 * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G019082E0AtanDown ^ 2)) * q11EdgeS003G019082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G019082E0AtanDown ^ 2)) * q11EdgeS003G019082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G019082E0AtanDown ^ 2)) * q11EdgeS003G019082E0AtanH6)) = q11EdgeS003G019082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082E0AtanDown ^ 2) 5 0 q11EdgeS003G019082E0AtanH6 q11EdgeS003G019082E0AtanH5 q11EdgeS003G019082E0AtanH6_exact hBridge33
theorem q11EdgeS003G019082E0AtanH4_exact : hsum (-q11EdgeS003G019082E0AtanDown ^ 2) 4 2 = q11EdgeS003G019082E0AtanH4 := by
  have hBridge1 : q11EdgeS003G019082E0AtanDown = N3.frac (-254074431) (2147483648) := rfl
  have hInt2 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-254074431 : Int) * (-254074431 : Int) * (4611686018427387904 : Int) = (64553816487973761 : Int) * 2147483648 * 2147483648 := rfl
  have hBridge6 : (q11EdgeS003G019082E0AtanDown * q11EdgeS003G019082E0AtanDown) = N3.frac (64553816487973761) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082E0AtanDown ^ 2) = (q11EdgeS003G019082E0AtanDown * q11EdgeS003G019082E0AtanDown) := pow_two q11EdgeS003G019082E0AtanDown
  have hBridge8 : (q11EdgeS003G019082E0AtanDown ^ 2) = N3.frac (64553816487973761) (4611686018427387904) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082E0AtanDown ^ 2)) = N3.frac (-64553816487973761) (4611686018427387904) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (64553816487973761) (4611686018427387904))
  have hBridge10 : q11EdgeS003G019082E0AtanH4 = N3.frac (50147561854309503095) (456556915824311402496) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (50728546202701266944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-64553816487973761 : Int) * (1 : Int) * (50728546202701266944 : Int) = (-64553816487973761 : Int) * 4611686018427387904 * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G019082E0AtanDown ^ 2)) * q11EdgeS003G019082E0AtanH5) = N3.frac (-64553816487973761) (50728546202701266944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50728546202701266944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (456556915824311402496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 50728546202701266944 + (-64553816487973761 : Int) * 9) * (456556915824311402496 : Int) = (50147561854309503095 : Int) * 9 * 50728546202701266944 := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G019082E0AtanDown ^ 2)) * q11EdgeS003G019082E0AtanH5)) = N3.frac (50147561854309503095) (456556915824311402496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (456556915824311402496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (456556915824311402496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (50147561854309503095 : Int) * 456556915824311402496 = (50147561854309503095 : Int) * 456556915824311402496 := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G019082E0AtanDown ^ 2)) * q11EdgeS003G019082E0AtanH5)) = q11EdgeS003G019082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082E0AtanDown ^ 2) 4 1 q11EdgeS003G019082E0AtanH5 q11EdgeS003G019082E0AtanH4 q11EdgeS003G019082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d6c86631cabb4c3f : q11EdgeS003G019082E0AtanH3 = N3.frac (231426292198496653427723907095656419591) (((77 * 2 ^ 124 : Nat) : Int)) := by simp only [q11EdgeS003G019082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082E0AtanH3_exact : hsum (-q11EdgeS003G019082E0AtanDown ^ 2) 3 3 = q11EdgeS003G019082E0AtanH3 := by
  have hBridge1 : q11EdgeS003G019082E0AtanDown = N3.frac (-254074431) (2147483648) := rfl
  have hInt2 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-254074431 : Int) * (-254074431 : Int) * (4611686018427387904 : Int) = (64553816487973761 : Int) * 2147483648 * 2147483648 := rfl
  have hBridge6 : (q11EdgeS003G019082E0AtanDown * q11EdgeS003G019082E0AtanDown) = N3.frac (64553816487973761) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082E0AtanDown ^ 2) = (q11EdgeS003G019082E0AtanDown * q11EdgeS003G019082E0AtanDown) := pow_two q11EdgeS003G019082E0AtanDown
  have hBridge8 : (q11EdgeS003G019082E0AtanDown ^ 2) = N3.frac (64553816487973761) (4611686018427387904) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082E0AtanDown ^ 2)) = N3.frac (-64553816487973761) (4611686018427387904) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (64553816487973761) (4611686018427387904))
  have hBridge10 : q11EdgeS003G019082E0AtanH3 = N3.frac (231426292198496653427723907095656419591) (((77 * 2 ^ 124 : Nat) : Int)) := root158SharedFracBridge_d6c86631cabb4c3f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082E0AtanH4 = N3.frac (50147561854309503095) (456556915824311402496) := rfl
  have hInt20 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (456556915824311402496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-64553816487973761 : Int) * (50147561854309503095 : Int) * (((11 * 2 ^ 124 : Nat) : Int) : Int) = (-359690722806934314763733644812032255 : Int) * 4611686018427387904 * 456556915824311402496 := rfl
  have hBridge24 : ((-(q11EdgeS003G019082E0AtanDown ^ 2)) * q11EdgeS003G019082E0AtanH4) = N3.frac (-359690722806934314763733644812032255) (((11 * 2 ^ 124 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 124 : Nat) : Int) + (-359690722806934314763733644812032255 : Int) * 7) * (((77 * 2 ^ 124 : Nat) : Int) : Int) = (231426292198496653427723907095656419591 : Int) * 7 * ((11 * 2 ^ 124 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G019082E0AtanDown ^ 2)) * q11EdgeS003G019082E0AtanH4)) = N3.frac (231426292198496653427723907095656419591) (((77 * 2 ^ 124 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (231426292198496653427723907095656419591 : Int) * ((77 * 2 ^ 124 : Nat) : Int) = (231426292198496653427723907095656419591 : Int) * ((77 * 2 ^ 124 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G019082E0AtanDown ^ 2)) * q11EdgeS003G019082E0AtanH4)) = q11EdgeS003G019082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082E0AtanDown ^ 2) 3 2 q11EdgeS003G019082E0AtanH4 q11EdgeS003G019082E0AtanH3 q11EdgeS003G019082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d161271f1b939a8f : q11EdgeS003G019082E0AtanH2 = N3.frac (7477440773401730560788062005214253279250255098682719764573) (((385 * 2 ^ 186 : Nat) : Int)) := by simp only [q11EdgeS003G019082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082E0AtanH2_exact : hsum (-q11EdgeS003G019082E0AtanDown ^ 2) 2 4 = q11EdgeS003G019082E0AtanH2 := by
  have hBridge1 : q11EdgeS003G019082E0AtanDown = N3.frac (-254074431) (2147483648) := rfl
  have hInt2 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-254074431 : Int) * (-254074431 : Int) * (4611686018427387904 : Int) = (64553816487973761 : Int) * 2147483648 * 2147483648 := rfl
  have hBridge6 : (q11EdgeS003G019082E0AtanDown * q11EdgeS003G019082E0AtanDown) = N3.frac (64553816487973761) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082E0AtanDown ^ 2) = (q11EdgeS003G019082E0AtanDown * q11EdgeS003G019082E0AtanDown) := pow_two q11EdgeS003G019082E0AtanDown
  have hBridge8 : (q11EdgeS003G019082E0AtanDown ^ 2) = N3.frac (64553816487973761) (4611686018427387904) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082E0AtanDown ^ 2)) = N3.frac (-64553816487973761) (4611686018427387904) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (64553816487973761) (4611686018427387904))
  have hBridge10 : q11EdgeS003G019082E0AtanH2 = N3.frac (7477440773401730560788062005214253279250255098682719764573) (((385 * 2 ^ 186 : Nat) : Int)) := root158SharedFracBridge_d161271f1b939a8f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082E0AtanH3 = N3.frac (231426292198496653427723907095656419591) (((77 * 2 ^ 124 : Nat) : Int)) := root158SharedFracBridge_d6c86631cabb4c3f
  have hInt20 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (((77 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-64553816487973761 : Int) * (231426292198496653427723907095656419591 : Int) * (((77 * 2 ^ 186 : Nat) : Int) : Int) = (-14939450397073946640374428916494075524578259087614351751 : Int) * 4611686018427387904 * ((77 * 2 ^ 124 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082E0AtanDown ^ 2)) * q11EdgeS003G019082E0AtanH3) = N3.frac (-14939450397073946640374428916494075524578259087614351751) (((77 * 2 ^ 186 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 186 : Nat) : Int) + (-14939450397073946640374428916494075524578259087614351751 : Int) * 5) * (((385 * 2 ^ 186 : Nat) : Int) : Int) = (7477440773401730560788062005214253279250255098682719764573 : Int) * 5 * ((77 * 2 ^ 186 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G019082E0AtanDown ^ 2)) * q11EdgeS003G019082E0AtanH3)) = N3.frac (7477440773401730560788062005214253279250255098682719764573) (((385 * 2 ^ 186 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (7477440773401730560788062005214253279250255098682719764573 : Int) * ((385 * 2 ^ 186 : Nat) : Int) = (7477440773401730560788062005214253279250255098682719764573 : Int) * ((385 * 2 ^ 186 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G019082E0AtanDown ^ 2)) * q11EdgeS003G019082E0AtanH3)) = q11EdgeS003G019082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082E0AtanDown ^ 2) 2 3 q11EdgeS003G019082E0AtanH3 q11EdgeS003G019082E0AtanH2 q11EdgeS003G019082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_94e5db3855526cad : q11EdgeS003G019082E0AtanH1 = N3.frac (172692354686099955807066959887209303857901657768833735388139182190013441015401) (((1155 * 2 ^ 248 : Nat) : Int)) := by simp only [q11EdgeS003G019082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082E0AtanH1_exact : hsum (-q11EdgeS003G019082E0AtanDown ^ 2) 1 5 = q11EdgeS003G019082E0AtanH1 := by
  have hBridge1 : q11EdgeS003G019082E0AtanDown = N3.frac (-254074431) (2147483648) := rfl
  have hInt2 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-254074431 : Int) * (-254074431 : Int) * (4611686018427387904 : Int) = (64553816487973761 : Int) * 2147483648 * 2147483648 := rfl
  have hBridge6 : (q11EdgeS003G019082E0AtanDown * q11EdgeS003G019082E0AtanDown) = N3.frac (64553816487973761) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082E0AtanDown ^ 2) = (q11EdgeS003G019082E0AtanDown * q11EdgeS003G019082E0AtanDown) := pow_two q11EdgeS003G019082E0AtanDown
  have hBridge8 : (q11EdgeS003G019082E0AtanDown ^ 2) = N3.frac (64553816487973761) (4611686018427387904) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082E0AtanDown ^ 2)) = N3.frac (-64553816487973761) (4611686018427387904) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (64553816487973761) (4611686018427387904))
  have hBridge10 : q11EdgeS003G019082E0AtanH1 = N3.frac (172692354686099955807066959887209303857901657768833735388139182190013441015401) (((1155 * 2 ^ 248 : Nat) : Int)) := root158SharedFracBridge_94e5db3855526cad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082E0AtanH2 = N3.frac (7477440773401730560788062005214253279250255098682719764573) (((385 * 2 ^ 186 : Nat) : Int)) := root158SharedFracBridge_d161271f1b939a8f
  have hInt20 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (((385 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-64553816487973761 : Int) * (7477440773401730560788062005214253279250255098682719764573 : Int) * (((385 * 2 ^ 248 : Nat) : Int) : Int) = (-482697339485867905554280595337581687351718369075756374775441669795721369053 : Int) * 4611686018427387904 * ((385 * 2 ^ 186 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082E0AtanDown ^ 2)) * q11EdgeS003G019082E0AtanH2) = N3.frac (-482697339485867905554280595337581687351718369075756374775441669795721369053) (((385 * 2 ^ 248 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 248 : Nat) : Int) + (-482697339485867905554280595337581687351718369075756374775441669795721369053 : Int) * 3) * (((1155 * 2 ^ 248 : Nat) : Int) : Int) = (172692354686099955807066959887209303857901657768833735388139182190013441015401 : Int) * 3 * ((385 * 2 ^ 248 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G019082E0AtanDown ^ 2)) * q11EdgeS003G019082E0AtanH2)) = N3.frac (172692354686099955807066959887209303857901657768833735388139182190013441015401) (((1155 * 2 ^ 248 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (172692354686099955807066959887209303857901657768833735388139182190013441015401 : Int) * ((1155 * 2 ^ 248 : Nat) : Int) = (172692354686099955807066959887209303857901657768833735388139182190013441015401 : Int) * ((1155 * 2 ^ 248 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G019082E0AtanDown ^ 2)) * q11EdgeS003G019082E0AtanH2)) = q11EdgeS003G019082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082E0AtanDown ^ 2) 1 4 q11EdgeS003G019082E0AtanH2 q11EdgeS003G019082E0AtanH1 q11EdgeS003G019082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_12eb8121a8082a3a : q11EdgeS003G019082E0AtanH0 = N3.frac (799365079785680270611505460903397731229687988332379925784648246823300058207511154788058286549853) (((385 * 2 ^ 310 : Nat) : Int)) := by simp only [q11EdgeS003G019082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082E0AtanH0_exact : hsum (-q11EdgeS003G019082E0AtanDown ^ 2) 0 6 = q11EdgeS003G019082E0AtanH0 := by
  have hBridge1 : q11EdgeS003G019082E0AtanDown = N3.frac (-254074431) (2147483648) := rfl
  have hInt2 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-254074431 : Int) * (-254074431 : Int) * (4611686018427387904 : Int) = (64553816487973761 : Int) * 2147483648 * 2147483648 := rfl
  have hBridge6 : (q11EdgeS003G019082E0AtanDown * q11EdgeS003G019082E0AtanDown) = N3.frac (64553816487973761) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082E0AtanDown ^ 2) = (q11EdgeS003G019082E0AtanDown * q11EdgeS003G019082E0AtanDown) := pow_two q11EdgeS003G019082E0AtanDown
  have hBridge8 : (q11EdgeS003G019082E0AtanDown ^ 2) = N3.frac (64553816487973761) (4611686018427387904) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082E0AtanDown ^ 2)) = N3.frac (-64553816487973761) (4611686018427387904) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (64553816487973761) (4611686018427387904))
  have hBridge10 : q11EdgeS003G019082E0AtanH0 = N3.frac (799365079785680270611505460903397731229687988332379925784648246823300058207511154788058286549853) (((385 * 2 ^ 310 : Nat) : Int)) := root158SharedFracBridge_12eb8121a8082a3a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082E0AtanH1 = N3.frac (172692354686099955807066959887209303857901657768833735388139182190013441015401) (((1155 * 2 ^ 248 : Nat) : Int)) := root158SharedFracBridge_94e5db3855526cad
  have hInt20 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (((1155 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-64553816487973761 : Int) * (172692354686099955807066959887209303857901657768833735388139182190013441015401 : Int) * (((385 * 2 ^ 310 : Nat) : Int) : Int) = (-3715983524427524038966567295115514983242911186478781666143763930171225411186708257684294964387 : Int) * 4611686018427387904 * ((1155 * 2 ^ 248 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082E0AtanDown ^ 2)) * q11EdgeS003G019082E0AtanH1) = N3.frac (-3715983524427524038966567295115514983242911186478781666143763930171225411186708257684294964387) (((385 * 2 ^ 310 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 310 : Nat) : Int) + (-3715983524427524038966567295115514983242911186478781666143763930171225411186708257684294964387 : Int) * 1) * (((385 * 2 ^ 310 : Nat) : Int) : Int) = (799365079785680270611505460903397731229687988332379925784648246823300058207511154788058286549853 : Int) * 1 * ((385 * 2 ^ 310 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G019082E0AtanDown ^ 2)) * q11EdgeS003G019082E0AtanH1)) = N3.frac (799365079785680270611505460903397731229687988332379925784648246823300058207511154788058286549853) (((385 * 2 ^ 310 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (799365079785680270611505460903397731229687988332379925784648246823300058207511154788058286549853 : Int) * ((385 * 2 ^ 310 : Nat) : Int) = (799365079785680270611505460903397731229687988332379925784648246823300058207511154788058286549853 : Int) * ((385 * 2 ^ 310 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G019082E0AtanDown ^ 2)) * q11EdgeS003G019082E0AtanH1)) = q11EdgeS003G019082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082E0AtanDown ^ 2) 0 5 q11EdgeS003G019082E0AtanH1 q11EdgeS003G019082E0AtanH0 q11EdgeS003G019082E0AtanH1_exact hBridge33
theorem q11EdgeS003G019082E0AtanP0_exact : (q11EdgeS003G019082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G019082E0AtanP0 := by
  have hBridge1 : q11EdgeS003G019082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G019082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G019082E0AtanP1_exact : (q11EdgeS003G019082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G019082E0AtanP1 := by
  have hBridge1 : q11EdgeS003G019082E0AtanP1 = N3.frac (64553816487973761) (4611686018427387904) := rfl
  have hBridge2 : q11EdgeS003G019082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G019082E0AtanDown = N3.frac (-254074431) (2147483648) := rfl
  have hInt4 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-254074431 : Int) * (-254074431 : Int) * (4611686018427387904 : Int) = (64553816487973761 : Int) * 2147483648 * 2147483648 := rfl
  have hBridge8 : (q11EdgeS003G019082E0AtanDown * q11EdgeS003G019082E0AtanDown) = N3.frac (64553816487973761) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082E0AtanDown ^ 2) = (q11EdgeS003G019082E0AtanDown * q11EdgeS003G019082E0AtanDown) := pow_two q11EdgeS003G019082E0AtanDown
  have hBridge10 : (q11EdgeS003G019082E0AtanDown ^ 2) = N3.frac (64553816487973761) (4611686018427387904) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (64553816487973761 : Int) * (4611686018427387904 : Int) = (64553816487973761 : Int) * 1 * 4611686018427387904 := rfl
  have hBridge15 : (q11EdgeS003G019082E0AtanP0 * (q11EdgeS003G019082E0AtanDown ^ 2)) = N3.frac (64553816487973761) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64553816487973761 : Int) * 4611686018427387904 = (64553816487973761 : Int) * 4611686018427387904 := rfl
  have hBridge19 : (q11EdgeS003G019082E0AtanP0 * (q11EdgeS003G019082E0AtanDown ^ 2)) = q11EdgeS003G019082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082E0AtanDown ^ 2) 0 q11EdgeS003G019082E0AtanP0 q11EdgeS003G019082E0AtanP1 q11EdgeS003G019082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d4b7b052efab9603 : q11EdgeS003G019082E0AtanP2 = N3.frac (4167195223162992998962343424485121) (((1 * 2 ^ 124 : Nat) : Int)) := by simp only [q11EdgeS003G019082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082E0AtanP2_exact : (q11EdgeS003G019082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G019082E0AtanP2 := by
  have hBridge1 : q11EdgeS003G019082E0AtanP2 = N3.frac (4167195223162992998962343424485121) (((1 * 2 ^ 124 : Nat) : Int)) := root158SharedFracBridge_d4b7b052efab9603
  have hBridge2 : q11EdgeS003G019082E0AtanP1 = N3.frac (64553816487973761) (4611686018427387904) := rfl
  have hBridge3 : q11EdgeS003G019082E0AtanDown = N3.frac (-254074431) (2147483648) := rfl
  have hInt4 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-254074431 : Int) * (-254074431 : Int) * (4611686018427387904 : Int) = (64553816487973761 : Int) * 2147483648 * 2147483648 := rfl
  have hBridge8 : (q11EdgeS003G019082E0AtanDown * q11EdgeS003G019082E0AtanDown) = N3.frac (64553816487973761) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082E0AtanDown ^ 2) = (q11EdgeS003G019082E0AtanDown * q11EdgeS003G019082E0AtanDown) := pow_two q11EdgeS003G019082E0AtanDown
  have hBridge10 : (q11EdgeS003G019082E0AtanDown ^ 2) = N3.frac (64553816487973761) (4611686018427387904) := hBridge9.trans hBridge8
  have hInt11 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((1 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (64553816487973761 : Int) * (64553816487973761 : Int) * (((1 * 2 ^ 124 : Nat) : Int) : Int) = (4167195223162992998962343424485121 : Int) * 4611686018427387904 * 4611686018427387904 := rfl
  have hBridge15 : (q11EdgeS003G019082E0AtanP1 * (q11EdgeS003G019082E0AtanDown ^ 2)) = N3.frac (4167195223162992998962343424485121) (((1 * 2 ^ 124 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4167195223162992998962343424485121 : Int) * ((1 * 2 ^ 124 : Nat) : Int) = (4167195223162992998962343424485121 : Int) * ((1 * 2 ^ 124 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082E0AtanP1 * (q11EdgeS003G019082E0AtanDown ^ 2)) = q11EdgeS003G019082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082E0AtanDown ^ 2) 1 q11EdgeS003G019082E0AtanP1 q11EdgeS003G019082E0AtanP2 q11EdgeS003G019082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_92aa6f81ffc14168 : q11EdgeS003G019082E0AtanP3 = N3.frac (269008355705624713932383318073346213991359982910081) (((1 * 2 ^ 186 : Nat) : Int)) := by simp only [q11EdgeS003G019082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082E0AtanP3_exact : (q11EdgeS003G019082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G019082E0AtanP3 := by
  have hBridge1 : q11EdgeS003G019082E0AtanP3 = N3.frac (269008355705624713932383318073346213991359982910081) (((1 * 2 ^ 186 : Nat) : Int)) := root158SharedFracBridge_92aa6f81ffc14168
  have hBridge2 : q11EdgeS003G019082E0AtanP2 = N3.frac (4167195223162992998962343424485121) (((1 * 2 ^ 124 : Nat) : Int)) := root158SharedFracBridge_d4b7b052efab9603
  have hBridge3 : q11EdgeS003G019082E0AtanDown = N3.frac (-254074431) (2147483648) := rfl
  have hInt4 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-254074431 : Int) * (-254074431 : Int) * (4611686018427387904 : Int) = (64553816487973761 : Int) * 2147483648 * 2147483648 := rfl
  have hBridge8 : (q11EdgeS003G019082E0AtanDown * q11EdgeS003G019082E0AtanDown) = N3.frac (64553816487973761) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082E0AtanDown ^ 2) = (q11EdgeS003G019082E0AtanDown * q11EdgeS003G019082E0AtanDown) := pow_two q11EdgeS003G019082E0AtanDown
  have hBridge10 : (q11EdgeS003G019082E0AtanDown ^ 2) = N3.frac (64553816487973761) (4611686018427387904) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((1 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4167195223162992998962343424485121 : Int) * (64553816487973761 : Int) * (((1 * 2 ^ 186 : Nat) : Int) : Int) = (269008355705624713932383318073346213991359982910081 : Int) * ((1 * 2 ^ 124 : Nat) : Int) * 4611686018427387904 := rfl
  have hBridge15 : (q11EdgeS003G019082E0AtanP2 * (q11EdgeS003G019082E0AtanDown ^ 2)) = N3.frac (269008355705624713932383318073346213991359982910081) (((1 * 2 ^ 186 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (269008355705624713932383318073346213991359982910081 : Int) * ((1 * 2 ^ 186 : Nat) : Int) = (269008355705624713932383318073346213991359982910081 : Int) * ((1 * 2 ^ 186 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082E0AtanP2 * (q11EdgeS003G019082E0AtanDown ^ 2)) = q11EdgeS003G019082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082E0AtanDown ^ 2) 2 q11EdgeS003G019082E0AtanP2 q11EdgeS003G019082E0AtanP3 q11EdgeS003G019082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_29ccc7c324a18a05 : q11EdgeS003G019082E0AtanP4 = N3.frac (17365516027952467022343209668510453416204903823015265784623950384641) (((1 * 2 ^ 248 : Nat) : Int)) := by simp only [q11EdgeS003G019082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082E0AtanP4_exact : (q11EdgeS003G019082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G019082E0AtanP4 := by
  have hBridge1 : q11EdgeS003G019082E0AtanP4 = N3.frac (17365516027952467022343209668510453416204903823015265784623950384641) (((1 * 2 ^ 248 : Nat) : Int)) := root158SharedFracBridge_29ccc7c324a18a05
  have hBridge2 : q11EdgeS003G019082E0AtanP3 = N3.frac (269008355705624713932383318073346213991359982910081) (((1 * 2 ^ 186 : Nat) : Int)) := root158SharedFracBridge_92aa6f81ffc14168
  have hBridge3 : q11EdgeS003G019082E0AtanDown = N3.frac (-254074431) (2147483648) := rfl
  have hInt4 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-254074431 : Int) * (-254074431 : Int) * (4611686018427387904 : Int) = (64553816487973761 : Int) * 2147483648 * 2147483648 := rfl
  have hBridge8 : (q11EdgeS003G019082E0AtanDown * q11EdgeS003G019082E0AtanDown) = N3.frac (64553816487973761) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082E0AtanDown ^ 2) = (q11EdgeS003G019082E0AtanDown * q11EdgeS003G019082E0AtanDown) := pow_two q11EdgeS003G019082E0AtanDown
  have hBridge10 : (q11EdgeS003G019082E0AtanDown ^ 2) = N3.frac (64553816487973761) (4611686018427387904) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((1 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (269008355705624713932383318073346213991359982910081 : Int) * (64553816487973761 : Int) * (((1 * 2 ^ 248 : Nat) : Int) : Int) = (17365516027952467022343209668510453416204903823015265784623950384641 : Int) * ((1 * 2 ^ 186 : Nat) : Int) * 4611686018427387904 := rfl
  have hBridge15 : (q11EdgeS003G019082E0AtanP3 * (q11EdgeS003G019082E0AtanDown ^ 2)) = N3.frac (17365516027952467022343209668510453416204903823015265784623950384641) (((1 * 2 ^ 248 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17365516027952467022343209668510453416204903823015265784623950384641 : Int) * ((1 * 2 ^ 248 : Nat) : Int) = (17365516027952467022343209668510453416204903823015265784623950384641 : Int) * ((1 * 2 ^ 248 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082E0AtanP3 * (q11EdgeS003G019082E0AtanDown ^ 2)) = q11EdgeS003G019082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082E0AtanDown ^ 2) 3 q11EdgeS003G019082E0AtanP3 q11EdgeS003G019082E0AtanP4 q11EdgeS003G019082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fb685c42be3fce53 : q11EdgeS003G019082E0AtanP5 = N3.frac (1121010334887410580772157907911731858660872001009429297811747727660809379926665404801) (((1 * 2 ^ 310 : Nat) : Int)) := by simp only [q11EdgeS003G019082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082E0AtanP5_exact : (q11EdgeS003G019082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G019082E0AtanP5 := by
  have hBridge1 : q11EdgeS003G019082E0AtanP5 = N3.frac (1121010334887410580772157907911731858660872001009429297811747727660809379926665404801) (((1 * 2 ^ 310 : Nat) : Int)) := root158SharedFracBridge_fb685c42be3fce53
  have hBridge2 : q11EdgeS003G019082E0AtanP4 = N3.frac (17365516027952467022343209668510453416204903823015265784623950384641) (((1 * 2 ^ 248 : Nat) : Int)) := root158SharedFracBridge_29ccc7c324a18a05
  have hBridge3 : q11EdgeS003G019082E0AtanDown = N3.frac (-254074431) (2147483648) := rfl
  have hInt4 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-254074431 : Int) * (-254074431 : Int) * (4611686018427387904 : Int) = (64553816487973761 : Int) * 2147483648 * 2147483648 := rfl
  have hBridge8 : (q11EdgeS003G019082E0AtanDown * q11EdgeS003G019082E0AtanDown) = N3.frac (64553816487973761) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082E0AtanDown ^ 2) = (q11EdgeS003G019082E0AtanDown * q11EdgeS003G019082E0AtanDown) := pow_two q11EdgeS003G019082E0AtanDown
  have hBridge10 : (q11EdgeS003G019082E0AtanDown ^ 2) = N3.frac (64553816487973761) (4611686018427387904) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((1 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17365516027952467022343209668510453416204903823015265784623950384641 : Int) * (64553816487973761 : Int) * (((1 * 2 ^ 310 : Nat) : Int) : Int) = (1121010334887410580772157907911731858660872001009429297811747727660809379926665404801 : Int) * ((1 * 2 ^ 248 : Nat) : Int) * 4611686018427387904 := rfl
  have hBridge15 : (q11EdgeS003G019082E0AtanP4 * (q11EdgeS003G019082E0AtanDown ^ 2)) = N3.frac (1121010334887410580772157907911731858660872001009429297811747727660809379926665404801) (((1 * 2 ^ 310 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1121010334887410580772157907911731858660872001009429297811747727660809379926665404801 : Int) * ((1 * 2 ^ 310 : Nat) : Int) = (1121010334887410580772157907911731858660872001009429297811747727660809379926665404801 : Int) * ((1 * 2 ^ 310 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082E0AtanP4 * (q11EdgeS003G019082E0AtanDown ^ 2)) = q11EdgeS003G019082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082E0AtanDown ^ 2) 4 q11EdgeS003G019082E0AtanP4 q11EdgeS003G019082E0AtanP5 q11EdgeS003G019082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_64412fb77aab92ee : q11EdgeS003G019082E0AtanP6 = N3.frac (72365495439443912582498272160863061054911388646980647028115776366621607772708937461982092385331426561) (((1 * 2 ^ 372 : Nat) : Int)) := by simp only [q11EdgeS003G019082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082E0AtanP6_exact : (q11EdgeS003G019082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G019082E0AtanP6 := by
  have hBridge1 : q11EdgeS003G019082E0AtanP6 = N3.frac (72365495439443912582498272160863061054911388646980647028115776366621607772708937461982092385331426561) (((1 * 2 ^ 372 : Nat) : Int)) := root158SharedFracBridge_64412fb77aab92ee
  have hBridge2 : q11EdgeS003G019082E0AtanP5 = N3.frac (1121010334887410580772157907911731858660872001009429297811747727660809379926665404801) (((1 * 2 ^ 310 : Nat) : Int)) := root158SharedFracBridge_fb685c42be3fce53
  have hBridge3 : q11EdgeS003G019082E0AtanDown = N3.frac (-254074431) (2147483648) := rfl
  have hInt4 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-254074431 : Int) * (-254074431 : Int) * (4611686018427387904 : Int) = (64553816487973761 : Int) * 2147483648 * 2147483648 := rfl
  have hBridge8 : (q11EdgeS003G019082E0AtanDown * q11EdgeS003G019082E0AtanDown) = N3.frac (64553816487973761) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082E0AtanDown ^ 2) = (q11EdgeS003G019082E0AtanDown * q11EdgeS003G019082E0AtanDown) := pow_two q11EdgeS003G019082E0AtanDown
  have hBridge10 : (q11EdgeS003G019082E0AtanDown ^ 2) = N3.frac (64553816487973761) (4611686018427387904) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((1 * 2 ^ 372 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 372 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1121010334887410580772157907911731858660872001009429297811747727660809379926665404801 : Int) * (64553816487973761 : Int) * (((1 * 2 ^ 372 : Nat) : Int) : Int) = (72365495439443912582498272160863061054911388646980647028115776366621607772708937461982092385331426561 : Int) * ((1 * 2 ^ 310 : Nat) : Int) * 4611686018427387904 := rfl
  have hBridge15 : (q11EdgeS003G019082E0AtanP5 * (q11EdgeS003G019082E0AtanDown ^ 2)) = N3.frac (72365495439443912582498272160863061054911388646980647028115776366621607772708937461982092385331426561) (((1 * 2 ^ 372 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 372 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 372 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 372 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 372 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (72365495439443912582498272160863061054911388646980647028115776366621607772708937461982092385331426561 : Int) * ((1 * 2 ^ 372 : Nat) : Int) = (72365495439443912582498272160863061054911388646980647028115776366621607772708937461982092385331426561 : Int) * ((1 * 2 ^ 372 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082E0AtanP5 * (q11EdgeS003G019082E0AtanDown ^ 2)) = q11EdgeS003G019082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082E0AtanDown ^ 2) 5 q11EdgeS003G019082E0AtanP5 q11EdgeS003G019082E0AtanP6 q11EdgeS003G019082E0AtanP5_exact hBridge19
def q11EdgeS003G019082E0AtanSeries : QI := ⟨((-936625257549231539781350314305200726195172328183916006829037895855020859457513346859645868584981198508259500915637426153467 : Rat) / (385 * 2 ^ 403)), ((-936625257540908998549490480930587646605178792794678708383327645255050566742155379451669007311960227371977164347881654228997 : Rat) / (385 * 2 ^ 403))⟩
def q11EdgeS003G019082E0AtanShifted : QI := ⟨((96489982726091766100126706889719039828244957602568381321608138039825185146931199374397300555377254263909708159072522363134706049332102901 : Rat) / (36716461181640625 * 2 ^ 403)), ((96489982726885465483649359765965343053025421535442665263981531888606609626834881038317440881366473251870614373210688882882932552642509067 : Rat) / (36716461181640625 * 2 ^ 403))⟩
def q11EdgeS003G019082E0AtanPositive : QI := ⟨((1094941154354803959778552524668780281937210534773247768726549167219574593580019560767915145078922642573792422531844531367779037487251670773 : Rat) / (36716461181640625 * 2 ^ 403)), ((1094941154355597659165867620641429553786172856315760875497661485973138317301713265671993936125418468083101951873015371017954901934629107979 : Rat) / (36716461181640625 * 2 ^ 403))⟩
def q11EdgeS003G019082E0AtanValue : QI := ⟨((1587236117115 : Rat) / 1099511627776), ((793618058559 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_b431b412aa14de96 : q11EdgeS003G019082E0AtanSeries.lo = N3.frac (-936625257549231539781350314305200726195172328183916006829037895855020859457513346859645868584981198508259500915637426153467) (((385 * 2 ^ 403 : Nat) : Int)) := by simp only [q11EdgeS003G019082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_09da443fbdc558f5 : q11EdgeS003G019082E0AtanSeries.hi = N3.frac (-936625257540908998549490480930587646605178792794678708383327645255050566742155379451669007311960227371977164347881654228997) (((385 * 2 ^ 403 : Nat) : Int)) := by simp only [q11EdgeS003G019082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082E0AtanSeries_exact : atser q11EdgeS003G019082E0AtanRatio = q11EdgeS003G019082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G019082E0AtanRatio q11EdgeS003G019082E0AtanDown q11EdgeS003G019082E0AtanUp q11EdgeS003G019082E0AtanH0 q11EdgeS003G019082E0AtanP6 q11EdgeS003G019082E0AtanSeries
    q11EdgeS003G019082E0AtanDown_exact q11EdgeS003G019082E0AtanUp_exact q11EdgeS003G019082E0AtanH0_exact q11EdgeS003G019082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082E0AtanDown = N3.frac (-254074431) (2147483648) := rfl
  have hBridge5 : q11EdgeS003G019082E0AtanUp = N3.frac (-130086108671) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G019082E0AtanH0 = N3.frac (799365079785680270611505460903397731229687988332379925784648246823300058207511154788058286549853) (((385 * 2 ^ 310 : Nat) : Int)) := root158SharedFracBridge_12eb8121a8082a3a
  have hBridge7 : q11EdgeS003G019082E0AtanP6 = N3.frac (72365495439443912582498272160863061054911388646980647028115776366621607772708937461982092385331426561) (((1 * 2 ^ 372 : Nat) : Int)) := root158SharedFracBridge_64412fb77aab92ee
  have hInt8 : 0 < (2147483648 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2147483647 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-254074431 : Int) * 1 < (0 : Int) * 2147483648 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254074430 rfl
  have hBridge11 : q11EdgeS003G019082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 341 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 341 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-254074431 : Int) * (799365079785680270611505460903397731229687988332379925784648246823300058207511154788058286549853 : Int) * (((385 * 2 ^ 341 : Nat) : Int) : Int) = (-203098227807816316703544272032423524528873905943084068519556731846777519831340276578928834749988854108643 : Int) * 2147483648 * ((385 * 2 ^ 310 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G019082E0AtanDown * q11EdgeS003G019082E0AtanH0) = N3.frac (-203098227807816316703544272032423524528873905943084068519556731846777519831340276578928834749988854108643) (((385 * 2 ^ 341 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G019082E0AtanDown) = N3.frac (254074431) (2147483648) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-254074431) (2147483648))
  have hInt18 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 372 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 372 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (254074431 : Int) * (72365495439443912582498272160863061054911388646980647028115776366621607772708937461982092385331426561 : Int) * (((1 * 2 ^ 403 : Nat) : Int) : Int) = (18386222077809807045811989057754422706444870825901467761680356882472632387156200614267684254992514949904361791 : Int) * 2147483648 * ((1 * 2 ^ 372 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G019082E0AtanDown) * q11EdgeS003G019082E0AtanP6) = N3.frac (18386222077809807045811989057754422706444870825901467761680356882472632387156200614267684254992514949904361791) (((1 * 2 ^ 403 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (18386222077809807045811989057754422706444870825901467761680356882472632387156200614267684254992514949904361791 : Int) * 1 * (((1 * 2 ^ 403 : Nat) : Int) : Int) = (1414324775216139003523999158288801746649605448146266750898488990959433260550476970328283404230193457684950907 : Int) * ((1 * 2 ^ 403 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G019082E0AtanDown) * q11EdgeS003G019082E0AtanP6) / (13 : Rat)) = N3.frac (1414324775216139003523999158288801746649605448146266750898488990959433260550476970328283404230193457684950907) (((1 * 2 ^ 403 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 341 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 341 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((1 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((385 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt33 : ((-203098227807816316703544272032423524528873905943084068519556731846777519831340276578928834749988854108643 : Int) * ((1 * 2 ^ 403 : Nat) : Int) - (1414324775216139003523999158288801746649605448146266750898488990959433260550476970328283404230193457684950907 : Int) * ((385 * 2 ^ 341 : Nat) : Int)) * (((385 * 2 ^ 403 : Nat) : Int) : Int) = (-936625257549231539781350314305200726195172328183916006829037895855020859457513346859645868584981198508259500915637426153467 : Int) * ((385 * 2 ^ 341 : Nat) : Int) * ((1 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G019082E0AtanDown * q11EdgeS003G019082E0AtanH0) - (((-q11EdgeS003G019082E0AtanDown) * q11EdgeS003G019082E0AtanP6) / (13 : Rat))) = N3.frac (-936625257549231539781350314305200726195172328183916006829037895855020859457513346859645868584981198508259500915637426153467) (((385 * 2 ^ 403 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 341 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 341 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((1 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((385 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt38 : ((-203098227807816316703544272032423524528873905943084068519556731846777519831340276578928834749988854108643 : Int) * ((1 * 2 ^ 403 : Nat) : Int) + (1414324775216139003523999158288801746649605448146266750898488990959433260550476970328283404230193457684950907 : Int) * ((385 * 2 ^ 341 : Nat) : Int)) * (((385 * 2 ^ 403 : Nat) : Int) : Int) = (-936625257548142509704433887272487246843289950838995810633965270456829022934474583249022001317828420287002251953220013955077 : Int) * ((385 * 2 ^ 341 : Nat) : Int) * ((1 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G019082E0AtanDown * q11EdgeS003G019082E0AtanH0) + (((-q11EdgeS003G019082E0AtanDown) * q11EdgeS003G019082E0AtanP6) / (13 : Rat))) = N3.frac (-936625257548142509704433887272487246843289950838995810633965270456829022934474583249022001317828420287002251953220013955077) (((385 * 2 ^ 403 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-130086108671 : Int) * 2147483648 - (-254074431 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 2147483648 := rfl
  have hBridge44 : (q11EdgeS003G019082E0AtanUp - q11EdgeS003G019082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((385 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((385 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt48 : ((-936625257548142509704433887272487246843289950838995810633965270456829022934474583249022001317828420287002251953220013955077 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 403 : Nat) : Int)) * (((385 * 2 ^ 403 : Nat) : Int) : Int) = (-936625257540908998549490480930587646605178792794678708383327645255050566742155379451669007311960227371977164347881654228997 : Int) * ((385 * 2 ^ 403 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G019082E0AtanDown * q11EdgeS003G019082E0AtanH0) + (((-q11EdgeS003G019082E0AtanDown) * q11EdgeS003G019082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G019082E0AtanUp - q11EdgeS003G019082E0AtanDown)) = N3.frac (-936625257540908998549490480930587646605178792794678708383327645255050566742155379451669007311960227371977164347881654228997) (((385 * 2 ^ 403 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G019082E0AtanSeries.lo = N3.frac (-936625257549231539781350314305200726195172328183916006829037895855020859457513346859645868584981198508259500915637426153467) (((385 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_b431b412aa14de96
  have hBridge53 : q11EdgeS003G019082E0AtanSeries.hi = N3.frac (-936625257540908998549490480930587646605178792794678708383327645255050566742155379451669007311960227371977164347881654228997) (((385 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_09da443fbdc558f5
  have hInt54 : (((385 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (((385 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt56 : (-936625257549231539781350314305200726195172328183916006829037895855020859457513346859645868584981198508259500915637426153467 : Int) * ((385 * 2 ^ 403 : Nat) : Int) = (-936625257549231539781350314305200726195172328183916006829037895855020859457513346859645868584981198508259500915637426153467 : Int) * ((385 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G019082E0AtanDown * q11EdgeS003G019082E0AtanH0) - (((-q11EdgeS003G019082E0AtanDown) * q11EdgeS003G019082E0AtanP6) / (13 : Rat))) = q11EdgeS003G019082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((385 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (((385 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt60 : (-936625257540908998549490480930587646605178792794678708383327645255050566742155379451669007311960227371977164347881654228997 : Int) * ((385 * 2 ^ 403 : Nat) : Int) = (-936625257540908998549490480930587646605178792794678708383327645255050566742155379451669007311960227371977164347881654228997 : Int) * ((385 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G019082E0AtanDown * q11EdgeS003G019082E0AtanH0) + (((-q11EdgeS003G019082E0AtanDown) * q11EdgeS003G019082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G019082E0AtanUp - q11EdgeS003G019082E0AtanDown)) = q11EdgeS003G019082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_deecc67940a4c2a1 : q11EdgeS003G019082E0AtanShifted.lo = N3.frac (96489982726091766100126706889719039828244957602568381321608138039825185146931199374397300555377254263909708159072522363134706049332102901) (((36716461181640625 * 2 ^ 403 : Nat) : Int)) := by simp only [q11EdgeS003G019082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b0961bdc85e674ae : q11EdgeS003G019082E0AtanShifted.hi = N3.frac (96489982726885465483649359765965343053025421535442665263981531888606609626834881038317440881366473251870614373210688882882932552642509067) (((36716461181640625 * 2 ^ 403 : Nat) : Int)) := by simp only [q11EdgeS003G019082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082E0AtanShifted_exact : atanS q11EdgeS003G019082E0AtanReduced = q11EdgeS003G019082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G019082E0AtanReduced q11EdgeS003G019082E0AtanRatio q11EdgeS003G019082E0AtanIndex q11EdgeS003G019082E0AtanSeries q11EdgeS003G019082E0AtanShifted
    q11EdgeS003G019082E0AtanIndex_exact q11EdgeS003G019082E0AtanRatio_exact q11EdgeS003G019082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G019082E0AtanSeries.lo = N3.frac (-936625257549231539781350314305200726195172328183916006829037895855020859457513346859645868584981198508259500915637426153467) (((385 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_b431b412aa14de96
  have hBridge9 : q11EdgeS003G019082E0AtanSeries.hi = N3.frac (-936625257540908998549490480930587646605178792794678708383327645255050566742155379451669007311960227371977164347881654228997) (((385 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_09da443fbdc558f5
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((385 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt12 : (((36716461181640625 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : ((244978663126864154172 : Int) * ((385 * 2 ^ 403 : Nat) : Int) + (-936625257549231539781350314305200726195172328183916006829037895855020859457513346859645868584981198508259500915637426153467 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 403 : Nat) : Int) : Int) = (96489982726091766100126706889719039828244957602568381321608138039825185146931199374397300555377254263909708159072522363134706049332102901 : Int) * 1000000000000000000000 * ((385 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G019082E0AtanSeries.lo) = N3.frac (96489982726091766100126706889719039828244957602568381321608138039825185146931199374397300555377254263909708159072522363134706049332102901) (((36716461181640625 * 2 ^ 403 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((385 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt17 : (((36716461181640625 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : ((244978663126864154174 : Int) * ((385 * 2 ^ 403 : Nat) : Int) + (-936625257540908998549490480930587646605178792794678708383327645255050566742155379451669007311960227371977164347881654228997 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 403 : Nat) : Int) : Int) = (96489982726885465483649359765965343053025421535442665263981531888606609626834881038317440881366473251870614373210688882882932552642509067 : Int) * 1000000000000000000000 * ((385 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G019082E0AtanSeries.hi) = N3.frac (96489982726885465483649359765965343053025421535442665263981531888606609626834881038317440881366473251870614373210688882882932552642509067) (((36716461181640625 * 2 ^ 403 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G019082E0AtanShifted.lo = N3.frac (96489982726091766100126706889719039828244957602568381321608138039825185146931199374397300555377254263909708159072522363134706049332102901) (((36716461181640625 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_deecc67940a4c2a1
  have hBridge21 : q11EdgeS003G019082E0AtanShifted.hi = N3.frac (96489982726885465483649359765965343053025421535442665263981531888606609626834881038317440881366473251870614373210688882882932552642509067) (((36716461181640625 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_b0961bdc85e674ae
  have hInt22 : (((36716461181640625 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt23 : (((36716461181640625 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt24 : (96489982726091766100126706889719039828244957602568381321608138039825185146931199374397300555377254263909708159072522363134706049332102901 : Int) * ((36716461181640625 * 2 ^ 403 : Nat) : Int) = (96489982726091766100126706889719039828244957602568381321608138039825185146931199374397300555377254263909708159072522363134706049332102901 : Int) * ((36716461181640625 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G019082E0AtanSeries.lo) = q11EdgeS003G019082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((36716461181640625 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt27 : (((36716461181640625 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt28 : (96489982726885465483649359765965343053025421535442665263981531888606609626834881038317440881366473251870614373210688882882932552642509067 : Int) * ((36716461181640625 * 2 ^ 403 : Nat) : Int) = (96489982726885465483649359765965343053025421535442665263981531888606609626834881038317440881366473251870614373210688882882932552642509067 : Int) * ((36716461181640625 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G019082E0AtanSeries.hi) = q11EdgeS003G019082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G019082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6082e4889ede91e5 : q11EdgeS003G019082E0AtanPositive.lo = N3.frac (1094941154354803959778552524668780281937210534773247768726549167219574593580019560767915145078922642573792422531844531367779037487251670773) (((36716461181640625 * 2 ^ 403 : Nat) : Int)) := by simp only [q11EdgeS003G019082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1c5b3c37d4e7a5ec : q11EdgeS003G019082E0AtanPositive.hi = N3.frac (1094941154355597659165867620641429553786172856315760875497661485973138317301713265671993936125418468083101951873015371017954901934629107979) (((36716461181640625 * 2 ^ 403 : Nat) : Int)) := by simp only [q11EdgeS003G019082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082E0AtanPositive_exact : atanP q11EdgeS003G019082E0AtanMagnitude = q11EdgeS003G019082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G019082E0AtanMagnitude q11EdgeS003G019082E0AtanReduced q11EdgeS003G019082E0AtanShifted q11EdgeS003G019082E0AtanPositive
    q11EdgeS003G019082E0AtanReduced_exact q11EdgeS003G019082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082E0AtanMagnitude = N3.frac (3004615951934666144681) (384303008175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (384303008175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384303008174999999999 rfl
  have hInt7 : (1 : Int) * 384303008175000000000 < (3004615951934666144681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2620312943759666144680 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G019082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G019082E0AtanShifted.lo = N3.frac (96489982726091766100126706889719039828244957602568381321608138039825185146931199374397300555377254263909708159072522363134706049332102901) (((36716461181640625 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_deecc67940a4c2a1
  have hBridge24 : q11EdgeS003G019082E0AtanShifted.hi = N3.frac (96489982726885465483649359765965343053025421535442665263981531888606609626834881038317440881366473251870614373210688882882932552642509067) (((36716461181640625 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_b0961bdc85e674ae
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((36716461181640625 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt32 : (((36716461181640625 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt33 : ((157079632679489661923 : Int) * ((36716461181640625 * 2 ^ 403 : Nat) : Int) - (96489982726885465483649359765965343053025421535442665263981531888606609626834881038317440881366473251870614373210688882882932552642509067 : Int) * 100000000000000000000) * (((36716461181640625 * 2 ^ 403 : Nat) : Int) : Int) = (1094941154354803959778552524668780281937210534773247768726549167219574593580019560767915145078922642573792422531844531367779037487251670773 : Int) * 100000000000000000000 * ((36716461181640625 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G019082E0AtanShifted.hi) = N3.frac (1094941154354803959778552524668780281937210534773247768726549167219574593580019560767915145078922642573792422531844531367779037487251670773) (((36716461181640625 * 2 ^ 403 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((36716461181640625 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt42 : (((36716461181640625 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt43 : ((314159265358979323847 : Int) * ((36716461181640625 * 2 ^ 403 : Nat) : Int) - (96489982726091766100126706889719039828244957602568381321608138039825185146931199374397300555377254263909708159072522363134706049332102901 : Int) * 200000000000000000000) * (((36716461181640625 * 2 ^ 403 : Nat) : Int) : Int) = (1094941154355597659165867620641429553786172856315760875497661485973138317301713265671993936125418468083101951873015371017954901934629107979 : Int) * 200000000000000000000 * ((36716461181640625 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G019082E0AtanShifted.lo) = N3.frac (1094941154355597659165867620641429553786172856315760875497661485973138317301713265671993936125418468083101951873015371017954901934629107979) (((36716461181640625 * 2 ^ 403 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G019082E0AtanPositive.lo = N3.frac (1094941154354803959778552524668780281937210534773247768726549167219574593580019560767915145078922642573792422531844531367779037487251670773) (((36716461181640625 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_6082e4889ede91e5
  have hBridge46 : q11EdgeS003G019082E0AtanPositive.hi = N3.frac (1094941154355597659165867620641429553786172856315760875497661485973138317301713265671993936125418468083101951873015371017954901934629107979) (((36716461181640625 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_1c5b3c37d4e7a5ec
  have hInt47 : (((36716461181640625 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt48 : (((36716461181640625 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt49 : (1094941154354803959778552524668780281937210534773247768726549167219574593580019560767915145078922642573792422531844531367779037487251670773 : Int) * ((36716461181640625 * 2 ^ 403 : Nat) : Int) = (1094941154354803959778552524668780281937210534773247768726549167219574593580019560767915145078922642573792422531844531367779037487251670773 : Int) * ((36716461181640625 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G019082E0AtanShifted.hi) = q11EdgeS003G019082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((36716461181640625 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt52 : (((36716461181640625 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt53 : (1094941154355597659165867620641429553786172856315760875497661485973138317301713265671993936125418468083101951873015371017954901934629107979 : Int) * ((36716461181640625 * 2 ^ 403 : Nat) : Int) = (1094941154355597659165867620641429553786172856315760875497661485973138317301713265671993936125418468083101951873015371017954901934629107979 : Int) * ((36716461181640625 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G019082E0AtanShifted.lo) = q11EdgeS003G019082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G019082E0AtanValue_exact : atanI q11EdgeS003G019082E0AtanArgument = q11EdgeS003G019082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G019082E0AtanArgument q11EdgeS003G019082E0AtanMagnitude q11EdgeS003G019082E0AtanPositive q11EdgeS003G019082E0AtanValue
    q11EdgeS003G019082E0AtanMagnitude_exact q11EdgeS003G019082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082E0AtanArgument = N3.frac (3004615951934666144681) (384303008175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (384303008175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384303008174999999999 rfl
  have hInt7 : (0 : Int) * 384303008175000000000 ≤ (3004615951934666144681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3004615951934666144681 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G019082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G019082E0AtanPositive.lo = N3.frac (1094941154354803959778552524668780281937210534773247768726549167219574593580019560767915145078922642573792422531844531367779037487251670773) (((36716461181640625 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_6082e4889ede91e5
  have hBridge10 : q11EdgeS003G019082E0AtanPositive.hi = N3.frac (1094941154355597659165867620641429553786172856315760875497661485973138317301713265671993936125418468083101951873015371017954901934629107979) (((36716461181640625 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_1c5b3c37d4e7a5ec
  have hInt11 : 0 < ((36716461181640625 * 2 ^ 403) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt12 : (1587236117115 : Int) * ((36716461181640625 * 2 ^ 403 : Nat) : Int) ≤ (1094941154354803959778552524668780281937210534773247768726549167219574593580019560767915145078922642573792422531844531367779037487251670773 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 735864380369645701496894191876206128103556666527055505886100158540298439745744639003532468902742731123580036794571305498609380196874190848 rfl
  have hInt13 : (1094941154354803959778552524668780281937210534773247768726549167219574593580019560767915145078922642573792422531844531367779037487251670773 : Int) * 1099511627776 < ((1587236117115 : Int)+1) * ((36716461181640625 * 2 ^ 403 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 22624238910948023339477330051558437644228314429404342471904489491431704355576665266192156503791894961947552018834902501390619803125809151 rfl
  have hBridge14 : (rdn q11EdgeS003G019082E0AtanPositive.lo) = N3.frac (1587236117115) 1099511627776 := root129_rdn_cert (1587236117115 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((36716461181640625 * 2 ^ 403) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt16 : ((1587236117118 : Int)-1) * ((36716461181640625 * 2 ^ 403 : Nat) : Int) < (1094941154355597659165867620641429553786172856315760875497661485973138317301713265671993936125418468083101951873015371017954901934629107979 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 91568847120093310929414013814372372308483916334728856026712132660228434318967515754882824619458326691707616637306012702502056821159624703 rfl
  have hInt17 : (1094941154355597659165867620641429553786172856315760875497661485973138317301713265671993936125418468083101951873015371017954901934629107979 : Int) * 1099511627776 ≤ (1587236117118 : Int) * ((36716461181640625 * 2 ^ 403 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 666919772160500413906957508113392193439301064621730992331292515371501709782353788514841800787076299393819972176100195297497943178840375296 rfl
  have hBridge18 : (rup q11EdgeS003G019082E0AtanPositive.hi) = N3.frac (1587236117118) 1099511627776 := root129_rup_cert (1587236117118 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G019082E0AtanValue.lo = N3.frac (1587236117115) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G019082E0AtanValue.hi = N3.frac (793618058559) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1587236117115 : Int) * 1099511627776 = (1587236117115 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G019082E0AtanPositive.lo) = q11EdgeS003G019082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1587236117118 : Int) * 549755813888 = (793618058559 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G019082E0AtanPositive.hi) = q11EdgeS003G019082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G019082E0 : EV := ⟨⟨((134727906625 : Rat) / 1099511627776), ((134727907193 : Rat) / 1099511627776)⟩, ⟨((1907116216013 : Rat) / 2199023255552), ((476779054123 : Rat) / 549755813888)⟩, ⟨((1587236117115 : Rat) / 1099511627776), ((793618058559 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G019082E0AtU_exact : edge q11EdgeS003G019082E0U q11EdgeS003G019082Y = q11EdgeS003G019082E0 := by
  refine q11Edge082_exact q11EdgeS003G019082E0U q11EdgeS003G019082Y q11EdgeS003G019082E0LogArgument q11EdgeS003G019082E0AtanArgument q11EdgeS003G019082E0LogValue q11EdgeS003G019082E0AtanValue q11EdgeS003G019082E0
    q11EdgeS003G019082E0LogArgument_exact q11EdgeS003G019082E0AtanArgument_exact q11EdgeS003G019082E0LogValue_exact q11EdgeS003G019082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082E0U = N3.frac (3004615951934666144681) (1272530280062142845000) := rfl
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
  have hInt18 : (0 : Int) * 1272530280062142845000 ≤ (3004615951934666144681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3004615951934666144681 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G019082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (254506056012428569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254506056012428568 rfl
  have hInt22 : (0 : Int) * 254506056012428569 ≤ (76860601635000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76860601635000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G019082E0LogValue.lo = N3.frac (1907116216013) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G019082E0LogValue.hi = N3.frac (476779054123) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1907116216013 : Int) * (2199023255552 : Int) = (1907116216013 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082E0LogValue.lo) = N3.frac (1907116216013) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (476779054123 : Int) * (549755813888 : Int) = (476779054123 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082E0LogValue.hi) = N3.frac (476779054123) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G019082E0AtanValue.lo = N3.frac (1587236117115) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G019082E0AtanValue.hi = N3.frac (793618058559) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1907116216013 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-291907039539 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082E0LogValue.lo) - (1 : Rat)) = N3.frac (-291907039539) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2798323679250751675881163325440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3004615951934666144681 : Int) * (-291907039539 : Int) * (2798323679250751675881163325440000 : Int) = (-877068547480902713840161361542059 : Int) * 1272530280062142845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082E0LogValue.lo) - (1 : Rat))) = N3.frac (-877068547480902713840161361542059) (2798323679250751675881163325440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4372380748829299493564317696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (76860601635000000 : Int) * (1587236117115 : Int) * (4372380748829299493564317696 : Int) = (1906186295285315945047265625 : Int) * 254506056012428569 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G019082Y * q11EdgeS003G019082E0AtanValue.lo) = N3.frac (1906186295285315945047265625) (4372380748829299493564317696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2798323679250751675881163325440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4372380748829299493564317696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2798323679250751675881163325440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-877068547480902713840161361542059 : Int) * 4372380748829299493564317696 + (1906186295285315945047265625 : Int) * 2798323679250751675881163325440000) * (2798323679250751675881163325440000 : Int) = (342890681501699490990088638457941 : Int) * 2798323679250751675881163325440000 * 4372380748829299493564317696 := rfl
  have hBridge57 : ((q11EdgeS003G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082E0AtanValue.lo)) = N3.frac (342890681501699490990088638457941) (2798323679250751675881163325440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((476779054123 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-72976759765 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082E0LogValue.hi) - (1 : Rat)) = N3.frac (-72976759765) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (139916183962537583794058166272000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3004615951934666144681 : Int) * (-72976759765 : Int) * (139916183962537583794058166272000 : Int) = (-43853427302084583643172813911993 : Int) * 1272530280062142845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082E0LogValue.hi) - (1 : Rat))) = N3.frac (-43853427302084583643172813911993) (139916183962537583794058166272000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2186190374414649746782158848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (76860601635000000 : Int) * (793618058559 : Int) * (2186190374414649746782158848 : Int) = (953093147644459392874453125 : Int) * 254506056012428569 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G019082Y * q11EdgeS003G019082E0AtanValue.hi) = N3.frac (953093147644459392874453125) (2186190374414649746782158848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (139916183962537583794058166272000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2186190374414649746782158848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (139916183962537583794058166272000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-43853427302084583643172813911993 : Int) * 2186190374414649746782158848 + (953093147644459392874453125 : Int) * 139916183962537583794058166272000) * (139916183962537583794058166272000 : Int) = (17144534147160817500792186088007 : Int) * 139916183962537583794058166272000 * 2186190374414649746782158848 := rfl
  have hBridge77 : ((q11EdgeS003G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082E0AtanValue.hi)) = N3.frac (17144534147160817500792186088007) (139916183962537583794058166272000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2798323679250751675881163325440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (134727906625 : Int) * 2798323679250751675881163325440000 ≤ (342890681501699490990088638457941 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2533857699723367647159456383369216 rfl
  have hInt80 : (342890681501699490990088638457941 : Int) * 1099511627776 < ((134727906625 : Int)+1) * 2798323679250751675881163325440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 264465979527384028721706942070783 rfl
  have hBridge81 : (rdn ((q11EdgeS003G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082E0AtanValue.lo))) = N3.frac (134727906625) 1099511627776 := root129_rdn_cert (134727906625 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (139916183962537583794058166272000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((134727907193 : Int)-1) * 139916183962537583794058166272000 < (17144534147160817500792186088007 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42443984925092828582357533458431 rfl
  have hInt84 : (17144534147160817500792186088007 : Int) * 1099511627776 ≤ (134727907193 : Int) * 139916183962537583794058166272000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97472199037444755211700632813568 rfl
  have hBridge85 : (rup ((q11EdgeS003G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082E0AtanValue.hi))) = N3.frac (134727907193) 1099511627776 := root129_rup_cert (134727907193 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G019082E0.g.lo = N3.frac (134727906625) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (134727906625 : Int) * 1099511627776 = (134727906625 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082E0AtanValue.lo))) = q11EdgeS003G019082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G019082E0.g.hi = N3.frac (134727907193) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (134727907193 : Int) * 1099511627776 = (134727907193 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G019082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082E0AtanValue.hi))) = q11EdgeS003G019082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G019082E0.l.lo = N3.frac (1907116216013) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1907116216013 : Int) * 2199023255552 = (1907116216013 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082E0LogValue.lo) = q11EdgeS003G019082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G019082E0.l.hi = N3.frac (476779054123) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (476779054123 : Int) * 549755813888 = (476779054123 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082E0LogValue.hi) = q11EdgeS003G019082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G019082E0.a.lo = N3.frac (1587236117115) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1587236117115 : Int) * 1099511627776 = (1587236117115 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G019082E0AtanValue.lo = q11EdgeS003G019082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G019082E0.a.hi = N3.frac (793618058559) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (793618058559 : Int) * 549755813888 = (793618058559 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G019082E0AtanValue.hi = q11EdgeS003G019082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G019082E0_exact : edge (q11EdgeS003G019082X) q11EdgeS003G019082Y = q11EdgeS003G019082E0 := by
  rw [q11EdgeS003G019082E0U_exact]
  exact q11EdgeS003G019082E0AtU_exact

end Li2Lean.P0.Q11Data
end
