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
def q11EdgeS003G019082P00U : Rat := ((2686483381919130433431 : Rat) / 1272530280062142845000)
def q11EdgeS003G019082P00LogArgument : Rat := ((7364881763420002547442842374081057922431761 : Rat) / 1619333313675035703899554933184694025000000)
def q11EdgeS003G019082P00AtanArgument : Rat := ((895494460639710144477 : Rat) / 128101002725000000000)
theorem q11EdgeS003G019082P00U_exact : q11EdgeS003G019082X - pinnedEdge 0 = q11EdgeS003G019082P00U := by
  have hBridge1 : q11EdgeS003G019082X = N3.frac (3004615951934666144681) (1272530280062142845000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3004615951934666144681 : Int) * 32 - (8 : Int) * 1272530280062142845000) * (1272530280062142845000 : Int) = (2686483381919130433431 : Int) * 1272530280062142845000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G019082X - pinnedEdge 0) = N3.frac (2686483381919130433431) (1272530280062142845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G019082P00U = N3.frac (2686483381919130433431) (1272530280062142845000) := rfl
  have hInt9 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2686483381919130433431 : Int) * 1272530280062142845000 = (2686483381919130433431 : Int) * 1272530280062142845000 := rfl
  have hBridge12 : (q11EdgeS003G019082X - pinnedEdge 0) = q11EdgeS003G019082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G019082P00LogArgument_exact : q11EdgeS003G019082P00U ^ 2 + q11EdgeS003G019082Y ^ 2 = q11EdgeS003G019082P00LogArgument := by
  have hBridge1 : q11EdgeS003G019082P00U = N3.frac (2686483381919130433431) (1272530280062142845000) := rfl
  have hInt2 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2686483381919130433431 : Int) * (2686483381919130433431 : Int) * (1619333313675035703899554933184694025000000 : Int) = (7217192961327648430612217374081057922431761 : Int) * 1272530280062142845000 * 1272530280062142845000 := rfl
  have hBridge6 : (q11EdgeS003G019082P00U * q11EdgeS003G019082P00U) = N3.frac (7217192961327648430612217374081057922431761) (1619333313675035703899554933184694025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P00U ^ 2) = (q11EdgeS003G019082P00U * q11EdgeS003G019082P00U) := pow_two q11EdgeS003G019082P00U
  have hBridge8 : (q11EdgeS003G019082P00U ^ 2) = N3.frac (7217192961327648430612217374081057922431761) (1619333313675035703899554933184694025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((7217192961327648430612217374081057922431761 : Int) * 64773332547001428155982197327387761 + (5907552083694164673225000000000000 : Int) * 1619333313675035703899554933184694025000000) * (1619333313675035703899554933184694025000000 : Int) = (7364881763420002547442842374081057922431761 : Int) * 1619333313675035703899554933184694025000000 * 64773332547001428155982197327387761 := rfl
  have hBridge21 : ((q11EdgeS003G019082P00U ^ 2) + (q11EdgeS003G019082Y ^ 2)) = N3.frac (7364881763420002547442842374081057922431761) (1619333313675035703899554933184694025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G019082P00LogArgument = N3.frac (7364881763420002547442842374081057922431761) (1619333313675035703899554933184694025000000) := rfl
  have hInt23 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7364881763420002547442842374081057922431761 : Int) * 1619333313675035703899554933184694025000000 = (7364881763420002547442842374081057922431761 : Int) * 1619333313675035703899554933184694025000000 := rfl
  have hBridge26 : ((q11EdgeS003G019082P00U ^ 2) + (q11EdgeS003G019082Y ^ 2)) = q11EdgeS003G019082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G019082P00AtanArgument_exact : q11EdgeS003G019082P00U / q11EdgeS003G019082Y = q11EdgeS003G019082P00AtanArgument := by
  have hBridge1 : q11EdgeS003G019082P00U = N3.frac (2686483381919130433431) (1272530280062142845000) := rfl
  have hBridge2 : q11EdgeS003G019082Y = N3.frac (76860601635000000) (254506056012428569) := rfl
  have hInt3 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (128101002725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (76860601635000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2686483381919130433431 : Int) * 254506056012428569 * (128101002725000000000 : Int) = (895494460639710144477 : Int) * 1272530280062142845000 * (76860601635000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G019082P00U / q11EdgeS003G019082Y) = N3.frac (895494460639710144477) (128101002725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G019082P00AtanArgument = N3.frac (895494460639710144477) (128101002725000000000) := rfl
  have hInt10 : (128101002725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (128101002725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (895494460639710144477 : Int) * 128101002725000000000 = (895494460639710144477 : Int) * 128101002725000000000 := rfl
  have hBridge13 : (q11EdgeS003G019082P00U / q11EdgeS003G019082Y) = q11EdgeS003G019082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G019082P00LogK : Int := 2
def q11EdgeS003G019082P00LogDown : Rat := ((1250170836925 : Rat) / 1099511627776)
def q11EdgeS003G019082P00LogUp : Rat := ((625085418463 : Rat) / 549755813888)
def q11EdgeS003G019082P00LogY : Rat := ((150659209149 : Rat) / 2349682464701)
theorem q11EdgeS003G019082P00LogK_exact : logRed q11EdgeS003G019082P00LogArgument = q11EdgeS003G019082P00LogK := by
  have hBridge1 : q11EdgeS003G019082P00LogArgument = N3.frac (7364881763420002547442842374081057922431761) (1619333313675035703899554933184694025000000) := rfl
  have hInt2 : (1619333313675035703899554933184694025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-63829683567644543429677112524068447350159 : Int) * 7364881763420002547442842374081057922431761 + (290303465322614221062492744371633228246158 : Int) * 1619333313675035703899554933184694025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G019082P00LogArgument.num = (7364881763420002547442842374081057922431761 : Int) ∧ q11EdgeS003G019082P00LogArgument.den = (1619333313675035703899554933184694025000000 : Nat) := N3.canonical hInt2 (-63829683567644543429677112524068447350159) (290303465322614221062492744371633228246158) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 7364881763420002547442842374081057922431761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7364881763420002547442842374081057922431761 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7364881763420002547442842374081057922431761 = 142 := N3.log2 hInt5 hInt6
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
  have hInt21 : (7364881763420002547442842374081057922431761 : Int) * 1 * (6477333254700142815598219732738776100000000 : Int) = (7364881763420002547442842374081057922431761 : Int) * 1619333313675035703899554933184694025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G019082P00LogArgument / pow2z (2 : Int)) = N3.frac (7364881763420002547442842374081057922431761) (6477333254700142815598219732738776100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (7364881763420002547442842374081057922431761 : Int) * 3 ≤ (4 : Int) * 6477333254700142815598219732738776100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3814687728540563620064351808711930632704717 rfl
  have hBridge42 : (q11EdgeS003G019082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6477333254700142815598219732738776100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6477333254700142815598219732738776099999999 rfl
  have hInt45 : (2 : Int) * 6477333254700142815598219732738776100000000 ≤ (7364881763420002547442842374081057922431761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9139978780859722011132087656765621567295283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G019082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G019082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G019082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7364881763420002547442842374081057922431761 : Int) - (Nat.log2 1619333313675035703899554933184694025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G019082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G019082P00LogDown_exact : rdn (q11EdgeS003G019082P00LogArgument / pow2z q11EdgeS003G019082P00LogK) = q11EdgeS003G019082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G019082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G019082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G019082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P00LogArgument = N3.frac (7364881763420002547442842374081057922431761) (1619333313675035703899554933184694025000000) := rfl
  have hInt10 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6477333254700142815598219732738776100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7364881763420002547442842374081057922431761 : Int) * 1 * (6477333254700142815598219732738776100000000 : Int) = (7364881763420002547442842374081057922431761 : Int) * 1619333313675035703899554933184694025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P00LogArgument / pow2z q11EdgeS003G019082P00LogK) = N3.frac (7364881763420002547442842374081057922431761) (6477333254700142815598219732738776100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6477333254700142815598219732738776100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1250170836925 : Int) * 6477333254700142815598219732738776100000000 ≤ (7364881763420002547442842374081057922431761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5092600003493977227966769123898788892193536 rfl
  have hInt18 : (7364881763420002547442842374081057922431761 : Int) * 1099511627776 < ((1250170836925 : Int)+1) * 6477333254700142815598219732738776100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1384733251206165587631450608839987207806463 rfl
  have hBridge19 : (rdn (q11EdgeS003G019082P00LogArgument / pow2z q11EdgeS003G019082P00LogK)) = N3.frac (1250170836925) 1099511627776 := root129_rdn_cert (1250170836925 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G019082P00LogDown = N3.frac (1250170836925) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1250170836925 : Int) * 1099511627776 = (1250170836925 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G019082P00LogArgument / pow2z q11EdgeS003G019082P00LogK)) = q11EdgeS003G019082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G019082P00LogUp_exact : rup (q11EdgeS003G019082P00LogArgument / pow2z q11EdgeS003G019082P00LogK) = q11EdgeS003G019082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G019082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G019082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G019082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P00LogArgument = N3.frac (7364881763420002547442842374081057922431761) (1619333313675035703899554933184694025000000) := rfl
  have hInt10 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6477333254700142815598219732738776100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7364881763420002547442842374081057922431761 : Int) * 1 * (6477333254700142815598219732738776100000000 : Int) = (7364881763420002547442842374081057922431761 : Int) * 1619333313675035703899554933184694025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P00LogArgument / pow2z q11EdgeS003G019082P00LogK) = N3.frac (7364881763420002547442842374081057922431761) (6477333254700142815598219732738776100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6477333254700142815598219732738776100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1250170836926 : Int)-1) * 6477333254700142815598219732738776100000000 < (7364881763420002547442842374081057922431761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5092600003493977227966769123898788892193535 rfl
  have hInt18 : (7364881763420002547442842374081057922431761 : Int) * 1099511627776 ≤ (1250170836926 : Int) * 6477333254700142815598219732738776100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1384733251206165587631450608839987207806464 rfl
  have hBridge19 : (rup (q11EdgeS003G019082P00LogArgument / pow2z q11EdgeS003G019082P00LogK)) = N3.frac (1250170836926) 1099511627776 := root129_rup_cert (1250170836926 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G019082P00LogUp = N3.frac (625085418463) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1250170836926 : Int) * 549755813888 = (625085418463 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G019082P00LogArgument / pow2z q11EdgeS003G019082P00LogK)) = q11EdgeS003G019082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G019082P00LogY_exact : logCoordinate q11EdgeS003G019082P00LogDown = q11EdgeS003G019082P00LogY := by
  have hBridge1 : q11EdgeS003G019082P00LogDown = N3.frac (1250170836925) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1250170836925 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (150659209149 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G019082P00LogDown - (1 : Rat)) = N3.frac (150659209149) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1250170836925 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2349682464701 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G019082P00LogDown + (1 : Rat)) = N3.frac (2349682464701) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2349682464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2349682464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (150659209149 : Int) * 1099511627776 * (2349682464701 : Int) = (150659209149 : Int) * 1099511627776 * (2349682464701 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G019082P00LogDown - (1 : Rat)) / (q11EdgeS003G019082P00LogDown + (1 : Rat))) = N3.frac (150659209149) (2349682464701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G019082P00LogDown = ((q11EdgeS003G019082P00LogDown - (1 : Rat)) / (q11EdgeS003G019082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G019082P00LogDown = N3.frac (150659209149) (2349682464701) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G019082P00LogY = N3.frac (150659209149) (2349682464701) := rfl
  have hInt23 : (2349682464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2349682464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (150659209149 : Int) * 2349682464701 = (150659209149 : Int) * 2349682464701 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G019082P00LogDown = q11EdgeS003G019082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G019082P00LogH0 : Rat := ((1977646722932642258197473488951183514857608922917360740467453866586249456152809472094178597111448457602745815744452899503448812 : Rat) / 1974933550654206658387856721569040406100748601737374616486212283593004092951510971852603189419989799162150374156088601098345385)
def q11EdgeS003G019082P00LogH1 : Rat := ((358597501256366328189221486273234601439064023318335738832652253157756584255483285061774173855051670081 : Rat) / 1073137548448251920683980298256623352815318689595358545447984286689004130740340726855455003447164429155)
def q11EdgeS003G019082P00LogH2 : Rat := ((12996408117020428409493030723222165690481187325712931837446338095412492436832 : Rat) / 64791164324268189419919239701992262160705646278461377157648069986479763207385)
def q11EdgeS003G019082P00LogH3 : Rat := ((336372546769891221377829759899945123904386568000871 : Rat) / 2347077490987680731666480322161291879508633676707677)
def q11EdgeS003G019082P00LogH4 : Rat := ((60935368309869646348951220 : Rat) / 546579760807413244990920699)
def q11EdgeS003G019082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G019082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G019082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G019082P00LogP1 : Rat := ((22698197301402125304201 : Rat) / 5521007684923366111019401)
def q11EdgeS003G019082P00LogP2 : Rat := ((515208160733378723590119589083280746788248401 : Rat) / 30481525856982866645019224963133660772839398398801)
def q11EdgeS003G019082P00LogP3 : Rat := ((11694296483618729362765825109675570045572367663121076542984076832601 : Rat) / 168288738504592699791998025199979901716118561762237343266618363601246138201)
def q11EdgeS003G019082P00LogP4 : Rat := ((265439448886271006065872567557779351299002215484228368603867961641662724358509833679056801 : Rat) / 929123418569915082843272985503570002437505358957020385669250464665804442199429200740653682638237601)
def q11EdgeS003G019082P00LogP5 : Rat := ((6024996982396023924969280860116692755682215876782280474721317190337744740927026285584034160135134732104882921001 : Rat) / 5129697534166770541267160315763741314547398965551622380483668269072737903770158368448319972519454023797793179626204158697001)
def q11EdgeS003G019082P00LogP6 : Rat := ((136756570246777378511225265489692820117526956830815671266681227045832913322800748495277147762103919809127528167801691103946016576425201 : Rat) / 28321099507467181558630213002171074474255872660733950314547062764595999616064656144514901283769849664887515996543385074088371501941688627615991516401)
theorem q11EdgeS003G019082P00LogH6_exact : hsum (q11EdgeS003G019082P00LogY ^ 2) 6 0 = q11EdgeS003G019082P00LogH6 := by
  have hBridge1 : q11EdgeS003G019082P00LogY = N3.frac (150659209149) (2349682464701) := rfl
  have hInt2 : (2349682464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2349682464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5521007684923366111019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (150659209149 : Int) * (150659209149 : Int) * (5521007684923366111019401 : Int) = (22698197301402125304201 : Int) * 2349682464701 * 2349682464701 := rfl
  have hBridge6 : (q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogY) = N3.frac (22698197301402125304201) (5521007684923366111019401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P00LogY ^ 2) = (q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogY) := pow_two q11EdgeS003G019082P00LogY
  have hBridge8 : (q11EdgeS003G019082P00LogY ^ 2) = N3.frac (22698197301402125304201) (5521007684923366111019401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G019082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G019082P00LogH5_exact : hsum (q11EdgeS003G019082P00LogY ^ 2) 5 1 = q11EdgeS003G019082P00LogH5 := by
  have hBridge1 : q11EdgeS003G019082P00LogY = N3.frac (150659209149) (2349682464701) := rfl
  have hInt2 : (2349682464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2349682464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5521007684923366111019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (150659209149 : Int) * (150659209149 : Int) * (5521007684923366111019401 : Int) = (22698197301402125304201 : Int) * 2349682464701 * 2349682464701 := rfl
  have hBridge6 : (q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogY) = N3.frac (22698197301402125304201) (5521007684923366111019401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P00LogY ^ 2) = (q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogY) := pow_two q11EdgeS003G019082P00LogY
  have hBridge8 : (q11EdgeS003G019082P00LogY ^ 2) = N3.frac (22698197301402125304201) (5521007684923366111019401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5521007684923366111019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22698197301402125304201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5521007684923366111019401 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G019082P00LogY ^ 2) * q11EdgeS003G019082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G019082P00LogY ^ 2) * q11EdgeS003G019082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G019082P00LogY ^ 2) * q11EdgeS003G019082P00LogH6)) = q11EdgeS003G019082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P00LogY ^ 2) 5 0 q11EdgeS003G019082P00LogH6 q11EdgeS003G019082P00LogH5 q11EdgeS003G019082P00LogH6_exact hBridge32
theorem q11EdgeS003G019082P00LogH4_exact : hsum (q11EdgeS003G019082P00LogY ^ 2) 4 2 = q11EdgeS003G019082P00LogH4 := by
  have hBridge1 : q11EdgeS003G019082P00LogY = N3.frac (150659209149) (2349682464701) := rfl
  have hInt2 : (2349682464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2349682464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5521007684923366111019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (150659209149 : Int) * (150659209149 : Int) * (5521007684923366111019401 : Int) = (22698197301402125304201 : Int) * 2349682464701 * 2349682464701 := rfl
  have hBridge6 : (q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogY) = N3.frac (22698197301402125304201) (5521007684923366111019401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P00LogY ^ 2) = (q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogY) := pow_two q11EdgeS003G019082P00LogY
  have hBridge8 : (q11EdgeS003G019082P00LogY ^ 2) = N3.frac (22698197301402125304201) (5521007684923366111019401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P00LogH4 = N3.frac (60935368309869646348951220) (546579760807413244990920699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5521007684923366111019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60731084534157027221213411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22698197301402125304201 : Int) * (1 : Int) * (60731084534157027221213411 : Int) = (22698197301402125304201 : Int) * 5521007684923366111019401 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G019082P00LogY ^ 2) * q11EdgeS003G019082P00LogH5) = N3.frac (22698197301402125304201) (60731084534157027221213411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60731084534157027221213411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (546579760807413244990920699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60731084534157027221213411 + (22698197301402125304201 : Int) * 9) * (546579760807413244990920699 : Int) = (60935368309869646348951220 : Int) * 9 * 60731084534157027221213411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G019082P00LogY ^ 2) * q11EdgeS003G019082P00LogH5)) = N3.frac (60935368309869646348951220) (546579760807413244990920699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (546579760807413244990920699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (546579760807413244990920699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60935368309869646348951220 : Int) * 546579760807413244990920699 = (60935368309869646348951220 : Int) * 546579760807413244990920699 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G019082P00LogY ^ 2) * q11EdgeS003G019082P00LogH5)) = q11EdgeS003G019082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P00LogY ^ 2) 4 1 q11EdgeS003G019082P00LogH5 q11EdgeS003G019082P00LogH4 q11EdgeS003G019082P00LogH5_exact hBridge32
theorem q11EdgeS003G019082P00LogH3_exact : hsum (q11EdgeS003G019082P00LogY ^ 2) 3 3 = q11EdgeS003G019082P00LogH3 := by
  have hBridge1 : q11EdgeS003G019082P00LogY = N3.frac (150659209149) (2349682464701) := rfl
  have hInt2 : (2349682464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2349682464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5521007684923366111019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (150659209149 : Int) * (150659209149 : Int) * (5521007684923366111019401 : Int) = (22698197301402125304201 : Int) * 2349682464701 * 2349682464701 := rfl
  have hBridge6 : (q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogY) = N3.frac (22698197301402125304201) (5521007684923366111019401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P00LogY ^ 2) = (q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogY) := pow_two q11EdgeS003G019082P00LogY
  have hBridge8 : (q11EdgeS003G019082P00LogY ^ 2) = N3.frac (22698197301402125304201) (5521007684923366111019401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P00LogH3 = N3.frac (336372546769891221377829759899945123904386568000871) (2347077490987680731666480322161291879508633676707677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P00LogH4 = N3.frac (60935368309869646348951220) (546579760807413244990920699) := rfl
  have hInt19 : (5521007684923366111019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (546579760807413244990920699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (335296784426811533095211474594470268501233382386811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22698197301402125304201 : Int) * (60935368309869646348951220 : Int) * (335296784426811533095211474594470268501233382386811 : Int) = (153680334725669754659755043639265057593312230580 : Int) * 5521007684923366111019401 * 546579760807413244990920699 := rfl
  have hBridge23 : ((q11EdgeS003G019082P00LogY ^ 2) * q11EdgeS003G019082P00LogH4) = N3.frac (153680334725669754659755043639265057593312230580) (335296784426811533095211474594470268501233382386811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (335296784426811533095211474594470268501233382386811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2347077490987680731666480322161291879508633676707677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 335296784426811533095211474594470268501233382386811 + (153680334725669754659755043639265057593312230580 : Int) * 7) * (2347077490987680731666480322161291879508633676707677 : Int) = (336372546769891221377829759899945123904386568000871 : Int) * 7 * 335296784426811533095211474594470268501233382386811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G019082P00LogY ^ 2) * q11EdgeS003G019082P00LogH4)) = N3.frac (336372546769891221377829759899945123904386568000871) (2347077490987680731666480322161291879508633676707677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2347077490987680731666480322161291879508633676707677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2347077490987680731666480322161291879508633676707677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (336372546769891221377829759899945123904386568000871 : Int) * 2347077490987680731666480322161291879508633676707677 = (336372546769891221377829759899945123904386568000871 : Int) * 2347077490987680731666480322161291879508633676707677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G019082P00LogY ^ 2) * q11EdgeS003G019082P00LogH4)) = q11EdgeS003G019082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P00LogY ^ 2) 3 2 q11EdgeS003G019082P00LogH4 q11EdgeS003G019082P00LogH3 q11EdgeS003G019082P00LogH4_exact hBridge32
theorem q11EdgeS003G019082P00LogH2_exact : hsum (q11EdgeS003G019082P00LogY ^ 2) 2 4 = q11EdgeS003G019082P00LogH2 := by
  have hBridge1 : q11EdgeS003G019082P00LogY = N3.frac (150659209149) (2349682464701) := rfl
  have hInt2 : (2349682464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2349682464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5521007684923366111019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (150659209149 : Int) * (150659209149 : Int) * (5521007684923366111019401 : Int) = (22698197301402125304201 : Int) * 2349682464701 * 2349682464701 := rfl
  have hBridge6 : (q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogY) = N3.frac (22698197301402125304201) (5521007684923366111019401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P00LogY ^ 2) = (q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogY) := pow_two q11EdgeS003G019082P00LogY
  have hBridge8 : (q11EdgeS003G019082P00LogY ^ 2) = N3.frac (22698197301402125304201) (5521007684923366111019401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P00LogH2 = N3.frac (12996408117020428409493030723222165690481187325712931837446338095412492436832) (64791164324268189419919239701992262160705646278461377157648069986479763207385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P00LogH3 = N3.frac (336372546769891221377829759899945123904386568000871) (2347077490987680731666480322161291879508633676707677) := rfl
  have hInt19 : (5521007684923366111019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2347077490987680731666480322161291879508633676707677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12958232864853637883983847940398452432141129255692275431529613997295952641477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22698197301402125304201 : Int) * (336372546769891221377829759899945123904386568000871 : Int) * (12958232864853637883983847940398452432141129255692275431529613997295952641477 : Int) = (7635050433358105101836556564742651668011614004131281183344819623307959071 : Int) * 5521007684923366111019401 * 2347077490987680731666480322161291879508633676707677 := rfl
  have hBridge23 : ((q11EdgeS003G019082P00LogY ^ 2) * q11EdgeS003G019082P00LogH3) = N3.frac (7635050433358105101836556564742651668011614004131281183344819623307959071) (12958232864853637883983847940398452432141129255692275431529613997295952641477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12958232864853637883983847940398452432141129255692275431529613997295952641477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (64791164324268189419919239701992262160705646278461377157648069986479763207385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12958232864853637883983847940398452432141129255692275431529613997295952641477 + (7635050433358105101836556564742651668011614004131281183344819623307959071 : Int) * 5) * (64791164324268189419919239701992262160705646278461377157648069986479763207385 : Int) = (12996408117020428409493030723222165690481187325712931837446338095412492436832 : Int) * 5 * 12958232864853637883983847940398452432141129255692275431529613997295952641477 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G019082P00LogY ^ 2) * q11EdgeS003G019082P00LogH3)) = N3.frac (12996408117020428409493030723222165690481187325712931837446338095412492436832) (64791164324268189419919239701992262160705646278461377157648069986479763207385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (64791164324268189419919239701992262160705646278461377157648069986479763207385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (64791164324268189419919239701992262160705646278461377157648069986479763207385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12996408117020428409493030723222165690481187325712931837446338095412492436832 : Int) * 64791164324268189419919239701992262160705646278461377157648069986479763207385 = (12996408117020428409493030723222165690481187325712931837446338095412492436832 : Int) * 64791164324268189419919239701992262160705646278461377157648069986479763207385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G019082P00LogY ^ 2) * q11EdgeS003G019082P00LogH3)) = q11EdgeS003G019082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P00LogY ^ 2) 2 3 q11EdgeS003G019082P00LogH3 q11EdgeS003G019082P00LogH2 q11EdgeS003G019082P00LogH3_exact hBridge32
theorem q11EdgeS003G019082P00LogH1_exact : hsum (q11EdgeS003G019082P00LogY ^ 2) 1 5 = q11EdgeS003G019082P00LogH1 := by
  have hBridge1 : q11EdgeS003G019082P00LogY = N3.frac (150659209149) (2349682464701) := rfl
  have hInt2 : (2349682464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2349682464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5521007684923366111019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (150659209149 : Int) * (150659209149 : Int) * (5521007684923366111019401 : Int) = (22698197301402125304201 : Int) * 2349682464701 * 2349682464701 := rfl
  have hBridge6 : (q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogY) = N3.frac (22698197301402125304201) (5521007684923366111019401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P00LogY ^ 2) = (q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogY) := pow_two q11EdgeS003G019082P00LogY
  have hBridge8 : (q11EdgeS003G019082P00LogY ^ 2) = N3.frac (22698197301402125304201) (5521007684923366111019401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P00LogH1 = N3.frac (358597501256366328189221486273234601439064023318335738832652253157756584255483285061774173855051670081) (1073137548448251920683980298256623352815318689595358545447984286689004130740340726855455003447164429155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P00LogH2 = N3.frac (12996408117020428409493030723222165690481187325712931837446338095412492436832) (64791164324268189419919239701992262160705646278461377157648069986479763207385) := rfl
  have hInt19 : (5521007684923366111019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64791164324268189419919239701992262160705646278461377157648069986479763207385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (357712516149417306894660099418874450938439563198452848482661428896334710246780242285151667815721476385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22698197301402125304201 : Int) * (12996408117020428409493030723222165690481187325712931837446338095412492436832 : Int) * (357712516149417306894660099418874450938439563198452848482661428896334710246780242285151667815721476385 : Int) = (294995035649673764853795618120050166874820039960963449996941420473958002901014258874168679776731232 : Int) * 5521007684923366111019401 * 64791164324268189419919239701992262160705646278461377157648069986479763207385 := rfl
  have hBridge23 : ((q11EdgeS003G019082P00LogY ^ 2) * q11EdgeS003G019082P00LogH2) = N3.frac (294995035649673764853795618120050166874820039960963449996941420473958002901014258874168679776731232) (357712516149417306894660099418874450938439563198452848482661428896334710246780242285151667815721476385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (357712516149417306894660099418874450938439563198452848482661428896334710246780242285151667815721476385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1073137548448251920683980298256623352815318689595358545447984286689004130740340726855455003447164429155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 357712516149417306894660099418874450938439563198452848482661428896334710246780242285151667815721476385 + (294995035649673764853795618120050166874820039960963449996941420473958002901014258874168679776731232 : Int) * 3) * (1073137548448251920683980298256623352815318689595358545447984286689004130740340726855455003447164429155 : Int) = (358597501256366328189221486273234601439064023318335738832652253157756584255483285061774173855051670081 : Int) * 3 * 357712516149417306894660099418874450938439563198452848482661428896334710246780242285151667815721476385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G019082P00LogY ^ 2) * q11EdgeS003G019082P00LogH2)) = N3.frac (358597501256366328189221486273234601439064023318335738832652253157756584255483285061774173855051670081) (1073137548448251920683980298256623352815318689595358545447984286689004130740340726855455003447164429155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1073137548448251920683980298256623352815318689595358545447984286689004130740340726855455003447164429155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1073137548448251920683980298256623352815318689595358545447984286689004130740340726855455003447164429155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (358597501256366328189221486273234601439064023318335738832652253157756584255483285061774173855051670081 : Int) * 1073137548448251920683980298256623352815318689595358545447984286689004130740340726855455003447164429155 = (358597501256366328189221486273234601439064023318335738832652253157756584255483285061774173855051670081 : Int) * 1073137548448251920683980298256623352815318689595358545447984286689004130740340726855455003447164429155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G019082P00LogY ^ 2) * q11EdgeS003G019082P00LogH2)) = q11EdgeS003G019082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P00LogY ^ 2) 1 4 q11EdgeS003G019082P00LogH2 q11EdgeS003G019082P00LogH1 q11EdgeS003G019082P00LogH2_exact hBridge32
theorem q11EdgeS003G019082P00LogH0_exact : hsum (q11EdgeS003G019082P00LogY ^ 2) 0 6 = q11EdgeS003G019082P00LogH0 := by
  have hBridge1 : q11EdgeS003G019082P00LogY = N3.frac (150659209149) (2349682464701) := rfl
  have hInt2 : (2349682464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2349682464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5521007684923366111019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (150659209149 : Int) * (150659209149 : Int) * (5521007684923366111019401 : Int) = (22698197301402125304201 : Int) * 2349682464701 * 2349682464701 := rfl
  have hBridge6 : (q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogY) = N3.frac (22698197301402125304201) (5521007684923366111019401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P00LogY ^ 2) = (q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogY) := pow_two q11EdgeS003G019082P00LogY
  have hBridge8 : (q11EdgeS003G019082P00LogY ^ 2) = N3.frac (22698197301402125304201) (5521007684923366111019401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P00LogH0 = N3.frac (1977646722932642258197473488951183514857608922917360740467453866586249456152809472094178597111448457602745815744452899503448812) (1974933550654206658387856721569040406100748601737374616486212283593004092951510971852603189419989799162150374156088601098345385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P00LogH1 = N3.frac (358597501256366328189221486273234601439064023318335738832652253157756584255483285061774173855051670081) (1073137548448251920683980298256623352815318689595358545447984286689004130740340726855455003447164429155) := rfl
  have hInt19 : (5521007684923366111019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1073137548448251920683980298256623352815318689595358545447984286689004130740340726855455003447164429155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1974933550654206658387856721569040406100748601737374616486212283593004092951510971852603189419989799162150374156088601098345385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22698197301402125304201 : Int) * (358597501256366328189221486273234601439064023318335738832652253157756584255483285061774173855051670081 : Int) * (1974933550654206658387856721569040406100748601737374616486212283593004092951510971852603189419989799162150374156088601098345385 : Int) = (2713172278435599809616767382143108756860321179986123981241582993245363201298500241575407691458658440595441588364298405103427 : Int) * 5521007684923366111019401 * 1073137548448251920683980298256623352815318689595358545447984286689004130740340726855455003447164429155 := rfl
  have hBridge23 : ((q11EdgeS003G019082P00LogY ^ 2) * q11EdgeS003G019082P00LogH1) = N3.frac (2713172278435599809616767382143108756860321179986123981241582993245363201298500241575407691458658440595441588364298405103427) (1974933550654206658387856721569040406100748601737374616486212283593004092951510971852603189419989799162150374156088601098345385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1974933550654206658387856721569040406100748601737374616486212283593004092951510971852603189419989799162150374156088601098345385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1974933550654206658387856721569040406100748601737374616486212283593004092951510971852603189419989799162150374156088601098345385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1974933550654206658387856721569040406100748601737374616486212283593004092951510971852603189419989799162150374156088601098345385 + (2713172278435599809616767382143108756860321179986123981241582993245363201298500241575407691458658440595441588364298405103427 : Int) * 1) * (1974933550654206658387856721569040406100748601737374616486212283593004092951510971852603189419989799162150374156088601098345385 : Int) = (1977646722932642258197473488951183514857608922917360740467453866586249456152809472094178597111448457602745815744452899503448812 : Int) * 1 * 1974933550654206658387856721569040406100748601737374616486212283593004092951510971852603189419989799162150374156088601098345385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G019082P00LogY ^ 2) * q11EdgeS003G019082P00LogH1)) = N3.frac (1977646722932642258197473488951183514857608922917360740467453866586249456152809472094178597111448457602745815744452899503448812) (1974933550654206658387856721569040406100748601737374616486212283593004092951510971852603189419989799162150374156088601098345385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1974933550654206658387856721569040406100748601737374616486212283593004092951510971852603189419989799162150374156088601098345385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1974933550654206658387856721569040406100748601737374616486212283593004092951510971852603189419989799162150374156088601098345385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1977646722932642258197473488951183514857608922917360740467453866586249456152809472094178597111448457602745815744452899503448812 : Int) * 1974933550654206658387856721569040406100748601737374616486212283593004092951510971852603189419989799162150374156088601098345385 = (1977646722932642258197473488951183514857608922917360740467453866586249456152809472094178597111448457602745815744452899503448812 : Int) * 1974933550654206658387856721569040406100748601737374616486212283593004092951510971852603189419989799162150374156088601098345385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G019082P00LogY ^ 2) * q11EdgeS003G019082P00LogH1)) = q11EdgeS003G019082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P00LogY ^ 2) 0 5 q11EdgeS003G019082P00LogH1 q11EdgeS003G019082P00LogH0 q11EdgeS003G019082P00LogH1_exact hBridge32
theorem q11EdgeS003G019082P00LogP0_exact : (q11EdgeS003G019082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G019082P00LogP0 := by
  have hBridge1 : q11EdgeS003G019082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G019082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G019082P00LogP1_exact : (q11EdgeS003G019082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G019082P00LogP1 := by
  have hBridge1 : q11EdgeS003G019082P00LogP1 = N3.frac (22698197301402125304201) (5521007684923366111019401) := rfl
  have hBridge2 : q11EdgeS003G019082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G019082P00LogY = N3.frac (150659209149) (2349682464701) := rfl
  have hInt4 : (2349682464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2349682464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5521007684923366111019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (150659209149 : Int) * (150659209149 : Int) * (5521007684923366111019401 : Int) = (22698197301402125304201 : Int) * 2349682464701 * 2349682464701 := rfl
  have hBridge8 : (q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogY) = N3.frac (22698197301402125304201) (5521007684923366111019401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P00LogY ^ 2) = (q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogY) := pow_two q11EdgeS003G019082P00LogY
  have hBridge10 : (q11EdgeS003G019082P00LogY ^ 2) = N3.frac (22698197301402125304201) (5521007684923366111019401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5521007684923366111019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5521007684923366111019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (22698197301402125304201 : Int) * (5521007684923366111019401 : Int) = (22698197301402125304201 : Int) * 1 * 5521007684923366111019401 := rfl
  have hBridge15 : (q11EdgeS003G019082P00LogP0 * (q11EdgeS003G019082P00LogY ^ 2)) = N3.frac (22698197301402125304201) (5521007684923366111019401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5521007684923366111019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5521007684923366111019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22698197301402125304201 : Int) * 5521007684923366111019401 = (22698197301402125304201 : Int) * 5521007684923366111019401 := rfl
  have hBridge19 : (q11EdgeS003G019082P00LogP0 * (q11EdgeS003G019082P00LogY ^ 2)) = q11EdgeS003G019082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P00LogY ^ 2) 0 q11EdgeS003G019082P00LogP0 q11EdgeS003G019082P00LogP1 q11EdgeS003G019082P00LogP0_exact hBridge19
theorem q11EdgeS003G019082P00LogP2_exact : (q11EdgeS003G019082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G019082P00LogP2 := by
  have hBridge1 : q11EdgeS003G019082P00LogP2 = N3.frac (515208160733378723590119589083280746788248401) (30481525856982866645019224963133660772839398398801) := rfl
  have hBridge2 : q11EdgeS003G019082P00LogP1 = N3.frac (22698197301402125304201) (5521007684923366111019401) := rfl
  have hBridge3 : q11EdgeS003G019082P00LogY = N3.frac (150659209149) (2349682464701) := rfl
  have hInt4 : (2349682464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2349682464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5521007684923366111019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (150659209149 : Int) * (150659209149 : Int) * (5521007684923366111019401 : Int) = (22698197301402125304201 : Int) * 2349682464701 * 2349682464701 := rfl
  have hBridge8 : (q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogY) = N3.frac (22698197301402125304201) (5521007684923366111019401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P00LogY ^ 2) = (q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogY) := pow_two q11EdgeS003G019082P00LogY
  have hBridge10 : (q11EdgeS003G019082P00LogY ^ 2) = N3.frac (22698197301402125304201) (5521007684923366111019401) := hBridge9.trans hBridge8
  have hInt11 : (5521007684923366111019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5521007684923366111019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30481525856982866645019224963133660772839398398801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22698197301402125304201 : Int) * (22698197301402125304201 : Int) * (30481525856982866645019224963133660772839398398801 : Int) = (515208160733378723590119589083280746788248401 : Int) * 5521007684923366111019401 * 5521007684923366111019401 := rfl
  have hBridge15 : (q11EdgeS003G019082P00LogP1 * (q11EdgeS003G019082P00LogY ^ 2)) = N3.frac (515208160733378723590119589083280746788248401) (30481525856982866645019224963133660772839398398801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30481525856982866645019224963133660772839398398801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30481525856982866645019224963133660772839398398801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (515208160733378723590119589083280746788248401 : Int) * 30481525856982866645019224963133660772839398398801 = (515208160733378723590119589083280746788248401 : Int) * 30481525856982866645019224963133660772839398398801 := rfl
  have hBridge19 : (q11EdgeS003G019082P00LogP1 * (q11EdgeS003G019082P00LogY ^ 2)) = q11EdgeS003G019082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P00LogY ^ 2) 1 q11EdgeS003G019082P00LogP1 q11EdgeS003G019082P00LogP2 q11EdgeS003G019082P00LogP1_exact hBridge19
theorem q11EdgeS003G019082P00LogP3_exact : (q11EdgeS003G019082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G019082P00LogP3 := by
  have hBridge1 : q11EdgeS003G019082P00LogP3 = N3.frac (11694296483618729362765825109675570045572367663121076542984076832601) (168288738504592699791998025199979901716118561762237343266618363601246138201) := rfl
  have hBridge2 : q11EdgeS003G019082P00LogP2 = N3.frac (515208160733378723590119589083280746788248401) (30481525856982866645019224963133660772839398398801) := rfl
  have hBridge3 : q11EdgeS003G019082P00LogY = N3.frac (150659209149) (2349682464701) := rfl
  have hInt4 : (2349682464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2349682464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5521007684923366111019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (150659209149 : Int) * (150659209149 : Int) * (5521007684923366111019401 : Int) = (22698197301402125304201 : Int) * 2349682464701 * 2349682464701 := rfl
  have hBridge8 : (q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogY) = N3.frac (22698197301402125304201) (5521007684923366111019401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P00LogY ^ 2) = (q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogY) := pow_two q11EdgeS003G019082P00LogY
  have hBridge10 : (q11EdgeS003G019082P00LogY ^ 2) = N3.frac (22698197301402125304201) (5521007684923366111019401) := hBridge9.trans hBridge8
  have hInt11 : (30481525856982866645019224963133660772839398398801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5521007684923366111019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (168288738504592699791998025199979901716118561762237343266618363601246138201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (515208160733378723590119589083280746788248401 : Int) * (22698197301402125304201 : Int) * (168288738504592699791998025199979901716118561762237343266618363601246138201 : Int) = (11694296483618729362765825109675570045572367663121076542984076832601 : Int) * 30481525856982866645019224963133660772839398398801 * 5521007684923366111019401 := rfl
  have hBridge15 : (q11EdgeS003G019082P00LogP2 * (q11EdgeS003G019082P00LogY ^ 2)) = N3.frac (11694296483618729362765825109675570045572367663121076542984076832601) (168288738504592699791998025199979901716118561762237343266618363601246138201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (168288738504592699791998025199979901716118561762237343266618363601246138201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (168288738504592699791998025199979901716118561762237343266618363601246138201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11694296483618729362765825109675570045572367663121076542984076832601 : Int) * 168288738504592699791998025199979901716118561762237343266618363601246138201 = (11694296483618729362765825109675570045572367663121076542984076832601 : Int) * 168288738504592699791998025199979901716118561762237343266618363601246138201 := rfl
  have hBridge19 : (q11EdgeS003G019082P00LogP2 * (q11EdgeS003G019082P00LogY ^ 2)) = q11EdgeS003G019082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P00LogY ^ 2) 2 q11EdgeS003G019082P00LogP2 q11EdgeS003G019082P00LogP3 q11EdgeS003G019082P00LogP2_exact hBridge19
theorem q11EdgeS003G019082P00LogP4_exact : (q11EdgeS003G019082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G019082P00LogP4 := by
  have hBridge1 : q11EdgeS003G019082P00LogP4 = N3.frac (265439448886271006065872567557779351299002215484228368603867961641662724358509833679056801) (929123418569915082843272985503570002437505358957020385669250464665804442199429200740653682638237601) := rfl
  have hBridge2 : q11EdgeS003G019082P00LogP3 = N3.frac (11694296483618729362765825109675570045572367663121076542984076832601) (168288738504592699791998025199979901716118561762237343266618363601246138201) := rfl
  have hBridge3 : q11EdgeS003G019082P00LogY = N3.frac (150659209149) (2349682464701) := rfl
  have hInt4 : (2349682464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2349682464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5521007684923366111019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (150659209149 : Int) * (150659209149 : Int) * (5521007684923366111019401 : Int) = (22698197301402125304201 : Int) * 2349682464701 * 2349682464701 := rfl
  have hBridge8 : (q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogY) = N3.frac (22698197301402125304201) (5521007684923366111019401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P00LogY ^ 2) = (q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogY) := pow_two q11EdgeS003G019082P00LogY
  have hBridge10 : (q11EdgeS003G019082P00LogY ^ 2) = N3.frac (22698197301402125304201) (5521007684923366111019401) := hBridge9.trans hBridge8
  have hInt11 : (168288738504592699791998025199979901716118561762237343266618363601246138201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5521007684923366111019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (929123418569915082843272985503570002437505358957020385669250464665804442199429200740653682638237601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11694296483618729362765825109675570045572367663121076542984076832601 : Int) * (22698197301402125304201 : Int) * (929123418569915082843272985503570002437505358957020385669250464665804442199429200740653682638237601 : Int) = (265439448886271006065872567557779351299002215484228368603867961641662724358509833679056801 : Int) * 168288738504592699791998025199979901716118561762237343266618363601246138201 * 5521007684923366111019401 := rfl
  have hBridge15 : (q11EdgeS003G019082P00LogP3 * (q11EdgeS003G019082P00LogY ^ 2)) = N3.frac (265439448886271006065872567557779351299002215484228368603867961641662724358509833679056801) (929123418569915082843272985503570002437505358957020385669250464665804442199429200740653682638237601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (929123418569915082843272985503570002437505358957020385669250464665804442199429200740653682638237601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (929123418569915082843272985503570002437505358957020385669250464665804442199429200740653682638237601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (265439448886271006065872567557779351299002215484228368603867961641662724358509833679056801 : Int) * 929123418569915082843272985503570002437505358957020385669250464665804442199429200740653682638237601 = (265439448886271006065872567557779351299002215484228368603867961641662724358509833679056801 : Int) * 929123418569915082843272985503570002437505358957020385669250464665804442199429200740653682638237601 := rfl
  have hBridge19 : (q11EdgeS003G019082P00LogP3 * (q11EdgeS003G019082P00LogY ^ 2)) = q11EdgeS003G019082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P00LogY ^ 2) 3 q11EdgeS003G019082P00LogP3 q11EdgeS003G019082P00LogP4 q11EdgeS003G019082P00LogP3_exact hBridge19
theorem q11EdgeS003G019082P00LogP5_exact : (q11EdgeS003G019082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G019082P00LogP5 := by
  have hBridge1 : q11EdgeS003G019082P00LogP5 = N3.frac (6024996982396023924969280860116692755682215876782280474721317190337744740927026285584034160135134732104882921001) (5129697534166770541267160315763741314547398965551622380483668269072737903770158368448319972519454023797793179626204158697001) := rfl
  have hBridge2 : q11EdgeS003G019082P00LogP4 = N3.frac (265439448886271006065872567557779351299002215484228368603867961641662724358509833679056801) (929123418569915082843272985503570002437505358957020385669250464665804442199429200740653682638237601) := rfl
  have hBridge3 : q11EdgeS003G019082P00LogY = N3.frac (150659209149) (2349682464701) := rfl
  have hInt4 : (2349682464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2349682464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5521007684923366111019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (150659209149 : Int) * (150659209149 : Int) * (5521007684923366111019401 : Int) = (22698197301402125304201 : Int) * 2349682464701 * 2349682464701 := rfl
  have hBridge8 : (q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogY) = N3.frac (22698197301402125304201) (5521007684923366111019401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P00LogY ^ 2) = (q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogY) := pow_two q11EdgeS003G019082P00LogY
  have hBridge10 : (q11EdgeS003G019082P00LogY ^ 2) = N3.frac (22698197301402125304201) (5521007684923366111019401) := hBridge9.trans hBridge8
  have hInt11 : (929123418569915082843272985503570002437505358957020385669250464665804442199429200740653682638237601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5521007684923366111019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5129697534166770541267160315763741314547398965551622380483668269072737903770158368448319972519454023797793179626204158697001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (265439448886271006065872567557779351299002215484228368603867961641662724358509833679056801 : Int) * (22698197301402125304201 : Int) * (5129697534166770541267160315763741314547398965551622380483668269072737903770158368448319972519454023797793179626204158697001 : Int) = (6024996982396023924969280860116692755682215876782280474721317190337744740927026285584034160135134732104882921001 : Int) * 929123418569915082843272985503570002437505358957020385669250464665804442199429200740653682638237601 * 5521007684923366111019401 := rfl
  have hBridge15 : (q11EdgeS003G019082P00LogP4 * (q11EdgeS003G019082P00LogY ^ 2)) = N3.frac (6024996982396023924969280860116692755682215876782280474721317190337744740927026285584034160135134732104882921001) (5129697534166770541267160315763741314547398965551622380483668269072737903770158368448319972519454023797793179626204158697001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5129697534166770541267160315763741314547398965551622380483668269072737903770158368448319972519454023797793179626204158697001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5129697534166770541267160315763741314547398965551622380483668269072737903770158368448319972519454023797793179626204158697001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6024996982396023924969280860116692755682215876782280474721317190337744740927026285584034160135134732104882921001 : Int) * 5129697534166770541267160315763741314547398965551622380483668269072737903770158368448319972519454023797793179626204158697001 = (6024996982396023924969280860116692755682215876782280474721317190337744740927026285584034160135134732104882921001 : Int) * 5129697534166770541267160315763741314547398965551622380483668269072737903770158368448319972519454023797793179626204158697001 := rfl
  have hBridge19 : (q11EdgeS003G019082P00LogP4 * (q11EdgeS003G019082P00LogY ^ 2)) = q11EdgeS003G019082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P00LogY ^ 2) 4 q11EdgeS003G019082P00LogP4 q11EdgeS003G019082P00LogP5 q11EdgeS003G019082P00LogP4_exact hBridge19
theorem q11EdgeS003G019082P00LogP6_exact : (q11EdgeS003G019082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G019082P00LogP6 := by
  have hBridge1 : q11EdgeS003G019082P00LogP6 = N3.frac (136756570246777378511225265489692820117526956830815671266681227045832913322800748495277147762103919809127528167801691103946016576425201) (28321099507467181558630213002171074474255872660733950314547062764595999616064656144514901283769849664887515996543385074088371501941688627615991516401) := rfl
  have hBridge2 : q11EdgeS003G019082P00LogP5 = N3.frac (6024996982396023924969280860116692755682215876782280474721317190337744740927026285584034160135134732104882921001) (5129697534166770541267160315763741314547398965551622380483668269072737903770158368448319972519454023797793179626204158697001) := rfl
  have hBridge3 : q11EdgeS003G019082P00LogY = N3.frac (150659209149) (2349682464701) := rfl
  have hInt4 : (2349682464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2349682464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5521007684923366111019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (150659209149 : Int) * (150659209149 : Int) * (5521007684923366111019401 : Int) = (22698197301402125304201 : Int) * 2349682464701 * 2349682464701 := rfl
  have hBridge8 : (q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogY) = N3.frac (22698197301402125304201) (5521007684923366111019401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P00LogY ^ 2) = (q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogY) := pow_two q11EdgeS003G019082P00LogY
  have hBridge10 : (q11EdgeS003G019082P00LogY ^ 2) = N3.frac (22698197301402125304201) (5521007684923366111019401) := hBridge9.trans hBridge8
  have hInt11 : (5129697534166770541267160315763741314547398965551622380483668269072737903770158368448319972519454023797793179626204158697001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5521007684923366111019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28321099507467181558630213002171074474255872660733950314547062764595999616064656144514901283769849664887515996543385074088371501941688627615991516401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6024996982396023924969280860116692755682215876782280474721317190337744740927026285584034160135134732104882921001 : Int) * (22698197301402125304201 : Int) * (28321099507467181558630213002171074474255872660733950314547062764595999616064656144514901283769849664887515996543385074088371501941688627615991516401 : Int) = (136756570246777378511225265489692820117526956830815671266681227045832913322800748495277147762103919809127528167801691103946016576425201 : Int) * 5129697534166770541267160315763741314547398965551622380483668269072737903770158368448319972519454023797793179626204158697001 * 5521007684923366111019401 := rfl
  have hBridge15 : (q11EdgeS003G019082P00LogP5 * (q11EdgeS003G019082P00LogY ^ 2)) = N3.frac (136756570246777378511225265489692820117526956830815671266681227045832913322800748495277147762103919809127528167801691103946016576425201) (28321099507467181558630213002171074474255872660733950314547062764595999616064656144514901283769849664887515996543385074088371501941688627615991516401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (28321099507467181558630213002171074474255872660733950314547062764595999616064656144514901283769849664887515996543385074088371501941688627615991516401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (28321099507467181558630213002171074474255872660733950314547062764595999616064656144514901283769849664887515996543385074088371501941688627615991516401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (136756570246777378511225265489692820117526956830815671266681227045832913322800748495277147762103919809127528167801691103946016576425201 : Int) * 28321099507467181558630213002171074474255872660733950314547062764595999616064656144514901283769849664887515996543385074088371501941688627615991516401 = (136756570246777378511225265489692820117526956830815671266681227045832913322800748495277147762103919809127528167801691103946016576425201 : Int) * 28321099507467181558630213002171074474255872660733950314547062764595999616064656144514901283769849664887515996543385074088371501941688627615991516401 := rfl
  have hBridge19 : (q11EdgeS003G019082P00LogP5 * (q11EdgeS003G019082P00LogY ^ 2)) = q11EdgeS003G019082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P00LogY ^ 2) 5 q11EdgeS003G019082P00LogP5 q11EdgeS003G019082P00LogP6 q11EdgeS003G019082P00LogP5_exact hBridge19
def q11EdgeS003G019082P00LogPositive : QI := ⟨((208179946405 : Rat) / 137438953472), ((832719785621 : Rat) / 549755813888)⟩
theorem q11EdgeS003G019082P00LogPositive_exact : logPos q11EdgeS003G019082P00LogArgument q11EdgeS003G019082P00LogK = q11EdgeS003G019082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G019082P00LogArgument q11EdgeS003G019082P00LogK q11EdgeS003G019082P00LogDown q11EdgeS003G019082P00LogUp q11EdgeS003G019082P00LogY q11EdgeS003G019082P00LogH0 q11EdgeS003G019082P00LogP6 q11EdgeS003G019082P00LogPositive
    q11EdgeS003G019082P00LogDown_exact q11EdgeS003G019082P00LogUp_exact q11EdgeS003G019082P00LogY_exact q11EdgeS003G019082P00LogH0_exact q11EdgeS003G019082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P00LogDown = N3.frac (1250170836925) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G019082P00LogUp = N3.frac (625085418463) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G019082P00LogY = N3.frac (150659209149) (2349682464701) := rfl
  have hBridge7 : q11EdgeS003G019082P00LogH0 = N3.frac (1977646722932642258197473488951183514857608922917360740467453866586249456152809472094178597111448457602745815744452899503448812) (1974933550654206658387856721569040406100748601737374616486212283593004092951510971852603189419989799162150374156088601098345385) := rfl
  have hBridge8 : q11EdgeS003G019082P00LogP6 = N3.frac (136756570246777378511225265489692820117526956830815671266681227045832913322800748495277147762103919809127528167801691103946016576425201) (28321099507467181558630213002171074474255872660733950314547062764595999616064656144514901283769849664887515996543385074088371501941688627615991516401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1250170836925 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250170836924 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G019082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2349682464701 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2349682464700 rfl
  have hInt15 : (0 : Int) * 2349682464701 ≤ (150659209149 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150659209149 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G019082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2349682464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1974933550654206658387856721569040406100748601737374616486212283593004092951510971852603189419989799162150374156088601098345385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4640466732921873532054584316745192369342264931451453839574277906696711441087087202024668498199295197933599475898267597114491399919768754885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (150659209149 : Int) * (1977646722932642258197473488951183514857608922917360740467453866586249456152809472094178597111448457602745815744452899503448812 : Int) * (4640466732921873532054584316745192369342264931451453839574277906696711441087087202024668498199295197933599475898267597114491399919768754885 : Int) = (297950691253143404616968818115279097816013451671855271041167640113526499462013627160185132287573120436305541010928146522869572813923580988 : Int) * 2349682464701 * 1974933550654206658387856721569040406100748601737374616486212283593004092951510971852603189419989799162150374156088601098345385 := rfl
  have hBridge21 : (q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogH0) = N3.frac (297950691253143404616968818115279097816013451671855271041167640113526499462013627160185132287573120436305541010928146522869572813923580988) (4640466732921873532054584316745192369342264931451453839574277906696711441087087202024668498199295197933599475898267597114491399919768754885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (4640466732921873532054584316745192369342264931451453839574277906696711441087087202024668498199295197933599475898267597114491399919768754885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4640466732921873532054584316745192369342264931451453839574277906696711441087087202024668498199295197933599475898267597114491399919768754885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (297950691253143404616968818115279097816013451671855271041167640113526499462013627160185132287573120436305541010928146522869572813923580988 : Int) * (4640466732921873532054584316745192369342264931451453839574277906696711441087087202024668498199295197933599475898267597114491399919768754885 : Int) = (595901382506286809233937636230558195632026903343710542082335280227052998924027254320370264575146240872611082021856293045739145627847161976 : Int) * 1 * 4640466732921873532054584316745192369342264931451453839574277906696711441087087202024668498199295197933599475898267597114491399919768754885 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogH0)) = N3.frac (595901382506286809233937636230558195632026903343710542082335280227052998924027254320370264575146240872611082021856293045739145627847161976) (4640466732921873532054584316745192369342264931451453839574277906696711441087087202024668498199295197933599475898267597114491399919768754885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2349682464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (28321099507467181558630213002171074474255872660733950314547062764595999616064656144514901283769849664887515996543385074088371501941688627615991516401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (66545590893747764318552093624385946934718966646396951158713016651176071340399650963817837290470049369425137484683625237361700241365676141718645120019008145061101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (150659209149 : Int) * (136756570246777378511225265489692820117526956830815671266681227045832913322800748495277147762103919809127528167801691103946016576425201 : Int) * (66545590893747764318552093624385946934718966646396951158713016651176071340399650963817837290470049369425137484683625237361700241365676141718645120019008145061101 : Int) = (20603636719309143612364625517664682489850128549819352425633756740610096297207826518003706843410991750796068425446223747585295610593065300213363949 : Int) * 2349682464701 * 28321099507467181558630213002171074474255872660733950314547062764595999616064656144514901283769849664887515996543385074088371501941688627615991516401 := rfl
  have hBridge31 : (q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogP6) = N3.frac (20603636719309143612364625517664682489850128549819352425633756740610096297207826518003706843410991750796068425446223747585295610593065300213363949) (66545590893747764318552093624385946934718966646396951158713016651176071340399650963817837290470049369425137484683625237361700241365676141718645120019008145061101) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2349682464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2349682464701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5521007684923366111019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (150659209149 : Int) * (150659209149 : Int) * (5521007684923366111019401 : Int) = (22698197301402125304201 : Int) * 2349682464701 * 2349682464701 := rfl
  have hBridge36 : (q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogY) = N3.frac (22698197301402125304201) (5521007684923366111019401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G019082P00LogY ^ 2) = (q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogY) := pow_two q11EdgeS003G019082P00LogY
  have hBridge38 : (q11EdgeS003G019082P00LogY ^ 2) = N3.frac (22698197301402125304201) (5521007684923366111019401) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5521007684923366111019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5521007684923366111019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5521007684923366111019401 - (22698197301402125304201 : Int) * 1) * (5521007684923366111019401 : Int) = (5498309487621963985715200 : Int) * 1 * 5521007684923366111019401 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G019082P00LogY ^ 2)) = N3.frac (5498309487621963985715200) (5521007684923366111019401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (66545590893747764318552093624385946934718966646396951158713016651176071340399650963817837290470049369425137484683625237361700241365676141718645120019008145061101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5521007684923366111019401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (66272005882125806898433248087402396403328218186054030738490166749725396687378289738315911487164869760633492648831048823545481048880312056179182852686705013555200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5498309487621963985715200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (20603636719309143612364625517664682489850128549819352425633756740610096297207826518003706843410991750796068425446223747585295610593065300213363949 : Int) * 5521007684923366111019401 * (66272005882125806898433248087402396403328218186054030738490166749725396687378289738315911487164869760633492648831048823545481048880312056179182852686705013555200 : Int) = (20603636719309143612364625517664682489850128549819352425633756740610096297207826518003706843410991750796068425446223747585295610593065300213363949 : Int) * 66545590893747764318552093624385946934718966646396951158713016651176071340399650963817837290470049369425137484683625237361700241365676141718645120019008145061101 * (5498309487621963985715200 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogP6) / ((1 : Rat) - (q11EdgeS003G019082P00LogY ^ 2))) = N3.frac (20603636719309143612364625517664682489850128549819352425633756740610096297207826518003706843410991750796068425446223747585295610593065300213363949) (66272005882125806898433248087402396403328218186054030738490166749725396687378289738315911487164869760633492648831048823545481048880312056179182852686705013555200) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (66272005882125806898433248087402396403328218186054030738490166749725396687378289738315911487164869760633492648831048823545481048880312056179182852686705013555200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (33136002941062903449216624043701198201664109093027015369245083374862698343689144869157955743582434880316746324415524411772740524440156028089591426343352506777600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (20603636719309143612364625517664682489850128549819352425633756740610096297207826518003706843410991750796068425446223747585295610593065300213363949 : Int) * (33136002941062903449216624043701198201664109093027015369245083374862698343689144869157955743582434880316746324415524411772740524440156028089591426343352506777600 : Int) = (20603636719309143612364625517664682489850128549819352425633756740610096297207826518003706843410991750796068425446223747585295610593065300213363949 : Int) * 1 * 66272005882125806898433248087402396403328218186054030738490166749725396687378289738315911487164869760633492648831048823545481048880312056179182852686705013555200 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogP6) / ((1 : Rat) - (q11EdgeS003G019082P00LogY ^ 2)))) = N3.frac (20603636719309143612364625517664682489850128549819352425633756740610096297207826518003706843410991750796068425446223747585295610593065300213363949) (33136002941062903449216624043701198201664109093027015369245083374862698343689144869157955743582434880316746324415524411772740524440156028089591426343352506777600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G019082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G019082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G019082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G019082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((625085418463 : Int) * 1099511627776 - (1250170836925 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G019082P00LogUp - q11EdgeS003G019082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1250170836925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1250170836925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1250170836925 : Int) = (1 : Int) * 1099511627776 * (1250170836925 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G019082P00LogUp - q11EdgeS003G019082P00LogDown) / q11EdgeS003G019082P00LogDown) = N3.frac (1) (1250170836925) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4640466732921873532054584316745192369342264931451453839574277906696711441087087202024668498199295197933599475898267597114491399919768754885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (33136002941062903449216624043701198201664109093027015369245083374862698343689144869157955743582434880316746324415524411772740524440156028089591426343352506777600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2551472226461843565589680051364992261528136400163080183431871419864427772464064154925162592255847485784389466979995379706501020381892014162898539828438143021875200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((595901382506286809233937636230558195632026903343710542082335280227052998924027254320370264575146240872611082021856293045739145627847161976 : Int) * 33136002941062903449216624043701198201664109093027015369245083374862698343689144869157955743582434880316746324415524411772740524440156028089591426343352506777600 - (20603636719309143612364625517664682489850128549819352425633756740610096297207826518003706843410991750796068425446223747585295610593065300213363949 : Int) * 4640466732921873532054584316745192369342264931451453839574277906696711441087087202024668498199295197933599475898267597114491399919768754885) * (2551472226461843565589680051364992261528136400163080183431871419864427772464064154925162592255847485784389466979995379706501020381892014162898539828438143021875200 : Int) = (327645022512134593451045273980482250102307743345023877866112312019730250873648535533748172121597798646858634543350314183291911872266830847255009443828856031499447 : Int) * 4640466732921873532054584316745192369342264931451453839574277906696711441087087202024668498199295197933599475898267597114491399919768754885 * 33136002941062903449216624043701198201664109093027015369245083374862698343689144869157955743582434880316746324415524411772740524440156028089591426343352506777600 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogP6) / ((1 : Rat) - (q11EdgeS003G019082P00LogY ^ 2))))) = N3.frac (327645022512134593451045273980482250102307743345023877866112312019730250873648535533748172121597798646858634543350314183291911872266830847255009443828856031499447) (2551472226461843565589680051364992261528136400163080183431871419864427772464064154925162592255847485784389466979995379706501020381892014162898539828438143021875200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G019082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2551472226461843565589680051364992261528136400163080183431871419864427772464064154925162592255847485784389466979995379706501020381892014162898539828438143021875200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (48665470628010627090257264163303227644503334048520663899075916669167094659119876001837970585934591022193707789993198007707615287435379298456164166039240704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((327645022512134593451045273980482250102307743345023877866112312019730250873648535533748172121597798646858634543350314183291911872266830847255009443828856031499447 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2551472226461843565589680051364992261528136400163080183431871419864427772464064154925162592255847485784389466979995379706501020381892014162898539828438143021875200) * (48665470628010627090257264163303227644503334048520663899075916669167094659119876001837970585934591022193707789993198007707615287435379298456164166039240704000000000000000000000 : Int) = (73714000370220201382835895239811118784897123458255212022149544349023039908192372029738316485112694351375705443789044951812194187925396141407983230760176841034373885428039866011 : Int) * 2551472226461843565589680051364992261528136400163080183431871419864427772464064154925162592255847485784389466979995379706501020381892014162898539828438143021875200 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogP6) / ((1 : Rat) - (q11EdgeS003G019082P00LogY ^ 2))))) + ((q11EdgeS003G019082P00LogK : Rat) * L2.lo)) = N3.frac (73714000370220201382835895239811118784897123458255212022149544349023039908192372029738316485112694351375705443789044951812194187925396141407983230760176841034373885428039866011) (48665470628010627090257264163303227644503334048520663899075916669167094659119876001837970585934591022193707789993198007707615287435379298456164166039240704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4640466732921873532054584316745192369342264931451453839574277906696711441087087202024668498199295197933599475898267597114491399919768754885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (33136002941062903449216624043701198201664109093027015369245083374862698343689144869157955743582434880316746324415524411772740524440156028089591426343352506777600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2551472226461843565589680051364992261528136400163080183431871419864427772464064154925162592255847485784389466979995379706501020381892014162898539828438143021875200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((595901382506286809233937636230558195632026903343710542082335280227052998924027254320370264575146240872611082021856293045739145627847161976 : Int) * 33136002941062903449216624043701198201664109093027015369245083374862698343689144869157955743582434880316746324415524411772740524440156028089591426343352506777600 + (20603636719309143612364625517664682489850128549819352425633756740610096297207826518003706843410991750796068425446223747585295610593065300213363949 : Int) * 4640466732921873532054584316745192369342264931451453839574277906696711441087087202024668498199295197933599475898267597114491399919768754885) * (2551472226461843565589680051364992261528136400163080183431871419864427772464064154925162592255847485784389466979995379706501020381892014162898539828438143021875200 : Int) = (327645022512137766411100047588598554254637463706127314785908984200003798472186589488577942126881571217712519836079936777829430590723958982779040775885088889547593 : Int) * 4640466732921873532054584316745192369342264931451453839574277906696711441087087202024668498199295197933599475898267597114491399919768754885 * 33136002941062903449216624043701198201664109093027015369245083374862698343689144869157955743582434880316746324415524411772740524440156028089591426343352506777600 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogP6) / ((1 : Rat) - (q11EdgeS003G019082P00LogY ^ 2))))) = N3.frac (327645022512137766411100047588598554254637463706127314785908984200003798472186589488577942126881571217712519836079936777829430590723958982779040775885088889547593) (2551472226461843565589680051364992261528136400163080183431871419864427772464064154925162592255847485784389466979995379706501020381892014162898539828438143021875200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2551472226461843565589680051364992261528136400163080183431871419864427772464064154925162592255847485784389466979995379706501020381892014162898539828438143021875200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1250170836925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2551472226461843565589680051364992261528136400163080183431871419864427772464064154925162592255847485784389466979995379706501020381892014162898539828438143021875200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((327645022512137766411100047588598554254637463706127314785908984200003798472186589488577942126881571217712519836079936777829430590723958982779040775885088889547593 : Int) * 1250170836925 + (1 : Int) * 2551472226461843565589680051364992261528136400163080183431871419864427772464064154925162592255847485784389466979995379706501020381892014162898539828438143021875200) * (2551472226461843565589680051364992261528136400163080183431871419864427772464064154925162592255847485784389466979995379706501020381892014162898539828438143021875200 : Int) = (327645022514178665263562169914944532860952482600622421951210915827792614259407347507672272517470611467057278391254301606352520464916675222684695951679133330221897 : Int) * 2551472226461843565589680051364992261528136400163080183431871419864427772464064154925162592255847485784389466979995379706501020381892014162898539828438143021875200 * 1250170836925 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogP6) / ((1 : Rat) - (q11EdgeS003G019082P00LogY ^ 2))))) + ((q11EdgeS003G019082P00LogUp - q11EdgeS003G019082P00LogDown) / q11EdgeS003G019082P00LogDown)) = N3.frac (327645022514178665263562169914944532860952482600622421951210915827792614259407347507672272517470611467057278391254301606352520464916675222684695951679133330221897) (2551472226461843565589680051364992261528136400163080183431871419864427772464064154925162592255847485784389466979995379706501020381892014162898539828438143021875200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G019082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2551472226461843565589680051364992261528136400163080183431871419864427772464064154925162592255847485784389466979995379706501020381892014162898539828438143021875200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (48665470628010627090257264163303227644503334048520663899075916669167094659119876001837970585934591022193707789993198007707615287435379298456164166039240704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((327645022514178665263562169914944532860952482600622421951210915827792614259407347507672272517470611467057278391254301606352520464916675222684695951679133330221897 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2551472226461843565589680051364992261528136400163080183431871419864427772464064154925162592255847485784389466979995379706501020381892014162898539828438143021875200) * (48665470628010627090257264163303227644503334048520663899075916669167094659119876001837970585934591022193707789993198007707615287435379298456164166039240704000000000000000000000 : Int) = (73714000370259188958702972883918669785298126329927432797909334323395684785676170148590034547338054098881827442240576979908000071840531241483565516614784639172958920364122253669 : Int) * 2551472226461843565589680051364992261528136400163080183431871419864427772464064154925162592255847485784389466979995379706501020381892014162898539828438143021875200 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogP6) / ((1 : Rat) - (q11EdgeS003G019082P00LogY ^ 2))))) + ((q11EdgeS003G019082P00LogUp - q11EdgeS003G019082P00LogDown) / q11EdgeS003G019082P00LogDown)) + ((q11EdgeS003G019082P00LogK : Rat) * L2.hi)) = N3.frac (73714000370259188958702972883918669785298126329927432797909334323395684785676170148590034547338054098881827442240576979908000071840531241483565516614784639172958920364122253669) (48665470628010627090257264163303227644503334048520663899075916669167094659119876001837970585934591022193707789993198007707615287435379298456164166039240704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (48665470628010627090257264163303227644503334048520663899075916669167094659119876001837970585934591022193707789993198007707615287435379298456164166039240704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1665439571240 : Int) * 48665470628010627090257264163303227644503334048520663899075916669167094659119876001837970585934591022193707789993198007707615287435379298456164166039240704000000000000000000000 ≤ (73714000370220201382835895239811118784897123458255212022149544349023039908192372029738316485112694351375705443789044951812194187925396141407983230760176841034373885428039866011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34647942638834512779788303596179617767474714952508783983409827783304323901154253273476590395220371448677631650468093022811297861515075950988265278406269375969839590775545921536 rfl
  have hInt114 : (73714000370220201382835895239811118784897123458255212022149544349023039908192372029738316485112694351375705443789044951812194187925396141407983230760176841034373885428039866011 : Int) * 1099511627776 < ((1665439571240 : Int)+1) * 48665470628010627090257264163303227644503334048520663899075916669167094659119876001837970585934591022193707789993198007707615287435379298456164166039240704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14017527989176114310468960567123609877028619096011879915666088885862770757965622728361380190714219573516076139525104984896317425920303347467898887632971328030160409224454078463 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogP6) / ((1 : Rat) - (q11EdgeS003G019082P00LogY ^ 2))))) + ((q11EdgeS003G019082P00LogK : Rat) * L2.lo))) = N3.frac (1665439571240) 1099511627776 := root129_rdn_cert (1665439571240 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (48665470628010627090257264163303227644503334048520663899075916669167094659119876001837970585934591022193707789993198007707615287435379298456164166039240704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1665439571242 : Int)-1) * 48665470628010627090257264163303227644503334048520663899075916669167094659119876001837970585934591022193707789993198007707615287435379298456164166039240704000000000000000000000 < (73714000370259188958702972883918669785298126329927432797909334323395684785676170148590034547338054098881827442240576979908000071840531241483565516614784639172958920364122253669 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28849765015474720770403654696720286298145285180480277974686004762736189967653615843264372736930335469170055513092988117152372301135836403562860513785883267935613761067778310143 rfl
  have hInt118 : (73714000370259188958702972883918669785298126329927432797909334323395684785676170148590034547338054098881827442240576979908000071840531241483565516614784639172958920364122253669 : Int) * 1099511627776 ≤ (1665439571242 : Int) * 48665470628010627090257264163303227644503334048520663899075916669167094659119876001837970585934591022193707789993198007707615287435379298456164166039240704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19815705612535906319853609466582941346358048868040385924389911906430904691466260158573597849004255553023652276900209890555242986299542894893303652253357436064386238932221689856 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogP6) / ((1 : Rat) - (q11EdgeS003G019082P00LogY ^ 2))))) + ((q11EdgeS003G019082P00LogUp - q11EdgeS003G019082P00LogDown) / q11EdgeS003G019082P00LogDown)) + ((q11EdgeS003G019082P00LogK : Rat) * L2.hi))) = N3.frac (1665439571242) 1099511627776 := root129_rup_cert (1665439571242 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G019082P00LogPositive.lo = N3.frac (208179946405) (137438953472) := rfl
  have hBridge121 : q11EdgeS003G019082P00LogPositive.hi = N3.frac (832719785621) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1665439571240 : Int) * 137438953472 = (208179946405 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogP6) / ((1 : Rat) - (q11EdgeS003G019082P00LogY ^ 2))))) + ((q11EdgeS003G019082P00LogK : Rat) * L2.lo))) = q11EdgeS003G019082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1665439571242 : Int) * 549755813888 = (832719785621 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G019082P00LogY * q11EdgeS003G019082P00LogP6) / ((1 : Rat) - (q11EdgeS003G019082P00LogY ^ 2))))) + ((q11EdgeS003G019082P00LogUp - q11EdgeS003G019082P00LogDown) / q11EdgeS003G019082P00LogDown)) + ((q11EdgeS003G019082P00LogK : Rat) * L2.hi))) = q11EdgeS003G019082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G019082P00LogValue : QI := ⟨((208179946405 : Rat) / 137438953472), ((832719785621 : Rat) / 549755813888)⟩
theorem q11EdgeS003G019082P00LogValue_exact : logI q11EdgeS003G019082P00LogArgument = q11EdgeS003G019082P00LogValue := by
  refine q11LogI082_exact q11EdgeS003G019082P00LogArgument q11EdgeS003G019082P00LogK q11EdgeS003G019082P00LogPositive q11EdgeS003G019082P00LogValue q11EdgeS003G019082P00LogK_exact q11EdgeS003G019082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P00LogArgument = N3.frac (7364881763420002547442842374081057922431761) (1619333313675035703899554933184694025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1619333313675035703899554933184694025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1619333313675035703899554933184694024999999 rfl
  have hInt7 : (0 : Int) * 1619333313675035703899554933184694025000000 < (7364881763420002547442842374081057922431761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7364881763420002547442842374081057922431760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G019082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G019082P00LogPositive.lo = N3.frac (208179946405) (137438953472) := rfl
  have hBridge10 : q11EdgeS003G019082P00LogPositive.hi = N3.frac (832719785621) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G019082P00LogValue.lo = N3.frac (208179946405) (137438953472) := rfl
  have hBridge12 : q11EdgeS003G019082P00LogValue.hi = N3.frac (832719785621) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (208179946405 : Int) * 137438953472 = (208179946405 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS003G019082P00LogPositive.lo = q11EdgeS003G019082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (832719785621 : Int) * 549755813888 = (832719785621 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G019082P00LogPositive.hi = q11EdgeS003G019082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G019082P00AtanMagnitude : Rat := ((895494460639710144477 : Rat) / 128101002725000000000)
def q11EdgeS003G019082P00AtanReduced : Rat := ((128101002725000000000 : Rat) / 895494460639710144477)
def q11EdgeS003G019082P00AtanRatio : Rat := ((-383090449739710144477 : Rat) / 3710078845283840577908)
def q11EdgeS003G019082P00AtanDown : Rat := ((-3547872747 : Rat) / 34359738368)
def q11EdgeS003G019082P00AtanUp : Rat := ((-113531927903 : Rat) / 1099511627776)
def q11EdgeS003G019082P00AtanIndex : Nat := 1
theorem q11EdgeS003G019082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G019082P00AtanArgument = q11EdgeS003G019082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G019082P00AtanArgument = N3.frac (895494460639710144477) (128101002725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (128101002725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128101002724999999999 rfl
  have hInt5 : (0 : Int) * 128101002725000000000 ≤ (895494460639710144477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 895494460639710144477 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G019082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G019082P00AtanMagnitude = N3.frac (895494460639710144477) (128101002725000000000) := rfl
  have hInt8 : (128101002725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (128101002725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (895494460639710144477 : Int) * 128101002725000000000 = (895494460639710144477 : Int) * 128101002725000000000 := rfl
  have hBridge11 : q11EdgeS003G019082P00AtanArgument = q11EdgeS003G019082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G019082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G019082P00AtanMagnitude = q11EdgeS003G019082P00AtanReduced := by
  have hBridge1 : q11EdgeS003G019082P00AtanMagnitude = N3.frac (895494460639710144477) (128101002725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (128101002725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128101002724999999999 rfl
  have hInt5 : (1 : Int) * 128101002725000000000 < (895494460639710144477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 767393457914710144476 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G019082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (128101002725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (895494460639710144477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (895494460639710144477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 128101002725000000000 * (895494460639710144477 : Int) = (128101002725000000000 : Int) * 1 * (895494460639710144477 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G019082P00AtanMagnitude) = N3.frac (128101002725000000000) (895494460639710144477) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G019082P00AtanReduced = N3.frac (128101002725000000000) (895494460639710144477) := rfl
  have hInt14 : (895494460639710144477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (895494460639710144477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (128101002725000000000 : Int) * 895494460639710144477 = (128101002725000000000 : Int) * 895494460639710144477 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G019082P00AtanMagnitude) = q11EdgeS003G019082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G019082P00AtanIndex_exact : atIdx q11EdgeS003G019082P00AtanReduced = q11EdgeS003G019082P00AtanIndex := by
  have hBridge1 : q11EdgeS003G019082P00AtanReduced = N3.frac (128101002725000000000) (895494460639710144477) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (895494460639710144477 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 895494460639710144476 rfl
  have hInt12 : (1 : Int) * 895494460639710144477 ≤ (128101002725000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129313561160289855523 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G019082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (895494460639710144477 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 895494460639710144476 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (128101002725000000000 : Int) * 8 < (3 : Int) * 895494460639710144477 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1661675360119130433430 rfl
  have hBridge25 : q11EdgeS003G019082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G019082P00AtanIndex]
theorem q11EdgeS003G019082P00AtanRatio_exact : (q11EdgeS003G019082P00AtanReduced - (q11EdgeS003G019082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G019082P00AtanReduced * ((q11EdgeS003G019082P00AtanIndex : Rat) / 4)) = q11EdgeS003G019082P00AtanRatio := by
  have hBridge1 : q11EdgeS003G019082P00AtanReduced = N3.frac (128101002725000000000) (895494460639710144477) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G019082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G019082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G019082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G019082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (895494460639710144477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3581977842558840577908 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((128101002725000000000 : Int) * 4 - (1 : Int) * 895494460639710144477) * (3581977842558840577908 : Int) = (-383090449739710144477 : Int) * 895494460639710144477 * 4 := rfl
  have hBridge16 : (q11EdgeS003G019082P00AtanReduced - ((q11EdgeS003G019082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-383090449739710144477) (3581977842558840577908) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (895494460639710144477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (895494460639710144477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (128101002725000000000 : Int) * (1 : Int) * (895494460639710144477 : Int) = (32025250681250000000 : Int) * 895494460639710144477 * 4 := rfl
  have hBridge22 : (q11EdgeS003G019082P00AtanReduced * ((q11EdgeS003G019082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (32025250681250000000) (895494460639710144477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (895494460639710144477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (895494460639710144477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 895494460639710144477 + (32025250681250000000 : Int) * 1) * (895494460639710144477 : Int) = (927519711320960144477 : Int) * 1 * 895494460639710144477 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G019082P00AtanReduced * ((q11EdgeS003G019082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (927519711320960144477) (895494460639710144477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3581977842558840577908 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (895494460639710144477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3710078845283840577908 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (927519711320960144477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-383090449739710144477 : Int) * 895494460639710144477 * (3710078845283840577908 : Int) = (-383090449739710144477 : Int) * 3581977842558840577908 * (927519711320960144477 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G019082P00AtanReduced - ((q11EdgeS003G019082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G019082P00AtanReduced * ((q11EdgeS003G019082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-383090449739710144477) (3710078845283840577908) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G019082P00AtanRatio = N3.frac (-383090449739710144477) (3710078845283840577908) := rfl
  have hInt35 : (3710078845283840577908 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3710078845283840577908 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-383090449739710144477 : Int) * 3710078845283840577908 = (-383090449739710144477 : Int) * 3710078845283840577908 := rfl
  have hBridge38 : ((q11EdgeS003G019082P00AtanReduced - ((q11EdgeS003G019082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G019082P00AtanReduced * ((q11EdgeS003G019082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G019082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G019082P00AtanDown_exact : rdn q11EdgeS003G019082P00AtanRatio = q11EdgeS003G019082P00AtanDown := by
  have hBridge1 : q11EdgeS003G019082P00AtanRatio = N3.frac (-383090449739710144477) (3710078845283840577908) := rfl
  have hInt2 : 0 < (3710078845283840577908 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-113531927904 : Int) * 3710078845283840577908 ≤ (-383090449739710144477 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2171942446954344951680 rfl
  have hInt4 : (-383090449739710144477 : Int) * 1099511627776 < ((-113531927904 : Int)+1) * 3710078845283840577908 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1538136398329495626227 rfl
  have hBridge5 : (rdn q11EdgeS003G019082P00AtanRatio) = N3.frac (-113531927904) 1099511627776 := root129_rdn_cert (-113531927904 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G019082P00AtanDown = N3.frac (-3547872747) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-113531927904 : Int) * 34359738368 = (-3547872747 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G019082P00AtanRatio) = q11EdgeS003G019082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G019082P00AtanUp_exact : rup q11EdgeS003G019082P00AtanRatio = q11EdgeS003G019082P00AtanUp := by
  have hBridge1 : q11EdgeS003G019082P00AtanRatio = N3.frac (-383090449739710144477) (3710078845283840577908) := rfl
  have hInt2 : 0 < (3710078845283840577908 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-113531927903 : Int)-1) * 3710078845283840577908 < (-383090449739710144477 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2171942446954344951679 rfl
  have hInt4 : (-383090449739710144477 : Int) * 1099511627776 ≤ (-113531927903 : Int) * 3710078845283840577908 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1538136398329495626228 rfl
  have hBridge5 : (rup q11EdgeS003G019082P00AtanRatio) = N3.frac (-113531927903) 1099511627776 := root129_rup_cert (-113531927903 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G019082P00AtanUp = N3.frac (-113531927903) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-113531927903 : Int) * 1099511627776 = (-113531927903 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G019082P00AtanRatio) = q11EdgeS003G019082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G019082P00AtanH0 : Rat := ((879878736262162081351997931086690225135499986876201126620224961412259896947305472400245725210634791616865173 : Rat) / (385 * 2 ^ 350))
def q11EdgeS003G019082P00AtanH1 : Rat := ((743179045504669253099542162935695880764847002488839688375215795420567832702380233375689 : Rat) / (1155 * 2 ^ 280))
def q11EdgeS003G019082P00AtanH2 : Rat := ((125746847749644752400382002213999990468886098116571509222849134373 : Rat) / (385 * 2 ^ 210))
def q11EdgeS003G019082P00AtanH3 : Rat := ((15205730903313238383740198223259671202602455 : Rat) / (77 * 2 ^ 140))
def q11EdgeS003G019082P00AtanH4 : Rat := ((12873221218631376403583 : Rat) / (99 * 2 ^ 70))
def q11EdgeS003G019082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G019082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G019082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G019082P00AtanP1 : Rat := ((12587401028905326009 : Rat) / (1 * 2 ^ 70))
def q11EdgeS003G019082P00AtanP2 : Rat := ((158442664662486859857543089686571868081 : Rat) / (1 * 2 ^ 140))
def q11EdgeS003G019082P00AtanP3 : Rat := ((1994381360195088638061544381524822724010132957489446218729 : Rat) / (1 * 2 ^ 210))
def q11EdgeS003G019082P00AtanP4 : Rat := ((25104077985349262320536414733370681235025148962679937778743414458234066622561 : Rat) / (1 * 2 ^ 280))
def q11EdgeS003G019082P00AtanP5 : Rat := ((315995097062504848204662740454009769972547147618807091556144409713403653715950764115951259489049 : Rat) / (1 * 2 ^ 350))
def q11EdgeS003G019082P00AtanP6 : Rat := ((3977557009893611886633520871352377899280715010811694285105570740082372154036611231855190119807944704334116110375441 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS003G019082P00AtanH6_exact : hsum (-q11EdgeS003G019082P00AtanDown ^ 2) 6 0 = q11EdgeS003G019082P00AtanH6 := by
  have hBridge1 : q11EdgeS003G019082P00AtanDown = N3.frac (-3547872747) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3547872747 : Int) * (-3547872747 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (12587401028905326009 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G019082P00AtanDown * q11EdgeS003G019082P00AtanDown) = N3.frac (12587401028905326009) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P00AtanDown ^ 2) = (q11EdgeS003G019082P00AtanDown * q11EdgeS003G019082P00AtanDown) := pow_two q11EdgeS003G019082P00AtanDown
  have hBridge8 : (q11EdgeS003G019082P00AtanDown ^ 2) = N3.frac (12587401028905326009) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P00AtanDown ^ 2)) = N3.frac (-12587401028905326009) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12587401028905326009) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G019082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G019082P00AtanH5_exact : hsum (-q11EdgeS003G019082P00AtanDown ^ 2) 5 1 = q11EdgeS003G019082P00AtanH5 := by
  have hBridge1 : q11EdgeS003G019082P00AtanDown = N3.frac (-3547872747) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3547872747 : Int) * (-3547872747 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (12587401028905326009 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G019082P00AtanDown * q11EdgeS003G019082P00AtanDown) = N3.frac (12587401028905326009) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P00AtanDown ^ 2) = (q11EdgeS003G019082P00AtanDown * q11EdgeS003G019082P00AtanDown) := pow_two q11EdgeS003G019082P00AtanDown
  have hBridge8 : (q11EdgeS003G019082P00AtanDown ^ 2) = N3.frac (12587401028905326009) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P00AtanDown ^ 2)) = N3.frac (-12587401028905326009) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12587401028905326009) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12587401028905326009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P00AtanDown ^ 2)) * q11EdgeS003G019082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G019082P00AtanDown ^ 2)) * q11EdgeS003G019082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G019082P00AtanDown ^ 2)) * q11EdgeS003G019082P00AtanH6)) = q11EdgeS003G019082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P00AtanDown ^ 2) 5 0 q11EdgeS003G019082P00AtanH6 q11EdgeS003G019082P00AtanH5 q11EdgeS003G019082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e3da70dd84f33807 : q11EdgeS003G019082P00AtanH4 = N3.frac (12873221218631376403583) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS003G019082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P00AtanH4_exact : hsum (-q11EdgeS003G019082P00AtanDown ^ 2) 4 2 = q11EdgeS003G019082P00AtanH4 := by
  have hBridge1 : q11EdgeS003G019082P00AtanDown = N3.frac (-3547872747) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3547872747 : Int) * (-3547872747 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (12587401028905326009 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G019082P00AtanDown * q11EdgeS003G019082P00AtanDown) = N3.frac (12587401028905326009) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P00AtanDown ^ 2) = (q11EdgeS003G019082P00AtanDown * q11EdgeS003G019082P00AtanDown) := pow_two q11EdgeS003G019082P00AtanDown
  have hBridge8 : (q11EdgeS003G019082P00AtanDown ^ 2) = N3.frac (12587401028905326009) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P00AtanDown ^ 2)) = N3.frac (-12587401028905326009) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12587401028905326009) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P00AtanH4 = N3.frac (12873221218631376403583) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_e3da70dd84f33807
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12587401028905326009 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-12587401028905326009 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P00AtanDown ^ 2)) * q11EdgeS003G019082P00AtanH5) = N3.frac (-12587401028905326009) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-12587401028905326009 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12873221218631376403583 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G019082P00AtanDown ^ 2)) * q11EdgeS003G019082P00AtanH5)) = N3.frac (12873221218631376403583) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12873221218631376403583 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12873221218631376403583 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G019082P00AtanDown ^ 2)) * q11EdgeS003G019082P00AtanH5)) = q11EdgeS003G019082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P00AtanDown ^ 2) 4 1 q11EdgeS003G019082P00AtanH5 q11EdgeS003G019082P00AtanH4 q11EdgeS003G019082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8e71450ab850f9dc : q11EdgeS003G019082P00AtanH3 = N3.frac (15205730903313238383740198223259671202602455) (((77 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS003G019082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P00AtanH3_exact : hsum (-q11EdgeS003G019082P00AtanDown ^ 2) 3 3 = q11EdgeS003G019082P00AtanH3 := by
  have hBridge1 : q11EdgeS003G019082P00AtanDown = N3.frac (-3547872747) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3547872747 : Int) * (-3547872747 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (12587401028905326009 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G019082P00AtanDown * q11EdgeS003G019082P00AtanDown) = N3.frac (12587401028905326009) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P00AtanDown ^ 2) = (q11EdgeS003G019082P00AtanDown * q11EdgeS003G019082P00AtanDown) := pow_two q11EdgeS003G019082P00AtanDown
  have hBridge8 : (q11EdgeS003G019082P00AtanDown ^ 2) = N3.frac (12587401028905326009) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P00AtanDown ^ 2)) = N3.frac (-12587401028905326009) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12587401028905326009) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P00AtanH3 = N3.frac (15205730903313238383740198223259671202602455) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_8e71450ab850f9dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P00AtanH4 = N3.frac (12873221218631376403583) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_e3da70dd84f33807
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12587401028905326009 : Int) * (12873221218631376403583 : Int) * (((11 * 2 ^ 140 : Nat) : Int) : Int) = (-18004488668080718009372584169439618965583 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P00AtanDown ^ 2)) * q11EdgeS003G019082P00AtanH4) = N3.frac (-18004488668080718009372584169439618965583) (((11 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 140 : Nat) : Int) + (-18004488668080718009372584169439618965583 : Int) * 7) * (((77 * 2 ^ 140 : Nat) : Int) : Int) = (15205730903313238383740198223259671202602455 : Int) * 7 * ((11 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G019082P00AtanDown ^ 2)) * q11EdgeS003G019082P00AtanH4)) = N3.frac (15205730903313238383740198223259671202602455) (((77 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15205730903313238383740198223259671202602455 : Int) * ((77 * 2 ^ 140 : Nat) : Int) = (15205730903313238383740198223259671202602455 : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G019082P00AtanDown ^ 2)) * q11EdgeS003G019082P00AtanH4)) = q11EdgeS003G019082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P00AtanDown ^ 2) 3 2 q11EdgeS003G019082P00AtanH4 q11EdgeS003G019082P00AtanH3 q11EdgeS003G019082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_60e14f678021c274 : q11EdgeS003G019082P00AtanH2 = N3.frac (125746847749644752400382002213999990468886098116571509222849134373) (((385 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS003G019082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P00AtanH2_exact : hsum (-q11EdgeS003G019082P00AtanDown ^ 2) 2 4 = q11EdgeS003G019082P00AtanH2 := by
  have hBridge1 : q11EdgeS003G019082P00AtanDown = N3.frac (-3547872747) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3547872747 : Int) * (-3547872747 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (12587401028905326009 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G019082P00AtanDown * q11EdgeS003G019082P00AtanDown) = N3.frac (12587401028905326009) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P00AtanDown ^ 2) = (q11EdgeS003G019082P00AtanDown * q11EdgeS003G019082P00AtanDown) := pow_two q11EdgeS003G019082P00AtanDown
  have hBridge8 : (q11EdgeS003G019082P00AtanDown ^ 2) = N3.frac (12587401028905326009) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P00AtanDown ^ 2)) = N3.frac (-12587401028905326009) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12587401028905326009) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P00AtanH2 = N3.frac (125746847749644752400382002213999990468886098116571509222849134373) (((385 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_60e14f678021c274
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P00AtanH3 = N3.frac (15205730903313238383740198223259671202602455) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_8e71450ab850f9dc
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-12587401028905326009 : Int) * (15205730903313238383740198223259671202602455 : Int) * (((77 * 2 ^ 210 : Nat) : Int) : Int) = (-191400632817622569110124968583199682956912707442828050998752095 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P00AtanDown ^ 2)) * q11EdgeS003G019082P00AtanH3) = N3.frac (-191400632817622569110124968583199682956912707442828050998752095) (((77 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 210 : Nat) : Int) + (-191400632817622569110124968583199682956912707442828050998752095 : Int) * 5) * (((385 * 2 ^ 210 : Nat) : Int) : Int) = (125746847749644752400382002213999990468886098116571509222849134373 : Int) * 5 * ((77 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G019082P00AtanDown ^ 2)) * q11EdgeS003G019082P00AtanH3)) = N3.frac (125746847749644752400382002213999990468886098116571509222849134373) (((385 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (125746847749644752400382002213999990468886098116571509222849134373 : Int) * ((385 * 2 ^ 210 : Nat) : Int) = (125746847749644752400382002213999990468886098116571509222849134373 : Int) * ((385 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G019082P00AtanDown ^ 2)) * q11EdgeS003G019082P00AtanH3)) = q11EdgeS003G019082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P00AtanDown ^ 2) 2 3 q11EdgeS003G019082P00AtanH3 q11EdgeS003G019082P00AtanH2 q11EdgeS003G019082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_794e0c1366d6917d : q11EdgeS003G019082P00AtanH1 = N3.frac (743179045504669253099542162935695880764847002488839688375215795420567832702380233375689) (((1155 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS003G019082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P00AtanH1_exact : hsum (-q11EdgeS003G019082P00AtanDown ^ 2) 1 5 = q11EdgeS003G019082P00AtanH1 := by
  have hBridge1 : q11EdgeS003G019082P00AtanDown = N3.frac (-3547872747) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3547872747 : Int) * (-3547872747 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (12587401028905326009 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G019082P00AtanDown * q11EdgeS003G019082P00AtanDown) = N3.frac (12587401028905326009) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P00AtanDown ^ 2) = (q11EdgeS003G019082P00AtanDown * q11EdgeS003G019082P00AtanDown) := pow_two q11EdgeS003G019082P00AtanDown
  have hBridge8 : (q11EdgeS003G019082P00AtanDown ^ 2) = N3.frac (12587401028905326009) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P00AtanDown ^ 2)) = N3.frac (-12587401028905326009) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12587401028905326009) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P00AtanH1 = N3.frac (743179045504669253099542162935695880764847002488839688375215795420567832702380233375689) (((1155 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_794e0c1366d6917d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P00AtanH2 = N3.frac (125746847749644752400382002213999990468886098116571509222849134373) (((385 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_60e14f678021c274
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-12587401028905326009 : Int) * (125746847749644752400382002213999990468886098116571509222849134373 : Int) * (((385 * 2 ^ 280 : Nat) : Int) : Int) = (-1582826000745479734816890397119632764159876848744675768910660776303439033875012807357 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((385 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P00AtanDown ^ 2)) * q11EdgeS003G019082P00AtanH2) = N3.frac (-1582826000745479734816890397119632764159876848744675768910660776303439033875012807357) (((385 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 280 : Nat) : Int) + (-1582826000745479734816890397119632764159876848744675768910660776303439033875012807357 : Int) * 3) * (((1155 * 2 ^ 280 : Nat) : Int) : Int) = (743179045504669253099542162935695880764847002488839688375215795420567832702380233375689 : Int) * 3 * ((385 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G019082P00AtanDown ^ 2)) * q11EdgeS003G019082P00AtanH2)) = N3.frac (743179045504669253099542162935695880764847002488839688375215795420567832702380233375689) (((1155 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (743179045504669253099542162935695880764847002488839688375215795420567832702380233375689 : Int) * ((1155 * 2 ^ 280 : Nat) : Int) = (743179045504669253099542162935695880764847002488839688375215795420567832702380233375689 : Int) * ((1155 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G019082P00AtanDown ^ 2)) * q11EdgeS003G019082P00AtanH2)) = q11EdgeS003G019082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P00AtanDown ^ 2) 1 4 q11EdgeS003G019082P00AtanH2 q11EdgeS003G019082P00AtanH1 q11EdgeS003G019082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c7109741040ee991 : q11EdgeS003G019082P00AtanH0 = N3.frac (879878736262162081351997931086690225135499986876201126620224961412259896947305472400245725210634791616865173) (((385 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS003G019082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P00AtanH0_exact : hsum (-q11EdgeS003G019082P00AtanDown ^ 2) 0 6 = q11EdgeS003G019082P00AtanH0 := by
  have hBridge1 : q11EdgeS003G019082P00AtanDown = N3.frac (-3547872747) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3547872747 : Int) * (-3547872747 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (12587401028905326009 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G019082P00AtanDown * q11EdgeS003G019082P00AtanDown) = N3.frac (12587401028905326009) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P00AtanDown ^ 2) = (q11EdgeS003G019082P00AtanDown * q11EdgeS003G019082P00AtanDown) := pow_two q11EdgeS003G019082P00AtanDown
  have hBridge8 : (q11EdgeS003G019082P00AtanDown ^ 2) = N3.frac (12587401028905326009) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P00AtanDown ^ 2)) = N3.frac (-12587401028905326009) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12587401028905326009) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P00AtanH0 = N3.frac (879878736262162081351997931086690225135499986876201126620224961412259896947305472400245725210634791616865173) (((385 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_c7109741040ee991
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P00AtanH1 = N3.frac (743179045504669253099542162935695880764847002488839688375215795420567832702380233375689) (((1155 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_794e0c1366d6917d
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-12587401028905326009 : Int) * (743179045504669253099542162935695880764847002488839688375215795420567832702380233375689 : Int) * (((385 * 2 ^ 350 : Nat) : Int) : Int) = (-3118230894015450618168113604613247071177533953587106018746741751705410346761178706711417736763597706665067 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1155 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P00AtanDown ^ 2)) * q11EdgeS003G019082P00AtanH1) = N3.frac (-3118230894015450618168113604613247071177533953587106018746741751705410346761178706711417736763597706665067) (((385 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 350 : Nat) : Int) + (-3118230894015450618168113604613247071177533953587106018746741751705410346761178706711417736763597706665067 : Int) * 1) * (((385 * 2 ^ 350 : Nat) : Int) : Int) = (879878736262162081351997931086690225135499986876201126620224961412259896947305472400245725210634791616865173 : Int) * 1 * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G019082P00AtanDown ^ 2)) * q11EdgeS003G019082P00AtanH1)) = N3.frac (879878736262162081351997931086690225135499986876201126620224961412259896947305472400245725210634791616865173) (((385 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (879878736262162081351997931086690225135499986876201126620224961412259896947305472400245725210634791616865173 : Int) * ((385 * 2 ^ 350 : Nat) : Int) = (879878736262162081351997931086690225135499986876201126620224961412259896947305472400245725210634791616865173 : Int) * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G019082P00AtanDown ^ 2)) * q11EdgeS003G019082P00AtanH1)) = q11EdgeS003G019082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P00AtanDown ^ 2) 0 5 q11EdgeS003G019082P00AtanH1 q11EdgeS003G019082P00AtanH0 q11EdgeS003G019082P00AtanH1_exact hBridge33
theorem q11EdgeS003G019082P00AtanP0_exact : (q11EdgeS003G019082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G019082P00AtanP0 := by
  have hBridge1 : q11EdgeS003G019082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G019082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a2833d7152b02cf1 : q11EdgeS003G019082P00AtanP1 = N3.frac (12587401028905326009) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS003G019082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P00AtanP1_exact : (q11EdgeS003G019082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G019082P00AtanP1 := by
  have hBridge1 : q11EdgeS003G019082P00AtanP1 = N3.frac (12587401028905326009) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_a2833d7152b02cf1
  have hBridge2 : q11EdgeS003G019082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G019082P00AtanDown = N3.frac (-3547872747) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3547872747 : Int) * (-3547872747 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (12587401028905326009 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G019082P00AtanDown * q11EdgeS003G019082P00AtanDown) = N3.frac (12587401028905326009) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P00AtanDown ^ 2) = (q11EdgeS003G019082P00AtanDown * q11EdgeS003G019082P00AtanDown) := pow_two q11EdgeS003G019082P00AtanDown
  have hBridge10 : (q11EdgeS003G019082P00AtanDown ^ 2) = N3.frac (12587401028905326009) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12587401028905326009 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (12587401028905326009 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P00AtanP0 * (q11EdgeS003G019082P00AtanDown ^ 2)) = N3.frac (12587401028905326009) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12587401028905326009 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (12587401028905326009 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P00AtanP0 * (q11EdgeS003G019082P00AtanDown ^ 2)) = q11EdgeS003G019082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P00AtanDown ^ 2) 0 q11EdgeS003G019082P00AtanP0 q11EdgeS003G019082P00AtanP1 q11EdgeS003G019082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4aaac7bad0978ae2 : q11EdgeS003G019082P00AtanP2 = N3.frac (158442664662486859857543089686571868081) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS003G019082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P00AtanP2_exact : (q11EdgeS003G019082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G019082P00AtanP2 := by
  have hBridge1 : q11EdgeS003G019082P00AtanP2 = N3.frac (158442664662486859857543089686571868081) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_4aaac7bad0978ae2
  have hBridge2 : q11EdgeS003G019082P00AtanP1 = N3.frac (12587401028905326009) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_a2833d7152b02cf1
  have hBridge3 : q11EdgeS003G019082P00AtanDown = N3.frac (-3547872747) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3547872747 : Int) * (-3547872747 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (12587401028905326009 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G019082P00AtanDown * q11EdgeS003G019082P00AtanDown) = N3.frac (12587401028905326009) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P00AtanDown ^ 2) = (q11EdgeS003G019082P00AtanDown * q11EdgeS003G019082P00AtanDown) := pow_two q11EdgeS003G019082P00AtanDown
  have hBridge10 : (q11EdgeS003G019082P00AtanDown ^ 2) = N3.frac (12587401028905326009) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12587401028905326009 : Int) * (12587401028905326009 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (158442664662486859857543089686571868081 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P00AtanP1 * (q11EdgeS003G019082P00AtanDown ^ 2)) = N3.frac (158442664662486859857543089686571868081) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (158442664662486859857543089686571868081 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (158442664662486859857543089686571868081 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P00AtanP1 * (q11EdgeS003G019082P00AtanDown ^ 2)) = q11EdgeS003G019082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P00AtanDown ^ 2) 1 q11EdgeS003G019082P00AtanP1 q11EdgeS003G019082P00AtanP2 q11EdgeS003G019082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2c3f669725a95eba : q11EdgeS003G019082P00AtanP3 = N3.frac (1994381360195088638061544381524822724010132957489446218729) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS003G019082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P00AtanP3_exact : (q11EdgeS003G019082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G019082P00AtanP3 := by
  have hBridge1 : q11EdgeS003G019082P00AtanP3 = N3.frac (1994381360195088638061544381524822724010132957489446218729) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_2c3f669725a95eba
  have hBridge2 : q11EdgeS003G019082P00AtanP2 = N3.frac (158442664662486859857543089686571868081) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_4aaac7bad0978ae2
  have hBridge3 : q11EdgeS003G019082P00AtanDown = N3.frac (-3547872747) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3547872747 : Int) * (-3547872747 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (12587401028905326009 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G019082P00AtanDown * q11EdgeS003G019082P00AtanDown) = N3.frac (12587401028905326009) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P00AtanDown ^ 2) = (q11EdgeS003G019082P00AtanDown * q11EdgeS003G019082P00AtanDown) := pow_two q11EdgeS003G019082P00AtanDown
  have hBridge10 : (q11EdgeS003G019082P00AtanDown ^ 2) = N3.frac (12587401028905326009) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (158442664662486859857543089686571868081 : Int) * (12587401028905326009 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (1994381360195088638061544381524822724010132957489446218729 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P00AtanP2 * (q11EdgeS003G019082P00AtanDown ^ 2)) = N3.frac (1994381360195088638061544381524822724010132957489446218729) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1994381360195088638061544381524822724010132957489446218729 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (1994381360195088638061544381524822724010132957489446218729 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P00AtanP2 * (q11EdgeS003G019082P00AtanDown ^ 2)) = q11EdgeS003G019082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P00AtanDown ^ 2) 2 q11EdgeS003G019082P00AtanP2 q11EdgeS003G019082P00AtanP3 q11EdgeS003G019082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_454658c8f1dcd8c6 : q11EdgeS003G019082P00AtanP4 = N3.frac (25104077985349262320536414733370681235025148962679937778743414458234066622561) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS003G019082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P00AtanP4_exact : (q11EdgeS003G019082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G019082P00AtanP4 := by
  have hBridge1 : q11EdgeS003G019082P00AtanP4 = N3.frac (25104077985349262320536414733370681235025148962679937778743414458234066622561) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_454658c8f1dcd8c6
  have hBridge2 : q11EdgeS003G019082P00AtanP3 = N3.frac (1994381360195088638061544381524822724010132957489446218729) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_2c3f669725a95eba
  have hBridge3 : q11EdgeS003G019082P00AtanDown = N3.frac (-3547872747) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3547872747 : Int) * (-3547872747 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (12587401028905326009 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G019082P00AtanDown * q11EdgeS003G019082P00AtanDown) = N3.frac (12587401028905326009) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P00AtanDown ^ 2) = (q11EdgeS003G019082P00AtanDown * q11EdgeS003G019082P00AtanDown) := pow_two q11EdgeS003G019082P00AtanDown
  have hBridge10 : (q11EdgeS003G019082P00AtanDown ^ 2) = N3.frac (12587401028905326009) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1994381360195088638061544381524822724010132957489446218729 : Int) * (12587401028905326009 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (25104077985349262320536414733370681235025148962679937778743414458234066622561 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P00AtanP3 * (q11EdgeS003G019082P00AtanDown ^ 2)) = N3.frac (25104077985349262320536414733370681235025148962679937778743414458234066622561) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25104077985349262320536414733370681235025148962679937778743414458234066622561 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (25104077985349262320536414733370681235025148962679937778743414458234066622561 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P00AtanP3 * (q11EdgeS003G019082P00AtanDown ^ 2)) = q11EdgeS003G019082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P00AtanDown ^ 2) 3 q11EdgeS003G019082P00AtanP3 q11EdgeS003G019082P00AtanP4 q11EdgeS003G019082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c1061523979ff309 : q11EdgeS003G019082P00AtanP5 = N3.frac (315995097062504848204662740454009769972547147618807091556144409713403653715950764115951259489049) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS003G019082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P00AtanP5_exact : (q11EdgeS003G019082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G019082P00AtanP5 := by
  have hBridge1 : q11EdgeS003G019082P00AtanP5 = N3.frac (315995097062504848204662740454009769972547147618807091556144409713403653715950764115951259489049) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_c1061523979ff309
  have hBridge2 : q11EdgeS003G019082P00AtanP4 = N3.frac (25104077985349262320536414733370681235025148962679937778743414458234066622561) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_454658c8f1dcd8c6
  have hBridge3 : q11EdgeS003G019082P00AtanDown = N3.frac (-3547872747) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3547872747 : Int) * (-3547872747 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (12587401028905326009 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G019082P00AtanDown * q11EdgeS003G019082P00AtanDown) = N3.frac (12587401028905326009) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P00AtanDown ^ 2) = (q11EdgeS003G019082P00AtanDown * q11EdgeS003G019082P00AtanDown) := pow_two q11EdgeS003G019082P00AtanDown
  have hBridge10 : (q11EdgeS003G019082P00AtanDown ^ 2) = N3.frac (12587401028905326009) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25104077985349262320536414733370681235025148962679937778743414458234066622561 : Int) * (12587401028905326009 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (315995097062504848204662740454009769972547147618807091556144409713403653715950764115951259489049 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P00AtanP4 * (q11EdgeS003G019082P00AtanDown ^ 2)) = N3.frac (315995097062504848204662740454009769972547147618807091556144409713403653715950764115951259489049) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (315995097062504848204662740454009769972547147618807091556144409713403653715950764115951259489049 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (315995097062504848204662740454009769972547147618807091556144409713403653715950764115951259489049 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P00AtanP4 * (q11EdgeS003G019082P00AtanDown ^ 2)) = q11EdgeS003G019082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P00AtanDown ^ 2) 4 q11EdgeS003G019082P00AtanP4 q11EdgeS003G019082P00AtanP5 q11EdgeS003G019082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bb9ca2603d93f5c7 : q11EdgeS003G019082P00AtanP6 = N3.frac (3977557009893611886633520871352377899280715010811694285105570740082372154036611231855190119807944704334116110375441) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS003G019082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P00AtanP6_exact : (q11EdgeS003G019082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G019082P00AtanP6 := by
  have hBridge1 : q11EdgeS003G019082P00AtanP6 = N3.frac (3977557009893611886633520871352377899280715010811694285105570740082372154036611231855190119807944704334116110375441) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_bb9ca2603d93f5c7
  have hBridge2 : q11EdgeS003G019082P00AtanP5 = N3.frac (315995097062504848204662740454009769972547147618807091556144409713403653715950764115951259489049) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_c1061523979ff309
  have hBridge3 : q11EdgeS003G019082P00AtanDown = N3.frac (-3547872747) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3547872747 : Int) * (-3547872747 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (12587401028905326009 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G019082P00AtanDown * q11EdgeS003G019082P00AtanDown) = N3.frac (12587401028905326009) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P00AtanDown ^ 2) = (q11EdgeS003G019082P00AtanDown * q11EdgeS003G019082P00AtanDown) := pow_two q11EdgeS003G019082P00AtanDown
  have hBridge10 : (q11EdgeS003G019082P00AtanDown ^ 2) = N3.frac (12587401028905326009) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (315995097062504848204662740454009769972547147618807091556144409713403653715950764115951259489049 : Int) * (12587401028905326009 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (3977557009893611886633520871352377899280715010811694285105570740082372154036611231855190119807944704334116110375441 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P00AtanP5 * (q11EdgeS003G019082P00AtanDown ^ 2)) = N3.frac (3977557009893611886633520871352377899280715010811694285105570740082372154036611231855190119807944704334116110375441) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3977557009893611886633520871352377899280715010811694285105570740082372154036611231855190119807944704334116110375441 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (3977557009893611886633520871352377899280715010811694285105570740082372154036611231855190119807944704334116110375441 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P00AtanP5 * (q11EdgeS003G019082P00AtanDown ^ 2)) = q11EdgeS003G019082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P00AtanDown ^ 2) 5 q11EdgeS003G019082P00AtanP5 q11EdgeS003G019082P00AtanP6 q11EdgeS003G019082P00AtanP5_exact hBridge19
def q11EdgeS003G019082P00AtanSeries : QI := ⟨((-47910853278133568514821430991041515657807211506951333980366001022282688790759052664456119337437723572948726004209092991840063257741568336667 : Rat) / (5005 * 2 ^ 455)), ((-47910853277699203482067065055272834246716479436167137371310823784172844675670560809459166838995379849169667694768577870603994596759784824037 : Rat) / (5005 * 2 ^ 455))⟩
def q11EdgeS003G019082P00AtanShifted : QI := ⟨((6309651533122329416868130438757336964887751784998917446193732847975988590644815564350629664487618953871221988837845933491904202433679398925226233250018773 : Rat) / (477313995361328125 * 2 ^ 455)), ((6309651533163753694525224426835850740504757102625387922232838343498610794411253058380926181432149270698847299630677936371787249982494195477186149782030891 : Rat) / (477313995361328125 * 2 ^ 455))⟩
def q11EdgeS003G019082P00AtanPositive : QI := ⟨((63444823191819383156638662633296658534474015502527069028975129394377716102587359364946271126374641540464421342142426162762185387555149993607156048759977429 : Rat) / (477313995361328125 * 2 ^ 455)), ((63444823191860807434517792010480367164046060228019717647985424770896433697693448863792186517648246357185087803376077663056107523277753988191180215850535467 : Rat) / (477313995361328125 * 2 ^ 455))⟩
def q11EdgeS003G019082P00AtanValue : QI := ⟨((1570882936785 : Rat) / 1099511627776), ((392720734197 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_d1055dda9b7bcd29 : q11EdgeS003G019082P00AtanSeries.lo = N3.frac (-47910853278133568514821430991041515657807211506951333980366001022282688790759052664456119337437723572948726004209092991840063257741568336667) (((5005 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G019082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f6c55701c018287d : q11EdgeS003G019082P00AtanSeries.hi = N3.frac (-47910853277699203482067065055272834246716479436167137371310823784172844675670560809459166838995379849169667694768577870603994596759784824037) (((5005 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G019082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P00AtanSeries_exact : atser q11EdgeS003G019082P00AtanRatio = q11EdgeS003G019082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G019082P00AtanRatio q11EdgeS003G019082P00AtanDown q11EdgeS003G019082P00AtanUp q11EdgeS003G019082P00AtanH0 q11EdgeS003G019082P00AtanP6 q11EdgeS003G019082P00AtanSeries
    q11EdgeS003G019082P00AtanDown_exact q11EdgeS003G019082P00AtanUp_exact q11EdgeS003G019082P00AtanH0_exact q11EdgeS003G019082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P00AtanDown = N3.frac (-3547872747) (34359738368) := rfl
  have hBridge5 : q11EdgeS003G019082P00AtanUp = N3.frac (-113531927903) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G019082P00AtanH0 = N3.frac (879878736262162081351997931086690225135499986876201126620224961412259896947305472400245725210634791616865173) (((385 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_c7109741040ee991
  have hBridge7 : q11EdgeS003G019082P00AtanP6 = N3.frac (3977557009893611886633520871352377899280715010811694285105570740082372154036611231855190119807944704334116110375441) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_bb9ca2603d93f5c7
  have hInt8 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-3547872747 : Int) * 1 < (0 : Int) * 34359738368 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3547872746 rfl
  have hBridge11 : q11EdgeS003G019082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-3547872747 : Int) * (879878736262162081351997931086690225135499986876201126620224961412259896947305472400245725210634791616865173 : Int) * (((385 * 2 ^ 385 : Nat) : Int) : Int) = (-3121697789049325495725550373702852344189534785656931640026592359603683520060373580612792484578062011747500012860140231 : Int) * 34359738368 * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G019082P00AtanDown * q11EdgeS003G019082P00AtanH0) = N3.frac (-3121697789049325495725550373702852344189534785656931640026592359603683520060373580612792484578062011747500012860140231) (((385 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G019082P00AtanDown) = N3.frac (3547872747) (34359738368) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-3547872747) (34359738368))
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (3547872747 : Int) * (3977557009893611886633520871352377899280715010811694285105570740082372154036611231855190119807944704334116110375441 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (14111866115040354981982322276126794582503159689532620503021702446618868700418179029733127276570271890589983330334671062006427 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G019082P00AtanDown) * q11EdgeS003G019082P00AtanP6) = N3.frac (14111866115040354981982322276126794582503159689532620503021702446618868700418179029733127276570271890589983330334671062006427) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14111866115040354981982322276126794582503159689532620503021702446618868700418179029733127276570271890589983330334671062006427 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (14111866115040354981982322276126794582503159689532620503021702446618868700418179029733127276570271890589983330334671062006427 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G019082P00AtanDown) * q11EdgeS003G019082P00AtanP6) / (13 : Rat)) = N3.frac (14111866115040354981982322276126794582503159689532620503021702446618868700418179029733127276570271890589983330334671062006427) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-3121697789049325495725550373702852344189534785656931640026592359603683520060373580612792484578062011747500012860140231 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (14111866115040354981982322276126794582503159689532620503021702446618868700418179029733127276570271890589983330334671062006427 : Int) * ((385 * 2 ^ 385 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (-47910853278133568514821430991041515657807211506951333980366001022282688790759052664456119337437723572948726004209092991840063257741568336667 : Int) * ((385 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G019082P00AtanDown * q11EdgeS003G019082P00AtanH0) - (((-q11EdgeS003G019082P00AtanDown) * q11EdgeS003G019082P00AtanP6) / (13 : Rat))) = N3.frac (-47910853278133568514821430991041515657807211506951333980366001022282688790759052664456119337437723572948726004209092991840063257741568336667) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-3121697789049325495725550373702852344189534785656931640026592359603683520060373580612792484578062011747500012860140231 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (14111866115040354981982322276126794582503159689532620503021702446618868700418179029733127276570271890589983330334671062006427 : Int) * ((385 * 2 ^ 385 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (-47910853278122702377912849917705389269654593875122806547405060904495362079875156135556797339584829064945766894853338704675705561023823387877 : Int) * ((385 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G019082P00AtanDown * q11EdgeS003G019082P00AtanH0) + (((-q11EdgeS003G019082P00AtanDown) * q11EdgeS003G019082P00AtanP6) / (13 : Rat))) = N3.frac (-47910853278122702377912849917705389269654593875122806547405060904495362079875156135556797339584829064945766894853338704675705561023823387877) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-113531927903 : Int) * 34359738368 - (-3547872747 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge44 : (q11EdgeS003G019082P00AtanUp - q11EdgeS003G019082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-47910853278122702377912849917705389269654593875122806547405060904495362079875156135556797339584829064945766894853338704675705561023823387877 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 455 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (-47910853277699203482067065055272834246716479436167137371310823784172844675670560809459166838995379849169667694768577870603994596759784824037 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G019082P00AtanDown * q11EdgeS003G019082P00AtanH0) + (((-q11EdgeS003G019082P00AtanDown) * q11EdgeS003G019082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G019082P00AtanUp - q11EdgeS003G019082P00AtanDown)) = N3.frac (-47910853277699203482067065055272834246716479436167137371310823784172844675670560809459166838995379849169667694768577870603994596759784824037) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G019082P00AtanSeries.lo = N3.frac (-47910853278133568514821430991041515657807211506951333980366001022282688790759052664456119337437723572948726004209092991840063257741568336667) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_d1055dda9b7bcd29
  have hBridge53 : q11EdgeS003G019082P00AtanSeries.hi = N3.frac (-47910853277699203482067065055272834246716479436167137371310823784172844675670560809459166838995379849169667694768577870603994596759784824037) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_f6c55701c018287d
  have hInt54 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-47910853278133568514821430991041515657807211506951333980366001022282688790759052664456119337437723572948726004209092991840063257741568336667 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) = (-47910853278133568514821430991041515657807211506951333980366001022282688790759052664456119337437723572948726004209092991840063257741568336667 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G019082P00AtanDown * q11EdgeS003G019082P00AtanH0) - (((-q11EdgeS003G019082P00AtanDown) * q11EdgeS003G019082P00AtanP6) / (13 : Rat))) = q11EdgeS003G019082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-47910853277699203482067065055272834246716479436167137371310823784172844675670560809459166838995379849169667694768577870603994596759784824037 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) = (-47910853277699203482067065055272834246716479436167137371310823784172844675670560809459166838995379849169667694768577870603994596759784824037 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G019082P00AtanDown * q11EdgeS003G019082P00AtanH0) + (((-q11EdgeS003G019082P00AtanDown) * q11EdgeS003G019082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G019082P00AtanUp - q11EdgeS003G019082P00AtanDown)) = q11EdgeS003G019082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_5cda8a8279c637f9 : q11EdgeS003G019082P00AtanShifted.lo = N3.frac (6309651533122329416868130438757336964887751784998917446193732847975988590644815564350629664487618953871221988837845933491904202433679398925226233250018773) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G019082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a7be62db12300939 : q11EdgeS003G019082P00AtanShifted.hi = N3.frac (6309651533163753694525224426835850740504757102625387922232838343498610794411253058380926181432149270698847299630677936371787249982494195477186149782030891) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G019082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P00AtanShifted_exact : atanS q11EdgeS003G019082P00AtanReduced = q11EdgeS003G019082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G019082P00AtanReduced q11EdgeS003G019082P00AtanRatio q11EdgeS003G019082P00AtanIndex q11EdgeS003G019082P00AtanSeries q11EdgeS003G019082P00AtanShifted
    q11EdgeS003G019082P00AtanIndex_exact q11EdgeS003G019082P00AtanRatio_exact q11EdgeS003G019082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G019082P00AtanSeries.lo = N3.frac (-47910853278133568514821430991041515657807211506951333980366001022282688790759052664456119337437723572948726004209092991840063257741568336667) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_d1055dda9b7bcd29
  have hBridge9 : q11EdgeS003G019082P00AtanSeries.hi = N3.frac (-47910853277699203482067065055272834246716479436167137371310823784172844675670560809459166838995379849169667694768577870603994596759784824037) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_f6c55701c018287d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) + (-47910853278133568514821430991041515657807211506951333980366001022282688790759052664456119337437723572948726004209092991840063257741568336667 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) = (6309651533122329416868130438757336964887751784998917446193732847975988590644815564350629664487618953871221988837845933491904202433679398925226233250018773 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G019082P00AtanSeries.lo) = N3.frac (6309651533122329416868130438757336964887751784998917446193732847975988590644815564350629664487618953871221988837845933491904202433679398925226233250018773) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) + (-47910853277699203482067065055272834246716479436167137371310823784172844675670560809459166838995379849169667694768577870603994596759784824037 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) = (6309651533163753694525224426835850740504757102625387922232838343498610794411253058380926181432149270698847299630677936371787249982494195477186149782030891 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G019082P00AtanSeries.hi) = N3.frac (6309651533163753694525224426835850740504757102625387922232838343498610794411253058380926181432149270698847299630677936371787249982494195477186149782030891) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G019082P00AtanShifted.lo = N3.frac (6309651533122329416868130438757336964887751784998917446193732847975988590644815564350629664487618953871221988837845933491904202433679398925226233250018773) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_5cda8a8279c637f9
  have hBridge21 : q11EdgeS003G019082P00AtanShifted.hi = N3.frac (6309651533163753694525224426835850740504757102625387922232838343498610794411253058380926181432149270698847299630677936371787249982494195477186149782030891) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_a7be62db12300939
  have hInt22 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (6309651533122329416868130438757336964887751784998917446193732847975988590644815564350629664487618953871221988837845933491904202433679398925226233250018773 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (6309651533122329416868130438757336964887751784998917446193732847975988590644815564350629664487618953871221988837845933491904202433679398925226233250018773 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G019082P00AtanSeries.lo) = q11EdgeS003G019082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (6309651533163753694525224426835850740504757102625387922232838343498610794411253058380926181432149270698847299630677936371787249982494195477186149782030891 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (6309651533163753694525224426835850740504757102625387922232838343498610794411253058380926181432149270698847299630677936371787249982494195477186149782030891 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G019082P00AtanSeries.hi) = q11EdgeS003G019082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G019082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_288fe417a9ed9f06 : q11EdgeS003G019082P00AtanPositive.lo = N3.frac (63444823191819383156638662633296658534474015502527069028975129394377716102587359364946271126374641540464421342142426162762185387555149993607156048759977429) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G019082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2d8334cdb0f7001a : q11EdgeS003G019082P00AtanPositive.hi = N3.frac (63444823191860807434517792010480367164046060228019717647985424770896433697693448863792186517648246357185087803376077663056107523277753988191180215850535467) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G019082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P00AtanPositive_exact : atanP q11EdgeS003G019082P00AtanMagnitude = q11EdgeS003G019082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G019082P00AtanMagnitude q11EdgeS003G019082P00AtanReduced q11EdgeS003G019082P00AtanShifted q11EdgeS003G019082P00AtanPositive
    q11EdgeS003G019082P00AtanReduced_exact q11EdgeS003G019082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P00AtanMagnitude = N3.frac (895494460639710144477) (128101002725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (128101002725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128101002724999999999 rfl
  have hInt7 : (1 : Int) * 128101002725000000000 < (895494460639710144477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 767393457914710144476 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G019082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G019082P00AtanShifted.lo = N3.frac (6309651533122329416868130438757336964887751784998917446193732847975988590644815564350629664487618953871221988837845933491904202433679398925226233250018773) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_5cda8a8279c637f9
  have hBridge24 : q11EdgeS003G019082P00AtanShifted.hi = N3.frac (6309651533163753694525224426835850740504757102625387922232838343498610794411253058380926181432149270698847299630677936371787249982494195477186149782030891) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_a7be62db12300939
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) - (6309651533163753694525224426835850740504757102625387922232838343498610794411253058380926181432149270698847299630677936371787249982494195477186149782030891 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) = (63444823191819383156638662633296658534474015502527069028975129394377716102587359364946271126374641540464421342142426162762185387555149993607156048759977429 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G019082P00AtanShifted.hi) = N3.frac (63444823191819383156638662633296658534474015502527069028975129394377716102587359364946271126374641540464421342142426162762185387555149993607156048759977429) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) - (6309651533122329416868130438757336964887751784998917446193732847975988590644815564350629664487618953871221988837845933491904202433679398925226233250018773 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) = (63444823191860807434517792010480367164046060228019717647985424770896433697693448863792186517648246357185087803376077663056107523277753988191180215850535467 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G019082P00AtanShifted.lo) = N3.frac (63444823191860807434517792010480367164046060228019717647985424770896433697693448863792186517648246357185087803376077663056107523277753988191180215850535467) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G019082P00AtanPositive.lo = N3.frac (63444823191819383156638662633296658534474015502527069028975129394377716102587359364946271126374641540464421342142426162762185387555149993607156048759977429) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_288fe417a9ed9f06
  have hBridge46 : q11EdgeS003G019082P00AtanPositive.hi = N3.frac (63444823191860807434517792010480367164046060228019717647985424770896433697693448863792186517648246357185087803376077663056107523277753988191180215850535467) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_2d8334cdb0f7001a
  have hInt47 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (63444823191819383156638662633296658534474015502527069028975129394377716102587359364946271126374641540464421342142426162762185387555149993607156048759977429 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (63444823191819383156638662633296658534474015502527069028975129394377716102587359364946271126374641540464421342142426162762185387555149993607156048759977429 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G019082P00AtanShifted.hi) = q11EdgeS003G019082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (63444823191860807434517792010480367164046060228019717647985424770896433697693448863792186517648246357185087803376077663056107523277753988191180215850535467 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (63444823191860807434517792010480367164046060228019717647985424770896433697693448863792186517648246357185087803376077663056107523277753988191180215850535467 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G019082P00AtanShifted.lo) = q11EdgeS003G019082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G019082P00AtanValue_exact : atanI q11EdgeS003G019082P00AtanArgument = q11EdgeS003G019082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G019082P00AtanArgument q11EdgeS003G019082P00AtanMagnitude q11EdgeS003G019082P00AtanPositive q11EdgeS003G019082P00AtanValue
    q11EdgeS003G019082P00AtanMagnitude_exact q11EdgeS003G019082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P00AtanArgument = N3.frac (895494460639710144477) (128101002725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (128101002725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128101002724999999999 rfl
  have hInt7 : (0 : Int) * 128101002725000000000 ≤ (895494460639710144477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 895494460639710144477 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G019082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G019082P00AtanPositive.lo = N3.frac (63444823191819383156638662633296658534474015502527069028975129394377716102587359364946271126374641540464421342142426162762185387555149993607156048759977429) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_288fe417a9ed9f06
  have hBridge10 : q11EdgeS003G019082P00AtanPositive.hi = N3.frac (63444823191860807434517792010480367164046060228019717647985424770896433697693448863792186517648246357185087803376077663056107523277753988191180215850535467) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_2d8334cdb0f7001a
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1570882936785 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) ≤ (63444823191819383156638662633296658534474015502527069028975129394377716102587359364946271126374641540464421342142426162762185387555149993607156048759977429 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 44108765431717656745845301429094216154398416423480880497999745870554719986422043075705237793856897067826044224733469206106104666906701054127209280809467904 rfl
  have hInt13 : (63444823191819383156638662633296658534474015502527069028975129394377716102587359364946271126374641540464421342142426162762185387555149993607156048759977429 : Int) * 1099511627776 < ((1570882936785 : Int)+1) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 298312389321314045162580144141412439839559775738197769930655092569054879392856902902992294307002414981773410024370400306745444802482945872790719190532095 rfl
  have hBridge14 : (rdn q11EdgeS003G019082P00AtanPositive.lo) = N3.frac (1570882936785) 1099511627776 := root129_rdn_cert (1570882936785 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1570882936788 : Int)-1) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) < (63444823191860807434517792010480367164046060228019717647985424770896433697693448863792186517648246357185087803376077663056107523277753988191180215850535467 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 841084989966605648790088171880065357019630634651051500800935071455726540804748386501955433423221192792171111692659881039120526008633016389287642390331391 rfl
  have hInt17 : (63444823191860807434517792010480367164046060228019717647985424770896433697693448863792186517648246357185087803376077663056107523277753988191180215850535467 : Int) * 1099511627776 ≤ (1570882936788 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 43565992831072365142217793401355563237218345564568026767129465891668048325010151592106274654740678290015646523065179725373729585700550983610712357609668608 rfl
  have hBridge18 : (rup q11EdgeS003G019082P00AtanPositive.hi) = N3.frac (1570882936788) 1099511627776 := root129_rup_cert (1570882936788 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G019082P00AtanValue.lo = N3.frac (1570882936785) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G019082P00AtanValue.hi = N3.frac (392720734197) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1570882936785 : Int) * 1099511627776 = (1570882936785 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G019082P00AtanPositive.lo) = q11EdgeS003G019082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1570882936788 : Int) * 274877906944 = (392720734197 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G019082P00AtanPositive.hi) = q11EdgeS003G019082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G019082P00 : EV := ⟨⟨((-88828387079 : Rat) / 1099511627776), ((-88828387075 : Rat) / 1099511627776)⟩, ⟨((208179946405 : Rat) / 274877906944), ((832719785621 : Rat) / 1099511627776)⟩, ⟨((1570882936785 : Rat) / 1099511627776), ((392720734197 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G019082P00AtU_exact : edge q11EdgeS003G019082P00U q11EdgeS003G019082Y = q11EdgeS003G019082P00 := by
  refine q11Edge082_exact q11EdgeS003G019082P00U q11EdgeS003G019082Y q11EdgeS003G019082P00LogArgument q11EdgeS003G019082P00AtanArgument q11EdgeS003G019082P00LogValue q11EdgeS003G019082P00AtanValue q11EdgeS003G019082P00
    q11EdgeS003G019082P00LogArgument_exact q11EdgeS003G019082P00AtanArgument_exact q11EdgeS003G019082P00LogValue_exact q11EdgeS003G019082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P00U = N3.frac (2686483381919130433431) (1272530280062142845000) := rfl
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
  have hInt18 : (0 : Int) * 1272530280062142845000 ≤ (2686483381919130433431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2686483381919130433431 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G019082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (254506056012428569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254506056012428568 rfl
  have hInt22 : (0 : Int) * 254506056012428569 ≤ (76860601635000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76860601635000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G019082P00LogValue.lo = N3.frac (208179946405) (137438953472) := rfl
  have hBridge25 : q11EdgeS003G019082P00LogValue.hi = N3.frac (832719785621) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (208179946405 : Int) * (274877906944 : Int) = (208179946405 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P00LogValue.lo) = N3.frac (208179946405) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (832719785621 : Int) * (1099511627776 : Int) = (832719785621 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P00LogValue.hi) = N3.frac (832719785621) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G019082P00AtanValue.lo = N3.frac (1570882936785) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G019082P00AtanValue.hi = N3.frac (392720734197) (274877906944) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((208179946405 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-66697960539 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P00LogValue.lo) - (1 : Rat)) = N3.frac (-66697960539) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (349790459906343959485145415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2686483381919130433431 : Int) * (-66697960539 : Int) * (349790459906343959485145415680000 : Int) = (-179182962595921427738174804379309 : Int) * 1272530280062142845000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS003G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P00LogValue.lo) - (1 : Rat))) = N3.frac (-179182962595921427738174804379309) (349790459906343959485145415680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4372380748829299493564317696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (76860601635000000 : Int) * (1570882936785 : Int) * (4372380748829299493564317696 : Int) = (1886546994053918322554296875 : Int) * 254506056012428569 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G019082Y * q11EdgeS003G019082P00AtanValue.lo) = N3.frac (1886546994053918322554296875) (4372380748829299493564317696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (349790459906343959485145415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4372380748829299493564317696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (349790459906343959485145415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-179182962595921427738174804379309 : Int) * 4372380748829299493564317696 + (1886546994053918322554296875 : Int) * 349790459906343959485145415680000) * (349790459906343959485145415680000 : Int) = (-28259203071607961933831054379309 : Int) * 349790459906343959485145415680000 * 4372380748829299493564317696 := rfl
  have hBridge57 : ((q11EdgeS003G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P00AtanValue.lo)) = N3.frac (-28259203071607961933831054379309) (349790459906343959485145415680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((832719785621 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-266791842155 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P00LogValue.hi) - (1 : Rat)) = N3.frac (-266791842155) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (279832367925075167588116332544000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2686483381919130433431 : Int) * (-266791842155 : Int) * (279832367925075167588116332544000 : Int) = (-143346370076199845514156017416761 : Int) * 1272530280062142845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P00LogValue.hi) - (1 : Rat))) = N3.frac (-143346370076199845514156017416761) (279832367925075167588116332544000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1093095187207324873391079424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (76860601635000000 : Int) * (392720734197 : Int) * (1093095187207324873391079424 : Int) = (471636748514380290813984375 : Int) * 254506056012428569 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G019082Y * q11EdgeS003G019082P00AtanValue.hi) = N3.frac (471636748514380290813984375) (1093095187207324873391079424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (279832367925075167588116332544000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1093095187207324873391079424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (279832367925075167588116332544000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-143346370076199845514156017416761 : Int) * 1093095187207324873391079424 + (471636748514380290813984375 : Int) * 279832367925075167588116332544000) * (279832367925075167588116332544000 : Int) = (-22607362456518491065776017416761 : Int) * 279832367925075167588116332544000 * 1093095187207324873391079424 := rfl
  have hBridge77 : ((q11EdgeS003G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P00AtanValue.hi)) = N3.frac (-22607362456518491065776017416761) (279832367925075167588116332544000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (349790459906343959485145415680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-88828387079 : Int) * 349790459906343959485145415680000 ≤ (-28259203071607961933831054379309 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 185942005271563130252984074633216 rfl
  have hInt80 : (-28259203071607961933831054379309 : Int) * 1099511627776 < ((-88828387079 : Int)+1) * 349790459906343959485145415680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163848454634780829232161341046783 rfl
  have hBridge81 : (rdn ((q11EdgeS003G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P00AtanValue.lo))) = N3.frac (-88828387079) 1099511627776 := root129_rdn_cert (-88828387079 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (279832367925075167588116332544000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-88828387075 : Int)-1) * 279832367925075167588116332544000 < (-22607362456518491065776017416761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153547819338064930410554105790463 rfl
  have hInt84 : (-22607362456518491065776017416761 : Int) * 1099511627776 ≤ (-88828387075 : Int) * 279832367925075167588116332544000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126284548587010237177562226753536 rfl
  have hBridge85 : (rup ((q11EdgeS003G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P00AtanValue.hi))) = N3.frac (-88828387075) 1099511627776 := root129_rup_cert (-88828387075 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G019082P00.g.lo = N3.frac (-88828387079) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-88828387079 : Int) * 1099511627776 = (-88828387079 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P00AtanValue.lo))) = q11EdgeS003G019082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G019082P00.g.hi = N3.frac (-88828387075) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-88828387075 : Int) * 1099511627776 = (-88828387075 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P00AtanValue.hi))) = q11EdgeS003G019082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G019082P00.l.lo = N3.frac (208179946405) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (208179946405 : Int) * 274877906944 = (208179946405 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P00LogValue.lo) = q11EdgeS003G019082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G019082P00.l.hi = N3.frac (832719785621) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (832719785621 : Int) * 1099511627776 = (832719785621 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P00LogValue.hi) = q11EdgeS003G019082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G019082P00.a.lo = N3.frac (1570882936785) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1570882936785 : Int) * 1099511627776 = (1570882936785 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G019082P00AtanValue.lo = q11EdgeS003G019082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G019082P00.a.hi = N3.frac (392720734197) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (392720734197 : Int) * 274877906944 = (392720734197 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G019082P00AtanValue.hi = q11EdgeS003G019082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G019082P00_exact : edge (q11EdgeS003G019082X - pinnedEdge 0) q11EdgeS003G019082Y = q11EdgeS003G019082P00 := by
  rw [q11EdgeS003G019082P00U_exact]
  exact q11EdgeS003G019082P00AtU_exact

end Li2Lean.P0.Q11Data
end
